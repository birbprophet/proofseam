import { describe, expect, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import {
  checkMigration,
  traceDrift,
} from "@proofseam/core/witness/stateful-drift";
import * as E from "effect/Effect";
import * as Num from "effect/Number";
import * as S from "effect/Schema";

const count = S.Int.check(S.isBetween({ minimum: 0, maximum: 100 }));
const v1 = S.Struct({ count });
const common = { seamId: "record", v1, v2: v1, invariant: () => true };
const val = S.decodeUnknownSync(C.WitnessEnvelope);
const cm = (o: Record<string, unknown>) =>
  E.map(checkMigration({ ...common, ...o }), val);
const wire = S.Struct({
  count: S.NumberFromString.check(
    S.isInt(),
    S.isBetween({ minimum: 0, maximum: 10 })
  ),
});
const agg = (
  inv: { min: number; max: number },
  transitions: Array<{ from: number; event: string; to: number }>,
  depth = 5,
  bMax = 2
) => ({
  kind: "aggregate" as const,
  seamId: "machine",
  base: { invariant: { min: 0, max: bMax }, transitions: [] },
  head: { invariant: inv, transitions },
  initial: 0,
  depth,
});
const cmp = (a: number, b: number): -1 | 0 | 1 => {
  if (a < b) return -1;
  return a > b ? 1 : 0;
};

describe("persisted state", () => {
  it.effect(
    "shrinks dropped fields, ranges, unions, invariants, migrations, and codecs",
    () =>
      E.gen(function* () {
        const dropSpec = {
          ...common,
          v1: S.Struct({ count, flag: S.Boolean }),
          migrate: (s: { readonly count: number }) => ({ count: s.count }),
        };
        const drop = val(yield* checkMigration(dropSpec));
        expect(drop).toMatchObject({
          kind: "counterexample",
          input: { count: 0, flag: false },
          observed: { count: 0 },
          property: "meaning-changed",
        });
        expect(yield* checkMigration(dropSpec)).toEqual(drop);
        expect(S.is(C.WitnessEnvelope)({ ...drop, input: { count: 0 } })).toBe(
          false
        );
        expect(
          yield* cm({ v2: S.Struct({ count: count.check(S.isLessThan(5)) }) })
        ).toMatchObject({ property: "invalid-v2", input: { count: 5 } });
        expect(
          yield* cm({
            v1: S.Struct({ kind: S.Literals(["a", "b"]) }),
            v2: S.Struct({ kind: S.Literals(["a", "b", "c"]) }),
          })
        ).toMatchObject({ property: "widened-domain", input: { kind: "c" } });
        expect(
          yield* cm({ invariant: ({ count: n }: typeof v1.Type) => n < 1 })
        ).toMatchObject({ property: "invariant", input: { count: 1 } });
        expect(
          yield* cm({
            migrate: ({ count: n }: typeof v1.Type) => {
              if (n > 0) throw new Error("cannot convert");
              return { count: n };
            },
          })
        ).toMatchObject({ property: "migration-threw", input: { count: 1 } });
        expect(yield* checkMigration(common)).toBeUndefined();
        expect(
          yield* checkMigration({
            ...common,
            v2: S.Struct({ total: count }),
            migrate: (s) => ({ total: s.count }),
            preserves: (a, b) => a.count === b.total,
          })
        ).toBeUndefined();
        expect(
          yield* cm({
            v1: wire,
            v2: wire,
            invariant: (s: { readonly count: number }) => s.count < 3,
          })
        ).toMatchObject({ property: "invariant", input: { count: "3" } });
      })
  );

  it.effect(
    "shrinks undecidable predicate diagnostics and explores foreign Order schemas",
    () =>
      E.gen(function* () {
        const err = yield* E.flip(
          checkMigration({
            ...common,
            invariant: ({ count: n }) => {
              if (n >= 2) throw new Error("unsupported predicate");
              return true;
            },
          })
        );
        expect([err._tag, err.code]).toEqual([
          "StatefulDriftError",
          "inspection-failed",
        ]);
        expect(err.message).toContain('infra at {"count":2}');
        expect(err.message).toContain("unsupported predicate");
        const btw = (min: number, max: number) =>
          S.makeFilter(
            (n: number) =>
              Num.between(n, { minimum: min, maximum: max })
                ? undefined
                : `expected between ${min} and ${max}`,
            { arbitraryConstraint: { order: cmp, minimum: min, maximum: max } }
          );
        const [amount, step] = [
          S.Int.check(btw(0, 23)),
          S.Int.check(btw(1, 3)),
        ];
        const base = {
          seamId: "bounded-state",
          v1: S.Struct({
            amount,
            step,
            stage: S.Literals(["draft", "active", "done"]),
          }),
          v2: S.Struct({
            stage: S.Literals(["done", "draft", "active"]),
            step,
            amount,
          }),
          invariant: () => true,
        };
        expect(yield* checkMigration(base)).toBeUndefined();
        expect(
          val(
            yield* checkMigration({
              ...base,
              migrate: (s) => ({ ...s, amount: s.amount + 1 }),
            })
          )
        ).toMatchObject({
          kind: "counterexample",
          property: "meaning-changed",
          input: { amount: 0, step: 1, stage: "draft" },
          observed: { amount: 1, step: 1, stage: "draft" },
        });
        expect(
          val(
            yield* checkMigration({ ...base, invariant: (s) => s.amount < 20 })
          )
        ).toMatchObject({
          kind: "counterexample",
          property: "invariant",
          input: { amount: 20, step: 1 },
        });
      })
  );
});

it("finds shortest violating prefixes and unreachable weakenings", () => {
  const m = agg({ min: 0, max: 2 }, [
    { from: 0, event: "loop", to: 0 },
    { from: 0, event: "a", to: 1 },
    { from: 1, event: "b", to: 2 },
    { from: 2, event: "c", to: 3 },
    { from: 0, event: "shortcut", to: 2 },
  ]);
  expect(val(traceDrift(m))).toMatchObject({
    kind: "trace",
    initialState: 0,
    events: ["shortcut", "c"],
    property: "newly-reachable-invalid-state",
  });
  expect(traceDrift({ ...m, depth: 1 })).toBeUndefined();
  expect(val(traceDrift(agg({ min: -100, max: 1 }, [], 3, 1)))).toMatchObject({
    kind: "counterexample",
    property: "invariant-domain",
    input: -1,
    expected: false,
    observed: true,
  });
});
