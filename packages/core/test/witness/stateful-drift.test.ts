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
const validate = (value: unknown) =>
  S.decodeUnknownSync(C.WitnessEnvelope)(value);

describe("persisted state", () => {
  it.effect(
    "shrinks a dropped field and binds its original persisted value",
    () =>
      E.gen(function* () {
        const spec = {
          ...common,
          v1: S.Struct({ count, flag: S.Boolean }),
          migrate: (s: { readonly count: number }) => ({ count: s.count }),
        };
        const hit = validate(yield* checkMigration(spec));
        expect(hit).toMatchObject({
          kind: "counterexample",
          input: { count: 0, flag: false },
          observed: { count: 0 },
          property: "meaning-changed",
        });
        expect(yield* checkMigration(spec)).toEqual(hit);
        expect(S.is(C.WitnessEnvelope)({ ...hit, input: { count: 0 } })).toBe(
          false
        );
      })
  );
  it.effect("shrinks a tightened range to its first rejected integer", () =>
    E.gen(function* () {
      const v2 = S.Struct({ count: count.check(S.isLessThan(5)) });
      const hit = validate(yield* checkMigration({ ...common, v2 }));
      expect(hit).toMatchObject({
        property: "invalid-v2",
        input: { count: 5 },
      });
    })
  );
  it.effect("finds a variant admitted only by the new union", () =>
    E.gen(function* () {
      const before = S.Struct({ kind: S.Literals(["a", "b"]) });
      const after = S.Struct({ kind: S.Literals(["a", "b", "c"]) });
      const hit = validate(
        yield* checkMigration({ ...common, v1: before, v2: after })
      );
      expect(hit).toMatchObject({
        property: "widened-domain",
        input: { kind: "c" },
      });
    })
  );
  it.effect(
    "checks the decoded migrated state and catches migration failures",
    () =>
      E.gen(function* () {
        const invariant = ({ count: n }: typeof v1.Type) => n < 1;
        expect(
          validate(yield* checkMigration({ ...common, invariant }))
        ).toMatchObject({ property: "invariant", input: { count: 1 } });
        const migrate = ({ count: n }: typeof v1.Type) => {
          if (n > 0) throw new Error("cannot convert");
          return { count: n };
        };
        expect(
          validate(yield* checkMigration({ ...common, migrate }))
        ).toMatchObject({ property: "migration-threw", input: { count: 1 } });
        expect(yield* checkMigration(common)).toBeUndefined();
      })
  );
  it.effect("accepts an explicit meaning-preserving conversion", () =>
    E.gen(function* () {
      const after = S.Struct({ total: count });
      expect(
        yield* checkMigration({
          ...common,
          v2: after,
          migrate: (s) => ({ total: s.count }),
          preserves: (a, b) => a.count === b.total,
        })
      ).toBeUndefined();
    })
  );
});

it("returns a shortest violating prefix even with loops and alternative paths", () => {
  const base = { invariant: { min: 0, max: 2 }, transitions: [] };
  const head = {
    ...base,
    transitions: [
      { from: 0, event: "loop", to: 0 },
      { from: 0, event: "a", to: 1 },
      { from: 1, event: "b", to: 2 },
      { from: 2, event: "c", to: 3 },
      { from: 0, event: "shortcut", to: 2 },
    ],
  };
  const model = {
    kind: "aggregate" as const,
    seamId: "machine",
    base,
    head,
    initial: 0,
    depth: 5,
  };
  const hit = validate(traceDrift(model));
  expect(hit).toMatchObject({
    kind: "trace",
    initialState: 0,
    events: ["shortcut", "c"],
    property: "newly-reachable-invalid-state",
  });
  expect(traceDrift({ ...model, depth: 1 })).toBeUndefined();
});

it.effect("reports the encoded input for a transformed codec", () =>
  E.gen(function* () {
    const wire = S.Struct({
      count: S.NumberFromString.check(
        S.isInt(),
        S.isBetween({ minimum: 0, maximum: 10 })
      ),
    });
    const hit = validate(
      yield* checkMigration({
        ...common,
        v1: wire,
        v2: wire,
        invariant: (s) => s.count < 3,
      })
    );
    expect(hit).toMatchObject({ property: "invariant", input: { count: "3" } });
  })
);

it.effect("shrinks the diagnostic input when a predicate is undecidable", () =>
  E.gen(function* () {
    const result = yield* E.flip(
      checkMigration({
        ...common,
        invariant: ({ count: n }) => {
          if (n >= 2) throw new Error("unsupported predicate");
          return true;
        },
      })
    );
    expect(result._tag).toBe("StatefulDriftError");
    expect(result.code).toBe("inspection-failed");
    expect(result.message).toContain('infra at {"count":2}');
    expect(result.message).toContain("unsupported predicate");
  })
);

it("detects unreachable weakening without inventing an event", () => {
  const base = { invariant: { min: 0, max: 1 }, transitions: [] };
  const head = { ...base, invariant: { min: -100, max: 1 } };
  const model = {
    kind: "aggregate" as const,
    seamId: "machine",
    base,
    head,
    initial: 0,
    depth: 3,
  };
  expect(validate(traceDrift(model))).toMatchObject({
    kind: "counterexample",
    property: "invariant-domain",
    input: -1,
    expected: false,
    observed: true,
  });
});

it.effect(
  "explores bounded multi-field schemas even with a foreign Order instance",
  () =>
    E.gen(function* () {
      const foreignOrder = (a: number, b: number) => {
        if (a < b) return -1;
        if (a > b) return 1;
        return 0;
      };
      const foreignBetween = (min: number, max: number) =>
        S.makeFilter(
          (n: number) =>
            Num.between(n, { minimum: min, maximum: max })
              ? undefined
              : `expected between ${min} and ${max}`,
          {
            arbitraryConstraint: {
              order: foreignOrder,
              minimum: min,
              maximum: max,
            },
          }
        );
      const amount = S.Int.check(foreignBetween(0, 23));
      const step = S.Int.check(foreignBetween(1, 3));
      const stage = S.Literals(["draft", "active", "done"]);
      const baseSchema = S.Struct({ amount, step, stage });
      const headSchema = S.Struct({
        stage: S.Literals(["done", "draft", "active"]),
        step,
        amount,
      });
      expect(
        yield* checkMigration({
          seamId: "bounded-state",
          v1: baseSchema,
          v2: headSchema,
          invariant: () => true,
        })
      ).toBeUndefined();
      const drifted = validate(
        yield* checkMigration({
          seamId: "bounded-state",
          v1: baseSchema,
          v2: headSchema,
          migrate: (s) => ({ ...s, amount: s.amount + 1 }),
          invariant: () => true,
        })
      );
      expect(drifted).toMatchObject({
        kind: "counterexample",
        property: "meaning-changed",
        input: { amount: 0, step: 1, stage: "draft" },
        observed: { amount: 1, step: 1, stage: "draft" },
      });
      const violated = validate(
        yield* checkMigration({
          seamId: "bounded-state",
          v1: baseSchema,
          v2: headSchema,
          invariant: (s) => s.amount < 20,
        })
      );
      expect(violated).toMatchObject({
        kind: "counterexample",
        property: "invariant",
        input: { amount: 20, step: 1 },
      });
    })
);
