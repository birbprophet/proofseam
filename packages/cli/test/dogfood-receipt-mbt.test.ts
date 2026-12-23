import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import type * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { attributeReceipt, selectShard } from "../scripts/dogfood-receipt.ts";

const receiptOf = (
  moduleName: string,
  size: number
): C.VerificationReceipt => ({
  moduleName,
  specHash: "spec",
  backend: "lean4",
  toolchain: "lean",
  tcbLoc: 10,
  deBruijnBudgetLoc: 20,
  theoremCount: size,
  claims: Arr.makeBy(size, (i) => ({
    name: `t${String(i)}`,
    status: "proven" as const,
    evidence: "lean4 kernel proof; axioms: propext,Quot.sound; mem=none",
  })),
  mode: "strict",
});

type Fault = (
  good: C.VerificationReceipt,
  other: string
) => ReadonlyArray<C.VerificationReceipt>;
const FAULTS = {
  none: (r) => [r],
  missing: () => [],
  extra: (r, other) => [r, { ...r, moduleName: other }],
  duplicated: (r) => [r, r],
  foreign: (r, other) => [{ ...r, moduleName: other }],
  diagnostic: (r) => [{ ...r, mode: "diagnostic" }],
  dropped: (r) => [{ ...r, claims: Arr.drop(r.claims, 1) }],
  overcounted: (r) => [{ ...r, theoremCount: r.theoremCount + 1 }],
  empty: (r) => [{ ...r, claims: [], theoremCount: 0 }],
  repeated: (r) => [
    {
      ...r,
      claims: [...r.claims, ...Arr.take(r.claims, 1)],
      theoremCount: r.theoremCount + 1,
    },
  ],
  assumed: (r) => [
    { ...r, claims: Arr.map(r.claims, (c) => ({ ...c, status: "assumed" })) },
  ],
  axiom: (r) => [
    {
      ...r,
      claims: Arr.map(r.claims, (c) => ({
        ...c,
        evidence: "lean4 kernel proof; axioms: propext,custom; mem=none",
      })),
    },
  ],
  vacuous: (r) => [
    {
      ...r,
      vacuity: [{ name: "t0", hypothesisCount: 1, status: "vacuous" }],
    },
  ],
  overBudget: (r) => [{ ...r, tcbLoc: r.deBruijnBudgetLoc + 1 }],
} as const satisfies Record<string, Fault>;
const KEYS = [
  "none",
  "missing",
  "extra",
  "duplicated",
  "foreign",
  "diagnostic",
  "dropped",
  "overcounted",
  "empty",
  "repeated",
  "assumed",
  "axiom",
  "vacuous",
  "overBudget",
] as const satisfies ReadonlyArray<keyof typeof FAULTS>;

const REASONS: Readonly<Record<(typeof KEYS)[number], string>> = {
  none: "",
  missing: "expected 1 receipt, got 0",
  extra: "expected 1 receipt, got 2",
  duplicated: "expected 1 receipt, got 2",
  foreign: "receipt names",
  diagnostic: "does not discharge",
  dropped: "does not discharge",
  overcounted: "does not discharge",
  empty: "does not discharge",
  repeated: "does not discharge",
  assumed: "unproven claims",
  axiom: "prohibited axioms custom",
  vacuous: "does not discharge",
  overBudget: "does not discharge",
};

it.effect("attributes one fully discharged receipt to its own module", () =>
  Effect.gen(function* () {
    const seen = new Set<string>();
    const verdict = yield* checkTape({
      seed: 0xd09_f00d,
      runs: 300,
      gen: (t) => ({
        fault: t.pick(KEYS) ?? "none",
        id: t.int(1, 40),
        size: t.int(1, 6),
      }),
      prop: ({ fault, id, size }) =>
        Effect.sync(() => {
          seen.add(fault);
          const moduleName = `proofseam.m${String(id)}`;
          const good = receiptOf(moduleName, size);
          const result = attributeReceipt({
            moduleName,
            receipts: FAULTS[fault](good, `${moduleName}x`),
          });
          if (Result.isSuccess(result)) {
            assert.strictEqual(fault, "none");
            assert.deepStrictEqual(result.success, good);
            return;
          }
          assert.notStrictEqual(fault, "none");
          assert.isTrue(Str.startsWith(`${moduleName}: `)(result.failure));
          assert.include(result.failure, REASONS[fault]);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.sameMembers([...seen], [...KEYS]);
  })
);

const BAD_SHARDS = [
  ["--shard"],
  ["--shard", ""],
  ["--shard", "0/2"],
  ["--shard", "3/2"],
  ["--shard", "1/0"],
  ["--shard", "1/2/3"],
  ["--shard", "1/2", "1/2"],
  ["--share", "1/2"],
  ["1/2"],
] as const;

it.effect(
  "splits modules into disjoint, balanced, complete shards and refuses malformed ones",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0xd09_5a4d,
        runs: 300,
        gen: (t) => ({
          size: t.int(1, 60),
          total: t.int(1, 12),
          bad: t.pick(BAD_SHARDS) ?? BAD_SHARDS[0],
        }),
        prop: ({ size, total, bad }) =>
          Effect.sync(() => {
            const items = Arr.makeBy(size, (i) => `m${String(i)}`);
            assert.deepStrictEqual(
              selectShard({ items, args: [] }),
              Result.succeed(items)
            );
            assert.isTrue(Result.isFailure(selectShard({ items, args: bad })));
            const shards = Arr.makeBy(total, (i) =>
              selectShard({
                items,
                args: ["--shard", `${String(i + 1)}/${String(total)}`],
              })
            );
            const parts = Arr.map(shards, (shard) =>
              Result.isSuccess(shard) ? shard.success : []
            );
            assert.strictEqual(parts.flat().length, size);
            assert.sameMembers(parts.flat(), items);
            for (const [i, shard] of shards.entries()) {
              const expected =
                Math.floor(size / total) + (i < size % total ? 1 : 0);
              assert.strictEqual(parts[i]?.length, expected);
              assert.strictEqual(Result.isFailure(shard), expected === 0);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);
