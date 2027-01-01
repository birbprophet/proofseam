import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import { exhaustive } from "../../exhaustive.fake.ts";
import { checkTapeRuns } from "../../tape-replay.fake.ts";
import type * as C from "../adversarial-seam-harness.ts";
import { ledgerSeamOps } from "./ledger-seam.fake.ts";
import {
  base,
  type Code,
  codesOf,
  genScenario,
  SCENARIOS,
  STANDARD,
  type WitnessCase,
} from "./scenarios.fake.ts";

const { replay, run } = ledgerSeamOps;

const runWitnessCase = (index: number, entry: WitnessCase) =>
  checkTapeRuns({
    seed: 0x0287_1001 + index,
    runs: 1,
    concurrency: 1,
    gen: () => entry,
    prop: ([fault, at, codes]) =>
      Effect.gen(function* () {
        const standard = Arr.getUnsafe(SCENARIOS, at);
        const scenario =
          fault === "countsForever"
            ? { ...standard, maxStepsPerAttempt: 3 }
            : standard;
        const v = yield* run(fault, scenario);
        const label = `${fault} ${String(at)}`;
        assert.deepStrictEqual(codesOf(v), [...codes], label);
        if (fault === "trustsPendingResume" || fault === "trustsStaleResume")
          for (const { witness } of v.violations) {
            assert.deepInclude(
              witness.at(-1),
              { action: "crash-before-reply", attempt: 0 },
              label
            );
            assert.isTrue(
              Arr.some(witness, (x) => x.attempt === 2),
              label
            );
          }
        yield* Effect.forEach(
          v.violations,
          ({ code, witness }) =>
            Effect.gen(function* () {
              const again = yield* replay(fault, scenario, witness);
              assert.include(again, code, `${label} replay`);
              assert.notInclude(again, "unrealizable-witness", label);
              const [head] = witness;
              for (const tampered of [
                ...(witness.length === 0 ? [] : [[]]),
                [...witness, { action: "step", attempt: 99, nowMs: 0 }],
                [
                  { action: "start", attempt: 99, nowMs: 0 },
                  ...witness.slice(1),
                ],
                ...(head === undefined ? [] : [[head, head, ...witness]]),
              ] as const)
                assert.include(
                  yield* replay(fault, scenario, tampered),
                  "unrealizable-witness",
                  label
                );
              yield* Effect.forEach(
                witness,
                (_step, cut) =>
                  Effect.map(
                    replay(
                      fault,
                      scenario,
                      Arr.filter(witness, (_s, i) => i !== cut)
                    ),
                    (less) => {
                      assert.notInclude(less, code, `${label} minimal`);
                    }
                  ),
                { concurrency: 1, discard: true }
              );
            }),
          { concurrency: 1, discard: true }
        );
      }),
  });

export const harnessSuiteOps = { runWitnessCase };

export const testMalformedAndVacuous = () =>
  Effect.gen(function* () {
    const first = Arr.getUnsafe(base.requests, 0);
    const lone: C.AdversarialSeamScenario = {
      ...base,
      faults: ["crash"],
      requests: [first],
    };
    const cases: ReadonlyArray<
      readonly [C.AdversarialSeamScenario, ReadonlyArray<Code>]
    > = [
      [lone, []],
      [{ ...lone, maxCrashes: 0 }, ["vacuous-fault"]],
      [{ ...lone, faults: ["concurrency"] }, ["vacuous-fault"]],
      [{ ...lone, pools: [{ pool: "sponsor", cap: 1 }] }, ["vacuous-request"]],
      [{ ...base, maxStates: 3 }, ["state-budget-exceeded"]],
      [{ ...lone, maxStepsPerAttempt: 1 }, ["step-budget-exceeded"]],
      [{ ...lone, maxCrashes: 3 }, ["invalid-input"]],
      [{ ...lone, pools: [] }, ["invalid-input"]],
      [{ ...lone, faults: ["crash", "crash"] }, ["invalid-input"]],
      [{ ...lone, clockSkewsMs: [0, 0] }, ["invalid-input"]],
    ];
    yield* checkTapeRuns({
      seed: 0x0287_1003,
      runs: cases.length,
      concurrency: 1,
      gen: (_t, i) => Arr.getUnsafe(cases, i),
      prop: ([scenario, codes]) =>
        Effect.map(run("none", scenario), (v) => {
          assert.deepStrictEqual(codesOf(v), codes);
        }),
    });
  });

export const testJournaledStandardScenarios = () =>
  Effect.map(
    exhaustive({
      axes: { at: [0, 1, 2, 3, 4] },
      prop: ({ at }) =>
        Effect.gen(function* () {
          const scenario = Arr.getUnsafe(STANDARD, at);
          const v = yield* run("none", scenario);
          assert.deepStrictEqual(v.violations, []);
          for (const fault of scenario.faults)
            assert.isAbove(v.exercised[fault], 0, fault);
        }),
    }),
    (verdict) => {
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }
  );

export const testIndependentPredicates = () => {
  const seen = { capped: 0, open: 0, twins: 0, halts: 0 };
  return Effect.andThen(
    checkTapeRuns({
      seed: 0x0287_1002,
      runs: 24,
      concurrency: 1,
      gen: genScenario,
      prop: (scenario) =>
        Effect.gen(function* () {
          const clean = yield* run("none", scenario);
          assert.deepStrictEqual(
            Arr.filter(
              codesOf(clean),
              (c) => c !== "vacuous-request" && c !== "vacuous-fault"
            ),
            []
          );
          const spends = Arr.flatMap(scenario.requests, ({ request: r }) =>
            r._tag === "spend" ? [r] : []
          );
          const id = (r: (typeof spends)[number]) =>
            `${r.client}/${r.externalId}`;
          const first = Arr.dedupeWith(spends, (a, b) => id(a) === id(b));
          const most = Arr.reduce(
            first,
            0,
            (n, r) =>
              n +
              Arr.reduce(spends, 0, (m, x) =>
                id(x) === id(r) ? Math.max(m, x.amount) : m
              )
          );
          const cap = Arr.getUnsafe(scenario.pools, 0).cap;
          const overs = yield* run("ignoreCap", scenario);
          const over = codesOf(overs).includes("over-allocation");
          assert.strictEqual(over, most > cap);
          seen[over ? "capped" : "open"] += 1;
          const twins = first.length < spends.length || scenario.maxCrashes > 0;
          if (Arr.every(spends, (r) => r.amount * 2 <= cap)) {
            const doubled = yield* run("ignoreIdentity", scenario);
            assert.strictEqual(
              codesOf(doubled).includes("double-spend"),
              twins
            );
            if (twins) seen.twins += 1;
          }
          const halts = Arr.some(
            scenario.requests,
            ({ request: r }) => r._tag === "govern" && r.mode !== "active"
          );
          if (Arr.some(spends, (r) => r.amount <= cap)) {
            const halted = yield* run("ignoreHalt", scenario);
            assert.strictEqual(
              codesOf(halted).includes("spend-while-halted"),
              halts
            );
            if (halts) seen.halts += 1;
          }
        }),
    }),
    Effect.sync(() => {
      for (const [kind, count] of Rec.toEntries(seen))
        assert.isAbove(count, 0, kind);
    })
  );
};
