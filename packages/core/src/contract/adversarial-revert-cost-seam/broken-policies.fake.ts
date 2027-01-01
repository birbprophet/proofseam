import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import { BROKEN_CASES_1 } from "./broken-cases-1.fake.ts";
import { BROKEN_CASES_2 } from "./broken-cases-2.fake.ts";
import {
  assertValidVerdict,
  type BrokenCase,
  codesOf,
} from "./fixtures.fake.ts";

it.effect(
  "rejects broken revert rollback, undercharging, concurrency, retry, rollover, mixed, and sybil drains with replayable shortest witnesses",
  () =>
    Effect.gen(function* () {
      const cases = {
        ...BROKEN_CASES_1,
        ...BROKEN_CASES_2,
      } satisfies Readonly<Record<string, BrokenCase>>;

      const maxU128 = (1n << 128n) - 1n;
      const verdict = yield* exhaustive({
        axes: {
          name: Rec.keys(cases),
        },
        prop: ({ name }) =>
          Effect.sync(() => {
            const spec = cases[name];
            const res = C.evaluateAdversarialRevertCostSeam(spec.input);
            assertValidVerdict(res);
            assert.isFalse(res.accepted, name);
            assert.includeMembers(
              [...codesOf(res)],
              [...spec.mustContain],
              name
            );
            for (const f of res.violations) {
              if (
                (f.code === "accounting-overflow" ||
                  f.code === "per-identity-daily-cost-exceeded" ||
                  f.code === "global-daily-budget-exceeded" ||
                  f.code === "global-drain-cap-exceeded") &&
                f.observedCost !== undefined &&
                f.limitCost !== undefined
              ) {
                assert.isTrue(
                  BigInt(f.observedCost) > BigInt(f.limitCost),
                  `${name}: observed ${f.observedCost} must exceed limit ${f.limitCost}`
                );
              }
            }
            if (spec.witnessLen > 0) {
              assert.isNotNull(res.shortestCounterexample, name);
              assert.strictEqual(
                res.shortestCounterexample.length,
                spec.witnessLen,
                `${name}: ${JSON.stringify(res.shortestCounterexample)}`
              );
              assert.notInclude(codesOf(res), "witness-replay-mismatch", name);
              if (
                name === "mixedOnlySuccessUndercharge" ||
                name === "globallyShortestMixedBeatsRevertOnly"
              ) {
                assert.isTrue(
                  Arr.some(
                    res.shortestCounterexample,
                    (w) => w.action === "settle" && w.ok === true
                  ),
                  name
                );
                assert.include(res.checkedSchedules, "adversary-mixed-fault");
              }
              if (name === "u128TrackedDoubleRevertOverflow") {
                const lastStep =
                  res.shortestCounterexample[
                    res.shortestCounterexample.length - 1
                  ];
                assert.strictEqual(
                  lastStep?.identityTrackedSpent,
                  String(2n * maxU128)
                );
              }
              if (name === "u128ActualSpendOverflow") {
                assert.strictEqual(
                  res.totals.maxObservedIdentityCost,
                  String(2n * maxU128)
                );
                assert.strictEqual(
                  res.totals.maxObservedGlobalDrain,
                  String(2n * maxU128)
                );
              }
              const replayEvents = Arr.map(res.shortestCounterexample, (w) => ({
                action: w.action,
                ...(w.identity === undefined ? {} : { identity: w.identity }),
                ...(w.ok === undefined ? {} : { ok: w.ok }),
              }));
              if (Arr.isReadonlyArrayNonEmpty(replayEvents)) {
                const replayed = C.evaluateAdversarialRevertCostSeam({
                  ...spec.input,
                  schedules: [
                    {
                      id: "bfs-witness-replay",
                      events: replayEvents,
                    },
                  ],
                });
                assertValidVerdict(replayed);
                assert.isFalse(replayed.accepted, `${name}: replay`);
                const replayFindings = Arr.filter(
                  replayed.violations,
                  (v) => v.schedule === "bfs-witness-replay"
                );
                assert.isAbove(
                  replayFindings.length,
                  0,
                  `${name}: BFS witness did not replay as explicit schedule`
                );
                assert.isTrue(
                  Arr.some(
                    replayFindings,
                    (v) =>
                      v.code === "schedule-invariant-violation" ||
                      v.code === "accounting-overflow"
                  ),
                  `${name}: unexpected replay findings ${JSON.stringify(replayFindings)}`
                );
                assert.isFalse(
                  Arr.some(
                    replayFindings,
                    (v) => v.code === "malformed-schedule-event"
                  ),
                  `${name}: witness replay was malformed`
                );
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
