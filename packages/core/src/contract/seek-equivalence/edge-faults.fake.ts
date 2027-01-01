import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import {
  assertValidVerdict,
  codesOf,
  makeTimelineEngine,
} from "./fixtures.fake.ts";

export const registerEdgeFaultTests = (): void => {
  it.effect(
    "catches unreset zero-seek state, non-deterministic replay, IEEE-754 edges, and malformed or empty schedules",
    () =>
      checkTapeRuns({
        seed: 0x2843_0003,
        runs: 60,
        concurrency: 4,
        gen: (t) => ({
          fault: t.int(0, 10),
          triggerTick: t.int(2, 6),
        }),
        prop: ({ fault, triggerTick }) =>
          Effect.sync(() => {
            if (fault === 0) {
              const v = C.verifySeekEquivalence({
                seamId: "seek/stale-zero",
                createEngine: () =>
                  makeTimelineEngine({
                    triggerTick,
                    bugStaleCacheOnZero: true,
                  }),
                schedule: [
                  { targetTick: 3, stepsAfterSeek: 0 },
                  { targetTick: 0, stepsAfterSeek: 1 },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "state-divergence");
              assert.strictEqual(v.directions.zero, 1);
              assert.strictEqual(v.directions.backward, 1);
              return;
            }
            if (fault === 1) {
              let counter = 0;
              const v = C.verifySeekEquivalence({
                seamId: "seek/nondet",
                createEngine: () =>
                  makeTimelineEngine({
                    triggerTick,
                    bugNonDeterministicSeed: () => {
                      counter += 1;
                      return counter;
                    },
                  }),
                schedule: [{ targetTick: 2, stepsAfterSeek: 1 }],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "non-deterministic-replay");
              assert.strictEqual(v.failureWitness?.phase, "determinism");

              let runIdx = 0;
              const vIntermediate = C.verifySeekEquivalence({
                seamId: "seek/nondet-intermediate-step",
                createEngine: () => {
                  runIdx += 1;
                  const myRun = runIdx;
                  let t = 0;
                  return {
                    observe: () => ({ tick: t, state: { v: 0 }, events: [] }),
                    step: () => {
                      t += 1;
                      return {
                        tick: t,
                        state: { v: t === 1 ? myRun : t * 10 },
                        events: [],
                      };
                    },
                    seek: (target) => {
                      t = target;
                      return {
                        tick: t,
                        state: { v: target === 0 ? 0 : target * 10 },
                        events: [],
                      };
                    },
                  };
                },
                schedule: [{ targetTick: 2, stepsAfterSeek: 0 }],
              });
              assertValidVerdict(vIntermediate);
              assert.isFalse(vIntermediate.accepted);
              assert.include(
                codesOf(vIntermediate),
                "non-deterministic-replay"
              );
              assert.strictEqual(
                vIntermediate.failureWitness?.phase,
                "determinism"
              );
              return;
            }
            if (fault === 2) {
              const v = C.verifySeekEquivalence({
                seamId: "seek/empty",
                createEngine: () => makeTimelineEngine({ triggerTick }),
                schedule: [],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "empty-schedule");
              return;
            }
            if (fault === 3) {
              const badTicks = [
                -1,
                -0,
                1.5,
                Number.NaN,
                Number.POSITIVE_INFINITY,
                Number.MAX_SAFE_INTEGER,
              ];
              for (const bad of badTicks) {
                const v = C.verifySeekEquivalence({
                  seamId: "seek/bad-tick",
                  createEngine: () => makeTimelineEngine({ triggerTick }),
                  schedule: [{ targetTick: bad, stepsAfterSeek: 1 }],
                });
                assertValidVerdict(v);
                assert.isFalse(v.accepted);
                assert.include(codesOf(v), "invalid-tick");
              }
              return;
            }
            if (fault === 4) {
              const v = C.verifySeekEquivalence({
                seamId: "seek/oob",
                createEngine: () => makeTimelineEngine({ triggerTick }),
                maxTick: 4,
                schedule: [{ targetTick: 3, stepsAfterSeek: 2 }],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "tick-out-of-range");
              return;
            }
            if (fault === 5) {
              const v = C.verifySeekEquivalence({
                seamId: "seek/neg-zero-drift",
                createEngine: () => {
                  let t = 0;
                  let sought = false;
                  return {
                    observe: () => ({ tick: t, state: { v: 0 }, events: [] }),
                    step: () => {
                      t += 1;
                      return {
                        tick: t,
                        state: { v: sought ? -0 : 0 },
                        events: [],
                      };
                    },
                    seek: (target) => {
                      t = target;
                      sought = true;
                      return { tick: t, state: { v: -0 }, events: [] };
                    },
                  };
                },
                schedule: [{ targetTick: 1, stepsAfterSeek: 1 }],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "state-divergence");
              return;
            }
            if (fault === 6) {
              const v = C.verifySeekEquivalence({
                seamId: "seek/nan-forbid",
                createEngine: () => {
                  let t = 0;
                  return {
                    observe: () => ({
                      tick: 0,
                      state: { v: Number.NaN },
                      events: [],
                    }),
                    step: () => {
                      t += 1;
                      return { tick: t, state: { v: Number.NaN }, events: [] };
                    },
                    seek: (target) => {
                      t = target;
                      return { tick: t, state: { v: Number.NaN }, events: [] };
                    },
                  };
                },
                schedule: [{ targetTick: 1, stepsAfterSeek: 0 }],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "non-deterministic-replay");
              return;
            }
            if (fault === 7) {
              const v = C.verifySeekEquivalence({
                seamId: "seek/throw",
                createEngine: () => ({
                  observe: () => ({ tick: 0, state: {}, events: [] }),
                  step: () => ({ tick: 1, state: {}, events: [] }),
                  seek: () => {
                    throw new Error("seek panic");
                  },
                }),
                schedule: [{ targetTick: 1, stepsAfterSeek: 0 }],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "runtime-error");
              return;
            }
            if (fault === 8) {
              const v = C.verifySeekEquivalence({
                seamId: "seek/wrong-tick",
                createEngine: () => {
                  let t = 0;
                  return {
                    observe: () => ({ tick: 0, state: {}, events: [] }),
                    step: () => {
                      t += 1;
                      return { tick: t, state: {}, events: [] };
                    },
                    seek: (target) => ({
                      tick: target + 1,
                      state: {},
                      events: [],
                    }),
                  };
                },
                schedule: [{ targetTick: 1, stepsAfterSeek: 0 }],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "tick-mismatch");
              return;
            }
            if (fault === 9) {
              const v = C.evaluateSeekEquivalence({
                schemaVersion: C.SEEK_EQUIVALENCE_SCHEMA_VERSION,
                seamId: "seek/missing-run",
                referenceTrace: [
                  { tick: 0, state: { x: 0 }, events: [] },
                  { tick: 1, state: { x: 1 }, events: [] },
                ],
                schedule: [
                  { targetTick: 1, stepsAfterSeek: 0 },
                  { targetTick: 0, stepsAfterSeek: 1 },
                ],
                seekRuns: [
                  {
                    scheduleIndex: 0,
                    targetTick: 1,
                    observations: [{ tick: 1, state: { x: 1 }, events: [] }],
                  },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "missing-seek-run");
              return;
            }
            const dupJson =
              '{"schemaVersion":"seek-equivalence/1","seamId":"dup","seamId":"dup","referenceTrace":[],"schedule":[],"seekRuns":[]}';
            const vDup = C.evaluateSeekEquivalenceJson(dupJson);
            assertValidVerdict(vDup);
            assert.isFalse(vDup.accepted);
            assert.include(codesOf(vDup), "invalid-input");

            const vMutable = C.verifySeekEquivalence({
              seamId: "seek/mutable-buffer-sound",
              createEngine: () => {
                const shared = { pos: 0 };
                let t = 0;
                return {
                  observe: () => ({ tick: t, state: shared, events: [] }),
                  step: () => {
                    t += 1;
                    shared.pos = t * 2;
                    return { tick: t, state: shared, events: [] };
                  },
                  seek: (target) => {
                    t = target;
                    shared.pos = target * 2;
                    return { tick: t, state: shared, events: [] };
                  },
                };
              },
              schedule: [
                { targetTick: 3, stepsAfterSeek: 2 },
                { targetTick: 0, stepsAfterSeek: 2 },
                { targetTick: 2, stepsAfterSeek: 0 },
              ],
            });
            assertValidVerdict(vMutable);
            assert.isTrue(vMutable.accepted);
          }),
      })
  );
};
