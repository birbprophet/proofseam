import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { checkTapeRuns } from "../tape-replay.fake.ts";

const codesOf = (v: C.SeekEquivalenceVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (f) => f.code));

const assertValidVerdict = (v: C.SeekEquivalenceVerdict) => {
  assert.isTrue(Result.isSuccess(S.decodeResult(C.SeekEquivalenceVerdict)(v)));
  assert.strictEqual(v.accepted, v.violations.length === 0);
  if (v.accepted) assert.isNull(v.failureWitness);
  assert.match(v.verdictDigest, /^sha256:[0-9a-f]{64}$/u);
};

const makeTimelineEngine = (o: {
  readonly triggerTick: number;
  readonly bugForgetLastEmittedTick?: boolean;
  readonly bugStaleCacheOnZero?: boolean;
  readonly bugNonDeterministicSeed?: () => number;
}): C.SeekableEngine => {
  let tick = 0;
  let pos = 0;
  let lastEmittedTick = -1;
  let staleOffset = 0;
  const jitter = o.bugNonDeterministicSeed ? o.bugNonDeterministicSeed() : 0;

  const computeAt = (t: number) => {
    const nextPos = t * 3 + jitter + staleOffset;
    const emitted: Array<{ readonly kind: string; readonly tick: number }> = [];
    if (t >= o.triggerTick && lastEmittedTick < o.triggerTick) {
      emitted.push({ kind: "milestone", tick: o.triggerTick });
      lastEmittedTick = t;
    }
    return { nextPos, emitted };
  };

  let lastEvents: ReadonlyArray<unknown> = [];

  const advanceTo = (target: number): C.SeekObservation => {
    const savedLastEmitted = lastEmittedTick;
    const savedStale = staleOffset;
    tick = 0;
    pos = 0;
    lastEmittedTick = o.bugForgetLastEmittedTick ? savedLastEmitted : -1;
    staleOffset = o.bugStaleCacheOnZero && target === 0 ? savedStale + 1 : 0;
    lastEvents = [];
    if (target === 0) {
      const r = computeAt(0);
      pos = r.nextPos;
      lastEvents = r.emitted;
      return { tick: 0, state: { pos, tick: 0 }, events: lastEvents };
    }
    for (let t = 1; t <= target; t += 1) {
      tick = t;
      const r = computeAt(t);
      pos = r.nextPos;
      lastEvents = r.emitted;
    }
    return { tick, state: { pos, tick }, events: lastEvents };
  };

  return {
    observe: () => {
      const r =
        tick === 0 ? computeAt(0) : { nextPos: pos, emitted: lastEvents };
      pos = r.nextPos;
      lastEvents = r.emitted;
      return { tick, state: { pos, tick }, events: lastEvents };
    },
    step: () => {
      tick += 1;
      const r = computeAt(tick);
      pos = r.nextPos;
      lastEvents = r.emitted;
      return { tick, state: { pos, tick }, events: lastEvents };
    },
    seek: (targetTick: number) => advanceTo(targetTick),
  };
};

describe("universal seek / state-reset equivalence law MBT", () => {
  it.effect(
    "proves runFromZero(t) == seekAndStep(t) across arbitrary forward, backward, repeated, and zero-step schedules",
    () =>
      checkTapeRuns({
        seed: 0x2843_0001,
        runs: 70,
        concurrency: 4,
        gen: (t) => {
          const maxTick = t.int(8, 25);
          const triggerTick = t.int(1, maxTick - 1);
          const len = t.int(3, 12);
          const schedule: Array<C.SeekScheduleStep> = [];
          for (let i = 0; i < len; i += 1) {
            let targetTick = t.int(0, maxTick);
            if (i === 0) targetTick = 0;
            else if (i === 1) targetTick = t.int(1, maxTick);
            const maxPost = Math.min(4, maxTick - targetTick);
            const stepsAfterSeek = t.int(0, maxPost);
            schedule.push({ targetTick, stepsAfterSeek });
          }
          return { maxTick, triggerTick, schedule };
        },
        prop: ({ maxTick, triggerTick, schedule }) =>
          Effect.sync(() => {
            const createEngine = () => makeTimelineEngine({ triggerTick });
            const v1 = C.verifySeekEquivalence({
              seamId: "timeline/sound-seek",
              createEngine,
              schedule,
              maxTick,
            });
            const v2 = C.verifySeekEquivalence({
              seamId: "timeline/sound-seek",
              createEngine,
              schedule,
              maxTick,
            });
            assertValidVerdict(v1);
            assert.isTrue(v1.accepted);
            assert.strictEqual(v1.operationsChecked, schedule.length);
            assert.deepStrictEqual(v2, v1);

            const ref = createEngine();
            const referenceTrace: Array<C.SeekObservation> = [ref.observe()];
            for (let t = 1; t <= v1.horizon; t += 1) {
              referenceTrace.push(ref.step());
            }
            const sut = createEngine();
            const seekRuns: Array<C.SeekRunTrace> = Arr.map(
              schedule,
              (op, scheduleIndex) => {
                const observations: Array<C.SeekObservation> = [
                  sut.seek(op.targetTick),
                ];
                for (let k = 1; k <= op.stepsAfterSeek; k += 1) {
                  observations.push(sut.step());
                }
                return {
                  scheduleIndex,
                  targetTick: op.targetTick,
                  observations,
                };
              }
            );
            const traceInput: C.SeekEquivalenceTraceInput = {
              schemaVersion: C.SEEK_EQUIVALENCE_SCHEMA_VERSION,
              seamId: "timeline/sound-seek",
              maxTick,
              referenceTrace,
              referenceReplayTrace: referenceTrace,
              schedule,
              seekRuns,
            };
            const vTrace = C.evaluateSeekEquivalence(traceInput);
            const vJson = C.evaluateSeekEquivalenceJson(
              C.encodeTraceJson(traceInput)
            );
            assertValidVerdict(vTrace);
            assert.isTrue(vTrace.accepted);
            assert.deepStrictEqual(vTrace, v1);
            assert.deepStrictEqual(vJson, v1);
          }),
      })
  );

  it.effect(
    "automatically catches lastEmittedTick unreset hidden state and shrinks failing schedule witness deterministically",
    () =>
      checkTapeRuns({
        seed: 0x2843_0002,
        runs: 60,
        concurrency: 4,
        gen: (t) => {
          const triggerTick = t.int(2, 10);
          const prefixOps = Arr.makeBy(t.int(0, 3), () => ({
            targetTick: t.int(0, triggerTick - 1),
            stepsAfterSeek: t.int(0, 1),
          }));
          const highTick = t.int(triggerTick, triggerTick + 4);
          const middleOps = Arr.makeBy(t.int(0, 3), () => ({
            targetTick: t.int(triggerTick, triggerTick + 4),
            stepsAfterSeek: 0,
          }));
          const rewindTick = t.int(0, triggerTick - 1);
          const rewindSteps = triggerTick - rewindTick + t.int(0, 2);
          const schedule: ReadonlyArray<C.SeekScheduleStep> = [
            ...prefixOps,
            { targetTick: highTick, stepsAfterSeek: 0 },
            ...middleOps,
            { targetTick: rewindTick, stepsAfterSeek: rewindSteps },
          ];
          return { triggerTick, schedule };
        },
        prop: ({ triggerTick, schedule }) =>
          Effect.sync(() => {
            const createBuggy = () =>
              makeTimelineEngine({
                triggerTick,
                bugForgetLastEmittedTick: true,
              });
            const v1 = C.verifySeekEquivalence({
              seamId: "timeline/lastEmittedTick-bug",
              createEngine: createBuggy,
              schedule,
            });
            const v2 = C.verifySeekEquivalence({
              seamId: "timeline/lastEmittedTick-bug",
              createEngine: createBuggy,
              schedule,
            });
            assertValidVerdict(v1);
            assert.isFalse(v1.accepted);
            assert.deepStrictEqual(v2, v1);
            assert.include(codesOf(v1), "event-count-mismatch");
            assert.isNotNull(v1.failureWitness);
            const minimal = v1.failureWitness.minimalFailingSchedule;
            assert.isAtLeast(minimal.length, 1);
            assert.isAtMost(minimal.length, 2);
            assert.isAtMost(minimal.length, schedule.length);

            const replayMinimal = C.verifySeekEquivalence({
              seamId: "timeline/lastEmittedTick-replay",
              createEngine: createBuggy,
              schedule: minimal,
              shrinkWitness: false,
            });
            assertValidVerdict(replayMinimal);
            assert.isFalse(replayMinimal.accepted);
            assert.include(codesOf(replayMinimal), "event-count-mismatch");
          }),
      })
  );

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

  it.effect(
    "enforces failed-load fault-injection isolation proving post-error runs are bit-identical (state + events) to clean runs",
    () =>
      checkTapeRuns({
        seed: 0x2843_0004,
        runs: 60,
        concurrency: 4,
        gen: (t, run) => ({
          mode: run % 7,
          triggerTick: t.int(2, 8),
          postSeekTick: t.int(0, 5),
          postSteps: t.int(1, 4),
          seedVal: t.int(1, 500_000),
        }),
        prop: ({ mode, triggerTick, postSeekTick, postSteps, seedVal }) =>
          Effect.sync(() => {
            const caseId = `case/failed-load/${String(seedVal)}`;
            const makeFaultableEngine = (opts: {
              readonly swallowFault?: boolean;
              readonly throwArbitraryFault?: boolean;
              readonly untypedFaultRejection?: boolean;
              readonly wrongFaultId?: boolean;
              readonly leakStateAfterFault?: boolean;
              readonly leakTinyStateBias?: number;
              readonly leakEventAfterFault?: boolean;
              readonly leakTinyEventBias?: number;
              readonly omitHandler?: boolean;
            }): C.SeekableEngine => {
              let tick = 0;
              let pos = 0;
              let lastEmittedTick = -1;
              let leakedBias = 0;
              let leakedGhostEvent = false;
              let leakedEventBias = 0;

              const computeAt = (t: number) => {
                const nextPos = t * 3 + leakedBias;
                const emitted: Array<{
                  readonly kind: string;
                  readonly tick: number;
                  readonly delta?: number;
                }> = [];
                if (t >= triggerTick && lastEmittedTick < triggerTick) {
                  emitted.push({
                    kind: "milestone",
                    tick: triggerTick,
                    delta: 1 + leakedEventBias,
                  });
                  lastEmittedTick = t;
                }
                if (leakedGhostEvent) {
                  emitted.push({ kind: "stale-fault-residue", tick: t });
                }
                return { nextPos, emitted };
              };

              let lastEvents: ReadonlyArray<unknown> = [];

              const makeObs = (): C.SeekObservation => ({
                tick,
                state: {
                  pos: C.encodeIeee754F64(
                    pos,
                    leakedBias === 0 ? "clean" : "contaminated"
                  ),
                  tick,
                },
                events: lastEvents,
              });

              const advanceTo = (target: number): C.SeekObservation => {
                tick = 0;
                pos = 0;
                lastEmittedTick = -1;
                lastEvents = [];
                if (target === 0) {
                  const r = computeAt(0);
                  pos = r.nextPos;
                  lastEvents = r.emitted;
                  return makeObs();
                }
                for (let t = 1; t <= target; t += 1) {
                  tick = t;
                  const r = computeAt(t);
                  pos = r.nextPos;
                  lastEvents = r.emitted;
                }
                return makeObs();
              };

              const base: C.SeekableEngine = {
                observe: () => {
                  const r =
                    tick === 0
                      ? computeAt(0)
                      : { nextPos: pos, emitted: lastEvents };
                  pos = r.nextPos;
                  lastEvents = r.emitted;
                  return makeObs();
                },
                step: () => {
                  tick += 1;
                  const r = computeAt(tick);
                  pos = r.nextPos;
                  lastEvents = r.emitted;
                  return makeObs();
                },
                seek: (targetTick: number) => advanceTo(targetTick),
              };

              if (opts.omitHandler) return base;
              return {
                ...base,
                attemptFailedLoad: (faultId: string) => {
                  if (opts.leakStateAfterFault) leakedBias = 0.5;
                  if (opts.leakTinyStateBias !== undefined)
                    leakedBias = opts.leakTinyStateBias;
                  if (opts.leakEventAfterFault) leakedGhostEvent = true;
                  if (opts.leakTinyEventBias !== undefined)
                    leakedEventBias = opts.leakTinyEventBias;
                  if (opts.throwArbitraryFault) {
                    throw new TypeError("unexpected null deref during load");
                  }
                  if (opts.swallowFault) return Result.succeed(undefined);
                  if (opts.untypedFaultRejection) {
                    return Result.fail({
                      _tag: "load-rejected",
                      faultId,
                      reason: "   ",
                    });
                  }
                  if (opts.wrongFaultId) {
                    return Result.fail({
                      _tag: "load-rejected",
                      faultId: "different-fault-id",
                      reason: "wrong attribution",
                    });
                  }
                  return Result.fail({
                    _tag: "load-rejected",
                    faultId,
                    reason: "corrupt-snapshot-header",
                    code: "E_CORRUPT_HEADER",
                  });
                },
              };
            };

            const schedule: ReadonlyArray<C.SeekScheduleStep> = [
              { targetTick: 2, stepsAfterSeek: 1 },
              {
                kind: "failed-load",
                targetTick: 0,
                stepsAfterSeek: 0,
                faultId: "corrupt-scene-v1",
                reason: "truncated header",
                payload: { bytes: 12 },
              },
              { targetTick: postSeekTick, stepsAfterSeek: postSteps },
            ];

            if (mode === 0) {
              const v = C.verifySeekEquivalence({
                seamId: "timeline/failed-load-clean",
                target: "wasm",
                seed: seedVal,
                caseId,
                createEngine: () => makeFaultableEngine({}),
                schedule,
              });
              assertValidVerdict(v);
              assert.isTrue(v.accepted);
              assert.strictEqual(v.directions.failedLoad, 1);
              return;
            }

            if (mode === 1) {
              const v = C.verifySeekEquivalence({
                seamId: "timeline/failed-load-state-leak",
                target: "wasm",
                seed: seedVal,
                caseId,
                createEngine: () =>
                  makeFaultableEngine({ leakStateAfterFault: true }),
                schedule,
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "post-failed-load-contamination");
              assert.isNotNull(v.failureWitness);
              assert.strictEqual(v.failureWitness.phase, "post-failed-load");
              assert.strictEqual(v.failureWitness.target, "wasm");
              assert.strictEqual(v.failureWitness.seed, seedVal);
              assert.strictEqual(v.failureWitness.caseId, caseId);
              assert.strictEqual(v.failureWitness.field, "pos");
              assert.isNotEmpty(v.failureWitness.expected);
              assert.isNotEmpty(v.failureWitness.actual);
              return;
            }

            if (mode === 2) {
              const v = C.verifySeekEquivalence({
                seamId: "timeline/failed-load-event-leak",
                target: "native-rust",
                seed: seedVal,
                caseId,
                createEngine: () =>
                  makeFaultableEngine({ leakEventAfterFault: true }),
                schedule,
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "post-failed-load-contamination");
              assert.strictEqual(v.failureWitness?.phase, "post-failed-load");
              assert.strictEqual(v.failureWitness?.target, "native-rust");
              assert.strictEqual(v.failureWitness?.seed, seedVal);
              assert.strictEqual(v.failureWitness?.caseId, caseId);
              return;
            }

            if (mode === 3) {
              const v = C.verifySeekEquivalence({
                seamId: "timeline/failed-load-swallowed",
                target: "wasm",
                seed: seedVal,
                caseId,
                createEngine: () => makeFaultableEngine({ swallowFault: true }),
                schedule,
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "failed-load-not-rejected");
              assert.strictEqual(v.failureWitness?.phase, "failed-load");
              assert.strictEqual(v.failureWitness?.actual, '["accepted"]');
              assert.strictEqual(v.failureWitness?.target, "wasm");
              assert.strictEqual(v.failureWitness?.seed, seedVal);
              assert.strictEqual(v.failureWitness?.caseId, caseId);

              const vThrown = C.verifySeekEquivalence({
                seamId: "timeline/failed-load-arbitrary-throw",
                target: "wasm",
                seed: seedVal,
                caseId,
                createEngine: () =>
                  makeFaultableEngine({ throwArbitraryFault: true }),
                schedule,
              });
              assertValidVerdict(vThrown);
              assert.isFalse(vThrown.accepted);
              assert.include(codesOf(vThrown), "runtime-error");
              assert.strictEqual(vThrown.failureWitness?.phase, "failed-load");

              const vUntyped = C.verifySeekEquivalence({
                seamId: "timeline/failed-load-untyped",
                target: "wasm",
                seed: seedVal,
                caseId,
                createEngine: () =>
                  makeFaultableEngine({ untypedFaultRejection: true }),
                schedule,
              });
              assertValidVerdict(vUntyped);
              assert.isFalse(vUntyped.accepted);
              assert.include(codesOf(vUntyped), "failed-load-not-rejected");

              const vWrongId = C.verifySeekEquivalence({
                seamId: "timeline/failed-load-wrong-id",
                target: "wasm",
                seed: seedVal,
                caseId,
                createEngine: () => makeFaultableEngine({ wrongFaultId: true }),
                schedule,
              });
              assertValidVerdict(vWrongId);
              assert.isFalse(vWrongId.accepted);
              assert.include(codesOf(vWrongId), "failed-load-not-rejected");
              return;
            }

            if (mode === 4) {
              const v = C.verifySeekEquivalence({
                seamId: "timeline/failed-load-no-handler",
                target: "wasm",
                seed: seedVal,
                caseId,
                createEngine: () => makeFaultableEngine({ omitHandler: true }),
                schedule,
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "failed-load-not-rejected");
              assert.strictEqual(v.failureWitness?.phase, "failed-load");
              assert.strictEqual(
                v.failureWitness?.actual,
                '["missing-handler"]'
              );

              const generousTol: C.SeamFloatPolicy = {
                mode: "exact",
                fieldPolicies: {
                  pos: {
                    mode: "abs",
                    epsilon: 0.1,
                    reason: "normal seek rounding tolerance",
                  },
                },
              };
              const vTinyStateLeak = C.verifySeekEquivalence({
                seamId: "timeline/failed-load-zero-tol-state",
                target: "wasm",
                seed: seedVal,
                caseId,
                tolerance: generousTol,
                createEngine: () =>
                  makeFaultableEngine({ leakTinyStateBias: 1e-4 }),
                schedule: [
                  {
                    kind: "failed-load",
                    targetTick: 0,
                    stepsAfterSeek: 0,
                    faultId: "corrupt-scene-v1",
                  },
                ],
              });
              assertValidVerdict(vTinyStateLeak);
              assert.isFalse(vTinyStateLeak.accepted);
              assert.include(
                codesOf(vTinyStateLeak),
                "post-failed-load-contamination"
              );
              assert.strictEqual(
                vTinyStateLeak.failureWitness?.phase,
                "post-failed-load"
              );

              const vTinyStepLeak = C.verifySeekEquivalence({
                seamId: "timeline/failed-load-zero-tol-step",
                target: "wasm",
                seed: seedVal,
                caseId,
                tolerance: generousTol,
                createEngine: () => {
                  let leaked = false;
                  let curTick = 0;
                  return {
                    observe: () => ({
                      tick: curTick,
                      state: { pos: C.encodeIeee754F64(curTick * 2) },
                      events: [],
                    }),
                    step: () => {
                      curTick += 1;
                      return {
                        tick: curTick,
                        state: {
                          pos: C.encodeIeee754F64(
                            curTick * 2 + (leaked ? 1e-4 : 0)
                          ),
                        },
                        events: [],
                      };
                    },
                    seek: (t: number) => {
                      curTick = t;
                      return {
                        tick: curTick,
                        state: { pos: C.encodeIeee754F64(curTick * 2) },
                        events: [],
                      };
                    },
                    attemptFailedLoad: (faultId: string) => {
                      leaked = true;
                      return Result.fail({
                        _tag: "load-rejected",
                        faultId,
                        reason: "bad snapshot",
                      });
                    },
                  };
                },
                schedule: [
                  {
                    kind: "failed-load",
                    targetTick: 0,
                    stepsAfterSeek: 2,
                    faultId: "corrupt-scene-v1",
                  },
                ],
              });
              assertValidVerdict(vTinyStepLeak);
              assert.isFalse(vTinyStepLeak.accepted);
              assert.include(
                codesOf(vTinyStepLeak),
                "post-failed-load-contamination"
              );

              const vTinyEventLeak = C.verifySeekEquivalence({
                seamId: "timeline/failed-load-zero-tol-event",
                target: "wasm",
                seed: seedVal,
                caseId,
                tolerance: generousTol,
                createEngine: () =>
                  makeFaultableEngine({ leakTinyEventBias: 1e-4 }),
                schedule: [
                  {
                    kind: "failed-load",
                    targetTick: 0,
                    stepsAfterSeek: 0,
                    faultId: "corrupt-scene-v1",
                  },
                  { targetTick: triggerTick, stepsAfterSeek: 1 },
                ],
              });
              assertValidVerdict(vTinyEventLeak);
              assert.isFalse(vTinyEventLeak.accepted);
              assert.include(
                codesOf(vTinyEventLeak),
                "post-failed-load-contamination"
              );
              return;
            }

            if (mode === 5) {
              const refObs0: C.SeekObservation = {
                tick: 0,
                state: { x: C.encodeIeee754F64(0, "0.0") },
                events: [],
              };
              const refObs1: C.SeekObservation = {
                tick: 1,
                state: { x: C.encodeIeee754F64(1, "1.0") },
                events: [],
              };
              const validRej: C.SeekLoadRejection = {
                _tag: "load-rejected",
                faultId: "bad-shader",
                reason: "corrupt shader bytecode",
              };
              const vNotRejected = C.evaluateSeekEquivalence({
                schemaVersion: C.SEEK_EQUIVALENCE_SCHEMA_VERSION,
                seamId: "timeline/declarative-failed-load",
                target: "wgsl",
                seed: seedVal,
                caseId,
                referenceTrace: [refObs0, refObs1],
                schedule: [
                  {
                    kind: "failed-load",
                    targetTick: 0,
                    stepsAfterSeek: 0,
                    faultId: "bad-shader",
                  },
                  { targetTick: 0, stepsAfterSeek: 1 },
                ],
                seekRuns: [
                  {
                    scheduleIndex: 0,
                    targetTick: 0,
                    faultRejected: false,
                    faultRejection: validRej,
                    observations: [refObs0],
                  },
                  {
                    scheduleIndex: 1,
                    targetTick: 0,
                    observations: [refObs0, refObs1],
                  },
                ],
              });
              assertValidVerdict(vNotRejected);
              assert.isFalse(vNotRejected.accepted);
              assert.include(codesOf(vNotRejected), "failed-load-not-rejected");

              const vMissingAttribution = C.evaluateSeekEquivalence({
                schemaVersion: C.SEEK_EQUIVALENCE_SCHEMA_VERSION,
                seamId: "timeline/declarative-missing-attribution",
                target: "wgsl",
                seed: seedVal,
                caseId,
                referenceTrace: [refObs0, refObs1],
                schedule: [
                  {
                    kind: "failed-load",
                    targetTick: 0,
                    stepsAfterSeek: 0,
                    faultId: "bad-shader",
                  },
                  { targetTick: 0, stepsAfterSeek: 1 },
                ],
                seekRuns: [
                  {
                    scheduleIndex: 0,
                    targetTick: 0,
                    faultRejected: true,
                    observations: [refObs0],
                  },
                  {
                    scheduleIndex: 1,
                    targetTick: 0,
                    observations: [refObs0, refObs1],
                  },
                ],
              });
              assertValidVerdict(vMissingAttribution);
              assert.isFalse(vMissingAttribution.accepted);
              assert.include(
                codesOf(vMissingAttribution),
                "failed-load-not-rejected"
              );

              const vClean = C.evaluateSeekEquivalenceJson(
                JSON.stringify({
                  schemaVersion: C.SEEK_EQUIVALENCE_SCHEMA_VERSION,
                  seamId: "timeline/declarative-failed-load",
                  target: "wgsl",
                  seed: seedVal,
                  caseId,
                  referenceTrace: [refObs0, refObs1],
                  schedule: [
                    {
                      kind: "failed-load",
                      targetTick: 0,
                      stepsAfterSeek: 0,
                      faultId: "bad-shader",
                    },
                    { targetTick: 0, stepsAfterSeek: 1 },
                  ],
                  seekRuns: [
                    {
                      scheduleIndex: 0,
                      targetTick: 0,
                      faultRejected: true,
                      faultRejection: validRej,
                      observations: [
                        {
                          tick: 0,
                          state: {
                            x: C.encodeIeee754F64(0, "ignored-display"),
                          },
                          events: [],
                        },
                      ],
                    },
                    {
                      scheduleIndex: 1,
                      targetTick: 0,
                      observations: [
                        {
                          tick: 0,
                          state: {
                            x: C.encodeIeee754F64(0, "ignored-display"),
                          },
                          events: [],
                        },
                        {
                          tick: 1,
                          state: {
                            x: C.encodeIeee754F64(1, "ignored-display"),
                          },
                          events: [],
                        },
                      ],
                    },
                  ],
                })
              );
              assertValidVerdict(vClean);
              assert.isTrue(vClean.accepted);
              assert.strictEqual(vClean.directions.failedLoad, 1);
              return;
            }

            const vPostContam = C.evaluateSeekEquivalence({
              schemaVersion: C.SEEK_EQUIVALENCE_SCHEMA_VERSION,
              seamId: "timeline/declarative-post-fault-contam",
              target: "wgsl",
              seed: seedVal,
              caseId,
              tolerance: {
                mode: "exact",
                fieldPolicies: {
                  x: {
                    mode: "abs",
                    epsilon: 10,
                    signedZeroPolicy: "equivalent",
                    reason: "must be ignored post-failed-load",
                  },
                },
              },
              referenceTrace: [
                { tick: 0, state: { x: C.encodeIeee754F64(0) }, events: [] },
                { tick: 1, state: { x: C.encodeIeee754F64(1) }, events: [] },
              ],
              schedule: [
                {
                  kind: "failed-load",
                  targetTick: 0,
                  stepsAfterSeek: 0,
                  faultId: "bad-scene",
                },
                { targetTick: 0, stepsAfterSeek: 1 },
              ],
              seekRuns: [
                {
                  scheduleIndex: 0,
                  targetTick: 0,
                  faultRejected: true,
                  faultRejection: {
                    _tag: "load-rejected",
                    faultId: "bad-scene",
                    reason: "invalid scene",
                  },
                  observations: [
                    {
                      tick: 0,
                      state: { x: C.encodeIeee754F64(0) },
                      events: [],
                    },
                  ],
                },
                {
                  scheduleIndex: 1,
                  targetTick: 0,
                  observations: [
                    {
                      tick: 0,
                      state: { x: C.encodeIeee754F64(0) },
                      events: [],
                    },
                    {
                      tick: 1,
                      state: { x: C.encodeIeee754F64(1.0001) },
                      events: [],
                    },
                  ],
                },
              ],
            });
            assertValidVerdict(vPostContam);
            assert.isFalse(vPostContam.accepted);
            assert.include(
              codesOf(vPostContam),
              "post-failed-load-contamination"
            );
            assert.strictEqual(vPostContam.failureWitness?.target, "wgsl");
            assert.strictEqual(vPostContam.failureWitness?.tick, 1);
            assert.strictEqual(vPostContam.failureWitness?.field, "x");
            assert.strictEqual(vPostContam.failureWitness?.seed, seedVal);
            assert.strictEqual(vPostContam.failureWitness?.caseId, caseId);
          }),
      })
  );
});
