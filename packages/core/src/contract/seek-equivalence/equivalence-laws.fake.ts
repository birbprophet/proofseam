import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import {
  assertValidVerdict,
  codesOf,
  makeTimelineEngine,
} from "./fixtures.fake.ts";

export const registerEquivalenceLawTests = (): void => {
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
};
