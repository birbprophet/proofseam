import { it } from "@effect/vitest";
import type * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import { runFailedLoadDeclarative } from "./failed-load-declarative.fake.ts";
import { runFailedLoadLive } from "./failed-load-live.fake.ts";

export const registerFailedLoadIsolationTests = (): void => {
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
            if (mode <= 4) {
              runFailedLoadLive({
                mode,
                triggerTick,
                seedVal,
                caseId,
                schedule,
              });
              return;
            }
            runFailedLoadDeclarative({ mode, seedVal, caseId });
          }),
      })
  );
};
