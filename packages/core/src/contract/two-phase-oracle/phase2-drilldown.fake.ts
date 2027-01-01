import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import { runPrecisionScenario } from "./drilldown-precision.fake.ts";
import { runStructuralScenario } from "./drilldown-structural.fake.ts";

export const registerPhase2Drilldown = (): void => {
  it.effect(
    "drills down diverging ticks to every {target, tick, entity, field, expected, actual, distance, seed, caseId} with IEEE-754 bits and per-field named tolerances",
    () =>
      checkTapeRuns({
        seed: 0x2844_0003,
        runs: 60,
        concurrency: 4,
        gen: (t, run) => ({
          scenario: run % 9,
          divergingTick: t.int(10, 500),
          seedVal: t.int(1, 999_999),
        }),
        prop: ({ scenario, divergingTick, seedVal }) =>
          Effect.sync(() => {
            const caseId = `case/drill/${String(seedVal)}`;
            const posZeroF64: C.Ieee754BitsF64 = {
              kind: "f64",
              bits: "0000000000000000",
              display: "+0.0",
            };
            const negZeroF64: C.Ieee754BitsF64 = {
              kind: "f64",
              bits: "8000000000000000",
              display: "-0.0",
            };
            const oneF32: C.Ieee754BitsF32 = {
              kind: "f32",
              bits: "3f800000",
              display: "1.0",
            };
            const onePlus1UlpF32: C.Ieee754BitsF32 = {
              kind: "f32",
              bits: "3f800001",
              display: "1.0+1ulp",
            };
            const onePlus5UlpF32: C.Ieee754BitsF32 = {
              kind: "f32",
              bits: "3f800005",
              display: "1.0+5ulp",
            };
            const refEntities: ReadonlyArray<C.TickEntitySnapshot> = [
              {
                entity: "player-0",
                fields: {
                  x: oneF32,
                  y: posZeroF64,
                },
              },
              {
                entity: "ball-1",
                fields: {
                  vx: C.encodeIeee754F64(12.5, "12.5"),
                  vy: C.encodeIeee754F64(-3.25, "-3.25"),
                },
              },
            ];
            const wgslEntities: ReadonlyArray<C.TickEntitySnapshot> = [
              {
                entity: "player-0",
                fields: {
                  x: onePlus1UlpF32,
                  y: negZeroF64,
                },
              },
              {
                entity: "ball-1",
                fields: {
                  vx: C.encodeIeee754F64(12.5, "human-label-ignored"),
                  vy: C.encodeIeee754F64(-3.5, "-3.5"),
                },
              },
            ];

            assert.strictEqual(
              C.computeTickSnapshotDigest(divergingTick, refEntities),
              C.computeTickSnapshotDigest(divergingTick, [
                {
                  entity: "ball-1",
                  fields: {
                    vy: C.encodeIeee754F64(-3.25, "different-display"),
                    vx: C.encodeIeee754F64(12.5, "another-display"),
                  },
                },
                {
                  entity: "player-0",
                  fields: {
                    y: { kind: "f64", bits: "0000000000000000" },
                    x: { kind: "f32", bits: "3f800000" },
                  },
                },
              ])
            );

            if (scenario <= 2) {
              runPrecisionScenario({
                scenario,
                divergingTick,
                seedVal,
                caseId,
                oneF32,
                onePlus1UlpF32,
                onePlus5UlpF32,
                refEntities,
                wgslEntities,
              });
              return;
            }
            runStructuralScenario({
              scenario,
              divergingTick,
              seedVal,
              caseId,
              oneF32,
              onePlus1UlpF32,
              refEntities,
              wgslEntities,
            });
          }),
      })
  );
};
