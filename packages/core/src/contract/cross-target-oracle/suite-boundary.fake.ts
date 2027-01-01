import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import {
  assertValidVerdict,
  codesOf,
  simulateBouncing,
} from "./shared.fake.ts";

export const registerBoundaryTests = () => {
  it.effect(
    "catches -limit cross-target drift and multi-entity divergence and enforces boundary coverage checks",
    () =>
      checkTapeRuns({
        seed: 0x2842_0004,
        runs: 50,
        concurrency: 4,
        gen: (t) => {
          const limit = t.int(3, 8);
          const entityCount = t.int(2, 5);
          const bugEntity = t.int(0, entityCount - 1);
          const steps = limit * 3 + 4;
          return { limit, entityCount, bugEntity, steps };
        },
        prop: ({ limit, entityCount, bugEntity, steps }) =>
          Effect.sync(() => {
            const healthy = simulateBouncing({
              steps,
              entityCount,
              limit,
            });
            const checks: ReadonlyArray<C.CrossTargetBoundaryCheck> = [
              {
                _tag: "endpoint-coverage",
                name: "x-endpoints",
                fieldPath: "state.entities[*].x",
                limit,
              },
              {
                _tag: "min-entities",
                name: "multi-entity",
                fieldPath: "state.entities",
                minCount: entityCount,
              },
            ];
            const passV = C.evaluateCrossTargetOracle({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "sim/bounce",
              declaredTargets: [...C.STANDARD_SEAM_TARGETS],
              boundaryChecks: checks,
              traces: [
                { target: "native-rust", status: "ok", steps: healthy },
                { target: "wasm", status: "ok", steps: healthy },
                { target: "wgsl", status: "ok", steps: healthy },
              ],
            });
            assertValidVerdict(passV);
            assert.isTrue(passV.accepted);

            const buggyWgsl = simulateBouncing({
              steps,
              entityCount,
              limit,
              negLimitBugEntity: bugEntity,
            });
            const failV = C.evaluateCrossTargetOracle({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "sim/bounce-neg-limit-drift",
              declaredTargets: [...C.STANDARD_SEAM_TARGETS],
              boundaryChecks: checks,
              traces: [
                { target: "native-rust", status: "ok", steps: healthy },
                { target: "wasm", status: "ok", steps: healthy },
                { target: "wgsl", status: "ok", steps: buggyWgsl },
              ],
            });
            assertValidVerdict(failV);
            assert.isFalse(failV.accepted);
            assert.include(codesOf(failV), "trace-divergence");
            assert.isNotNull(failV.firstMismatch);
            assert.strictEqual(
              failV.firstMismatch.fieldPath,
              `state.entities[${String(bugEntity)}].x`
            );

            const missingNegLimitSteps: ReadonlyArray<C.CrossTargetStep> = [
              {
                tick: 0,
                state: {
                  entities: Arr.makeBy(entityCount, (i) => ({
                    id: i,
                    x: limit,
                  })),
                },
                events: [],
              },
            ];
            const missingNegV = C.evaluateCrossTargetOracle({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "sim/missing-neg-limit",
              declaredTargets: ["native-rust", "wasm"],
              boundaryChecks: checks,
              traces: [
                {
                  target: "native-rust",
                  status: "ok",
                  steps: missingNegLimitSteps,
                },
                { target: "wasm", status: "ok", steps: missingNegLimitSteps },
              ],
            });
            assertValidVerdict(missingNegV);
            assert.isFalse(missingNegV.accepted);
            assert.include(codesOf(missingNegV), "boundary-check-failed");

            const singleEntitySteps: ReadonlyArray<C.CrossTargetStep> = [
              {
                tick: 0,
                state: { entities: [{ id: 0, x: -limit }] },
                events: [],
              },
              {
                tick: 1,
                state: { entities: [{ id: 0, x: limit }] },
                events: [],
              },
            ];
            const singleEntityV = C.evaluateCrossTargetOracle({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "sim/single-entity",
              declaredTargets: ["native-rust", "wasm"],
              boundaryChecks: checks,
              traces: [
                {
                  target: "native-rust",
                  status: "ok",
                  steps: singleEntitySteps,
                },
                { target: "wasm", status: "ok", steps: singleEntitySteps },
              ],
            });
            assertValidVerdict(singleEntityV);
            assert.isFalse(singleEntityV.accepted);
            assert.include(codesOf(singleEntityV), "boundary-check-failed");

            const badPathV = C.evaluateCrossTargetOracle({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "sim/malformed-path",
              declaredTargets: ["native-rust", "wasm"],
              boundaryChecks: [
                {
                  _tag: "endpoint-coverage",
                  name: "broken-path",
                  fieldPath: "state.entities[*.x",
                  limit,
                },
              ],
              traces: [
                { target: "native-rust", status: "ok", steps: healthy },
                { target: "wasm", status: "ok", steps: healthy },
              ],
            });
            assertValidVerdict(badPathV);
            assert.isFalse(badPathV.accepted);
            assert.include(codesOf(badPathV), "invalid-boundary-check");

            const protoJson =
              '{"schemaVersion":"cross-target-oracle/1","seamId":"proto","__proto__":{"p":1},"declaredTargets":["native-rust","wasm"],"traces":[]}';
            const protoV = C.evaluateCrossTargetOracleJson(protoJson);
            assertValidVerdict(protoV);
            assert.isFalse(protoV.accepted);
            assert.include(codesOf(protoV), "invalid-input");
          }),
      })
  );
};
