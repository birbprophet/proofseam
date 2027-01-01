import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import { assertValidVerdict, codesOf, oracleTestOps } from "./shared.fake.ts";

const { permute } = oracleTestOps;

export const registerCoreTests = () => {
  it.effect(
    "accepts identical multi-target traces independent of trace ordering and matches runner and JSON entrypoints",
    () =>
      checkTapeRuns({
        seed: 0x2842_0001,
        runs: 60,
        concurrency: 4,
        gen: (t) => {
          const useStandard = t.int(0, 1) === 1;
          const targets = useStandard
            ? [...C.STANDARD_SEAM_TARGETS]
            : Arr.makeBy(t.int(2, 4), (i) => `custom-target-${String(i)}`);
          const stepCount = t.int(2, 12);
          const steps: ReadonlyArray<C.CrossTargetStep> = Arr.makeBy(
            stepCount,
            (i) => ({
              tick: i * 2,
              state: {
                energy: t.int(-50, 50) / 4,
                entities: Arr.makeBy(t.int(2, 4), (e) => ({
                  id: e,
                  pos: t.int(-20, 20) / 2,
                })),
              },
              events: i % 2 === 0 ? [{ kind: "tick", seq: i }] : [],
            })
          );
          const permutedTargets = permute(t, targets);
          return { targets, permutedTargets, steps };
        },
        prop: ({ targets, permutedTargets, steps }) =>
          Effect.sync(() => {
            const tracesA: ReadonlyArray<C.CrossTargetTrace> = Arr.map(
              targets,
              (target) => ({ target, status: "ok", steps })
            );
            const tracesB: ReadonlyArray<C.CrossTargetTrace> = Arr.map(
              permutedTargets,
              (target) => ({ target, status: "ok", steps })
            );
            const inputA: C.CrossTargetOracleInput = {
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "physics/cross-target",
              declaredTargets: targets,
              traces: tracesA,
            };
            const inputB: C.CrossTargetOracleInput = {
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "physics/cross-target",
              declaredTargets: permutedTargets,
              traces: tracesB,
            };
            const vA = C.evaluateCrossTargetOracle(inputA);
            const vB = C.evaluateCrossTargetOracle(inputB);
            const vJson = C.evaluateCrossTargetOracleJson(
              C.encodeTraceJson(inputA)
            );
            const vRun = C.runCrossTargetOracle({
              seamId: "physics/cross-target",
              declaredTargets: targets,
              runners: Arr.map(targets, (target) => ({
                target,
                run: () => steps,
              })),
            });
            assertValidVerdict(vA);
            assert.isTrue(vA.accepted);
            assert.strictEqual(vA.stepsChecked, steps.length);
            assert.deepStrictEqual(vB, vA);
            assert.deepStrictEqual(vJson, vA);
            assert.deepStrictEqual(vRun, vA);
          }),
      })
  );

  it.effect(
    "enforces fail-closed target completeness, step/event alignment, and runner error capture",
    () =>
      checkTapeRuns({
        seed: 0x2842_0002,
        runs: 70,
        concurrency: 4,
        gen: (t) => ({
          fault: t.int(0, 10),
          stepCount: t.int(2, 6),
        }),
        prop: ({ fault, stepCount }) =>
          Effect.sync(() => {
            const baseSteps: ReadonlyArray<C.CrossTargetStep> = Arr.makeBy(
              stepCount,
              (i) => ({
                tick: i,
                state: { x: i },
                events: [{ e: i }],
              })
            );
            const targets = [...C.STANDARD_SEAM_TARGETS];

            if (fault === 0) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/one-target",
                declaredTargets: ["native-rust"],
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "insufficient-targets");
              return;
            }
            if (fault === 1) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/dup-declared",
                declaredTargets: ["native-rust", "native-rust", "wasm"],
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                  { target: "wasm", status: "ok", steps: baseSteps },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "duplicate-target");
              return;
            }
            if (fault === 2) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/missing-wgsl",
                declaredTargets: targets,
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                  { target: "wasm", status: "ok", steps: baseSteps },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "missing-target");
              return;
            }
            if (fault === 3) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/skipped-wgsl",
                declaredTargets: targets,
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                  { target: "wasm", status: "ok", steps: baseSteps },
                  {
                    target: "wgsl",
                    status: "skipped",
                    steps: [],
                    errorMessage: "no GPU",
                  },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "target-incomplete");
              return;
            }
            if (fault === 4) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/empty-trace",
                declaredTargets: targets,
                traces: [
                  { target: "native-rust", status: "ok", steps: [] },
                  { target: "wasm", status: "ok", steps: [] },
                  { target: "wgsl", status: "ok", steps: [] },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "empty-trace");
              return;
            }
            if (fault === 5) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/undeclared",
                declaredTargets: ["native-rust", "wasm"],
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                  { target: "wasm", status: "ok", steps: baseSteps },
                  { target: "wgsl", status: "ok", steps: baseSteps },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "undeclared-target");
              return;
            }
            if (fault === 6) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/step-len",
                declaredTargets: targets,
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                  {
                    target: "wasm",
                    status: "ok",
                    steps: baseSteps.slice(0, stepCount - 1),
                  },
                  { target: "wgsl", status: "ok", steps: baseSteps },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "step-count-mismatch");
              assert.strictEqual(v.firstMismatch?.phase, "length");
              return;
            }
            if (fault === 7) {
              const badEvents = Arr.map(baseSteps, (s, idx) =>
                idx === stepCount - 1 ? { ...s, events: [] } : s
              );
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/event-len",
                declaredTargets: targets,
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                  { target: "wasm", status: "ok", steps: baseSteps },
                  { target: "wgsl", status: "ok", steps: badEvents },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "event-count-mismatch");
              assert.strictEqual(v.firstMismatch?.fieldPath, "events.length");
              return;
            }
            if (fault === 8) {
              const regressed = Arr.map(baseSteps, (s, idx) =>
                idx === stepCount - 1 ? { ...s, tick: 0 } : s
              );
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/non-mono",
                declaredTargets: ["native-rust", "wasm"],
                traces: [
                  { target: "native-rust", status: "ok", steps: regressed },
                  { target: "wasm", status: "ok", steps: regressed },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "non-monotonic-tick");
              return;
            }
            if (fault === 9) {
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "fail/min-steps",
                declaredTargets: ["native-rust", "wasm"],
                minSteps: stepCount + 2,
                traces: [
                  { target: "native-rust", status: "ok", steps: baseSteps },
                  { target: "wasm", status: "ok", steps: baseSteps },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "insufficient-steps");
              return;
            }
            const v = C.runCrossTargetOracle({
              seamId: "fail/runner-panic",
              declaredTargets: targets,
              runners: [
                { target: "native-rust", run: () => baseSteps },
                { target: "wasm", run: () => baseSteps },
                {
                  target: "wgsl",
                  run: () => {
                    throw new Error("shader compile error");
                  },
                },
              ],
            });
            assertValidVerdict(v);
            assert.isFalse(v.accepted);
            assert.include(codesOf(v), "target-incomplete");
          }),
      })
  );
};
