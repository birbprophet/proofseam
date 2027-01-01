import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import { checkIeee754ZeroNanInfEdge } from "./ieee754-edges.fake.ts";
import { assertValidVerdict, codesOf, oracleTestOps } from "./shared.fake.ts";

const { pair } = oracleTestOps;

export const registerIeee754EdgeTests = () => {
  it.effect(
    "enforces IEEE-754 edge semantics (NaN, ±Infinity, -0 vs +0, f32 overflow, all-pairs anti-widening) and prototype safety",
    () =>
      checkTapeRuns({
        seed: 0x2842_0003,
        runs: 60,
        concurrency: 4,
        gen: (t) => ({
          edge: t.int(0, 9),
          epsPow: t.int(2, 6),
        }),
        prop: ({ edge, epsPow }) =>
          Effect.sync(() => {
            if (checkIeee754ZeroNanInfEdge(edge)) return;
            if (edge === 4) {
              const eps = 10 ** -epsPow;
              const triad = (topology: C.CrossTargetComparisonTopology) =>
                C.evaluateCrossTargetOracle({
                  schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                  seamId: "ieee754/anti-widening",
                  seed: 42,
                  caseId: "case/anti-widening",
                  declaredTargets: [...C.STANDARD_SEAM_TARGETS],
                  referenceTarget: "native-rust",
                  topology,
                  tolerance: {
                    mode: "exact",
                    fieldPolicies: {
                      v: {
                        mode: "abs",
                        epsilon: eps,
                        reason: "wgsl fma difference",
                      },
                    },
                  },
                  traces: [
                    {
                      target: "native-rust",
                      status: "ok",
                      steps: [{ tick: 0, state: { v: 1 }, events: [] }],
                    },
                    {
                      target: "wasm",
                      status: "ok",
                      steps: [
                        { tick: 0, state: { v: 1 + eps * 0.8 }, events: [] },
                      ],
                    },
                    {
                      target: "wgsl",
                      status: "ok",
                      steps: [
                        { tick: 0, state: { v: 1 - eps * 0.8 }, events: [] },
                      ],
                    },
                  ],
                });
              const allPairsV = triad("all-pairs");
              assertValidVerdict(allPairsV);
              assert.isFalse(allPairsV.accepted);
              assert.strictEqual(allPairsV.firstMismatch?.leftTarget, "wasm");
              assert.strictEqual(allPairsV.firstMismatch?.rightTarget, "wgsl");
              assert.strictEqual(allPairsV.firstMismatch?.target, "wgsl");
              assert.strictEqual(allPairsV.firstMismatch?.seed, 42);
              assert.strictEqual(
                allPairsV.firstMismatch?.caseId,
                "case/anti-widening"
              );
              assert.strictEqual(allPairsV.firstMismatch?.field, "v");
              const refOnlyV = triad("reference");
              assertValidVerdict(refOnlyV);
              assert.isTrue(refOnlyV.accepted);
              return;
            }
            if (edge === 5) {
              const badTols: ReadonlyArray<unknown> = [
                { mode: "abs", epsilon: 0.01, reason: "global forbidden" },
                { mode: "ulp", maxUlps: 1, reason: "global forbidden" },
                {
                  mode: "exact",
                  fieldPolicies: {
                    "*": { mode: "ulp", maxUlps: 1, reason: "wildcard" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    "pos.*": { mode: "abs", epsilon: 0.1, reason: "glob" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    "v?": { mode: "ulp", maxUlps: 1, reason: "wildcard q" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    " v ": { mode: "ulp", maxUlps: 1, reason: "padded" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "ulp", maxUlps: 1 },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "ulp", maxUlps: 1, reason: "   " },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "abs", epsilon: 0.01 },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "abs", epsilon: 0.01, reason: "" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "abs", epsilon: Number.NaN, reason: "bad" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "abs", epsilon: -0.01, reason: "bad" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: {
                      mode: "abs",
                      epsilon: Number.POSITIVE_INFINITY,
                      reason: "bad",
                    },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "ulp", maxUlps: -1, reason: "bad" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "ulp", maxUlps: 1.5, reason: "bad" },
                  },
                },
                {
                  mode: "exact",
                  fieldPolicies: {
                    v: { mode: "ulp", maxUlps: Number.NaN, reason: "bad" },
                  },
                },
              ];
              for (const tol of badTols) {
                const v = C.evaluateCrossTargetOracle({
                  schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                  seamId: "ieee754/bad-tol",
                  declaredTargets: ["native-rust", "wasm"],
                  tolerance: tol,
                  traces: [
                    {
                      target: "native-rust",
                      status: "ok",
                      steps: [{ tick: 0, state: { v: 1 }, events: [] }],
                    },
                    {
                      target: "wasm",
                      status: "ok",
                      steps: [{ tick: 0, state: { v: 1 }, events: [] }],
                    },
                  ],
                });
                assertValidVerdict(v);
                assert.isFalse(v.accepted);
                assert.include(codesOf(v), "invalid-input");
              }
              return;
            }
            if (edge === 6) {
              const leftState = { toString: 1 };
              const rightState = { toString: 2 };
              const v = C.evaluateCrossTargetOracle({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "ieee754/proto-key",
                declaredTargets: ["native-rust", "wasm"],
                tolerance: { mode: "exact", fieldPolicies: {} },
                traces: [
                  {
                    target: "native-rust",
                    status: "ok",
                    steps: [{ tick: 0, state: leftState, events: [] }],
                  },
                  {
                    target: "wasm",
                    status: "ok",
                    steps: [{ tick: 0, state: rightState, events: [] }],
                  },
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "trace-divergence");
              return;
            }
            if (edge === 7) {
              const v = pair(new Date(1000), new Date(2000));
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              return;
            }
            if (edge === 8) {
              interface CyclicObj {
                self?: unknown;
              }
              const cycA: CyclicObj = {};
              cycA.self = cycA;
              const cycB: CyclicObj = {};
              cycB.self = cycB;
              const v = pair(cycA, cycB);
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              return;
            }
            const jsonNegZero = C.encodeTraceJson({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "ieee754/json-neg-zero",
              declaredTargets: ["native-rust", "wasm"],
              traces: [
                {
                  target: "native-rust",
                  status: "ok",
                  steps: [{ tick: 0, state: { v: -0 }, events: [] }],
                },
                {
                  target: "wasm",
                  status: "ok",
                  steps: [{ tick: 0, state: { v: 0 }, events: [] }],
                },
              ],
            });
            const vJson = C.evaluateCrossTargetOracleJson(jsonNegZero);
            assertValidVerdict(vJson);
            assert.isFalse(vJson.accepted);
          }),
      })
  );
};
