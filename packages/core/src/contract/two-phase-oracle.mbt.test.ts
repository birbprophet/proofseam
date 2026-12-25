import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkTapeRuns } from "../tape-replay.fake.ts";

const phase1Codes = (v: C.CrossTargetDigestScanVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (w) => w.code));

const phase2Codes = (v: C.CrossTargetTickDrilldownVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (w) => w.code));

const twoPhaseCodes = (v: C.CrossTargetTwoPhaseVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (w) => w.code));

const assertValidPhase1 = (v: C.CrossTargetDigestScanVerdict) => {
  assert.isTrue(
    Result.isSuccess(S.decodeResult(C.CrossTargetDigestScanVerdict)(v))
  );
  assert.strictEqual(
    v.accepted,
    v.violations.length === 0 && v.firstDivergingTick === null
  );
  assert.match(v.verdictDigest, /^sha256:[0-9a-f]{64}$/u);
};

const assertValidPhase2 = (v: C.CrossTargetTickDrilldownVerdict) => {
  assert.isTrue(
    Result.isSuccess(S.decodeResult(C.CrossTargetTickDrilldownVerdict)(v))
  );
  assert.strictEqual(v.accepted, v.violations.length === 0);
  assert.match(v.verdictDigest, /^sha256:[0-9a-f]{64}$/u);
};

const assertValidTwoPhase = (v: C.CrossTargetTwoPhaseVerdict) => {
  assert.isTrue(
    Result.isSuccess(S.decodeResult(C.CrossTargetTwoPhaseVerdict)(v))
  );
  assert.strictEqual(v.accepted, v.violations.length === 0);
  assert.match(v.verdictDigest, /^sha256:[0-9a-f]{64}$/u);
};

const syntheticDigest = (tag: number, seed: number, tick: number): string => {
  const hi = Str.padStart(
    16,
    "0"
  )(((BigInt(tag) << 32n) ^ BigInt(seed)).toString(16));
  const lo = Str.padStart(
    16,
    "0"
  )(((BigInt(tick) * 2654435761n) & 0xffffffffffffffffn).toString(16));
  return `sha256:${hi}${lo}${hi}${lo}`;
};

const makeDigestTrace = (
  tickCount: number,
  seed: number,
  divergeTick?: number,
  saltTag = 1
): ReadonlyArray<C.TickDigestEntry> =>
  Arr.makeBy(tickCount, (tick) => ({
    tick,
    digest: syntheticDigest(
      divergeTick !== undefined && tick >= divergeTick ? saltTag + 10 : 1,
      seed,
      tick
    ),
  }));

describe("two-phase digests-first differential oracle MBT", () => {
  it.effect(
    "scans multi-thousand-tick traces in phase 1 and pinpoints exact first diverging tick deterministically",
    () =>
      checkTapeRuns({
        seed: 0x2844_0001,
        runs: 12,
        concurrency: 4,
        gen: (t) => {
          const tickCount = t.int(2200, 3500);
          const divergeTick = t.int(0, tickCount - 1);
          const seedVal = t.int(1, 1_000_000);
          const alsoWasmDiverges = t.int(0, 1) === 1;
          return { tickCount, divergeTick, seedVal, alsoWasmDiverges };
        },
        prop: ({ tickCount, divergeTick, seedVal, alsoWasmDiverges }, run) =>
          Effect.sync(() => {
            const clean = makeDigestTrace(tickCount, seedVal);
            const caseId = `case/long/${String(seedVal)}`;

            const passInput: C.CrossTargetDigestScanInput = {
              schemaVersion: C.CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION,
              seamId: "sim/long-horizon",
              seed: seedVal,
              caseId,
              declaredTargets: ["native-rust", "wasm", "wgsl"],
              referenceTarget: "native-rust",
              expectedTicks: tickCount,
              traces: [
                { target: "native-rust", status: "ok", digests: clean },
                { target: "wasm", status: "ok", digests: clean },
                { target: "wgsl", status: "ok", digests: clean },
              ],
            };
            const passReordered: C.CrossTargetDigestScanInput = {
              ...passInput,
              declaredTargets: ["wgsl", "wasm", "native-rust"],
              traces: [
                { target: "wgsl", status: "ok", digests: clean },
                { target: "native-rust", status: "ok", digests: clean },
                { target: "wasm", status: "ok", digests: clean },
              ],
            };
            const vPass = C.evaluateCrossTargetDigestScan(passInput);
            const vPassReordered =
              C.evaluateCrossTargetDigestScan(passReordered);
            assertValidPhase1(vPass);
            assert.isTrue(vPass.accepted);
            assert.strictEqual(vPass.ticksScanned, tickCount);
            assert.isNull(vPass.firstDivergingTick);
            assert.deepStrictEqual(vPassReordered, vPass);
            if (run < 2) {
              const vPassJson = C.evaluateCrossTargetDigestScanJson(
                JSON.stringify(passInput)
              );
              assert.deepStrictEqual(vPassJson, vPass);
            }

            const wgslDrifted = makeDigestTrace(
              tickCount,
              seedVal,
              divergeTick,
              2
            );
            const wasmTrace = alsoWasmDiverges
              ? makeDigestTrace(tickCount, seedVal, divergeTick, 3)
              : clean;

            const failInput: C.CrossTargetDigestScanInput = {
              ...passInput,
              traces: [
                { target: "native-rust", status: "ok", digests: clean },
                { target: "wasm", status: "ok", digests: wasmTrace },
                { target: "wgsl", status: "ok", digests: wgslDrifted },
              ],
            };
            const vFail = C.evaluateCrossTargetDigestScan(failInput);
            assertValidPhase1(vFail);
            assert.isFalse(vFail.accepted);
            assert.strictEqual(vFail.firstDivergingTick, divergeTick);
            assert.strictEqual(vFail.ticksScanned, divergeTick + 1);
            assert.include(vFail.divergingTargets, "wgsl");
            if (alsoWasmDiverges)
              assert.include(vFail.divergingTargets, "wasm");
            assert.include(phase1Codes(vFail), "digest-divergence");

            for (const w of vFail.violations) {
              assert.strictEqual(w.tick, divergeTick);
              assert.strictEqual(w.seed, seedVal);
              assert.strictEqual(w.caseId, caseId);
              assert.strictEqual(w.field, "digest");
              assert.isNotEmpty(w.expected);
              assert.isNotEmpty(w.actual);
            }
          }),
      })
  );

  it.effect(
    "fails closed in phase 1 on missing/undeclared/duplicate/incomplete targets, empty traces, unequal lengths, tick misalignment, and invalid digests",
    () =>
      checkTapeRuns({
        seed: 0x2844_0002,
        runs: 60,
        concurrency: 4,
        gen: (t, run) => ({
          fault: run % 12,
          tickCount: t.int(3, 8),
          seedVal: t.int(1, 50_000),
        }),
        prop: ({ fault, tickCount, seedVal }) =>
          Effect.sync(() => {
            const clean = makeDigestTrace(tickCount, seedVal);
            const base: C.CrossTargetDigestScanInput = {
              schemaVersion: C.CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION,
              seamId: "sim/phase1-fail-closed",
              seed: seedVal,
              caseId: `case/p1/${String(seedVal)}`,
              declaredTargets: ["native-rust", "wasm", "wgsl"],
              referenceTarget: "native-rust",
              traces: [
                { target: "native-rust", status: "ok", digests: clean },
                { target: "wasm", status: "ok", digests: clean },
                { target: "wgsl", status: "ok", digests: clean },
              ],
            };

            if (fault === 0) {
              const v = C.evaluateCrossTargetDigestScan({
                ...base,
                declaredTargets: ["native-rust"],
                traces: [
                  { target: "native-rust", status: "ok", digests: clean },
                ],
              });
              assertValidPhase1(v);
              assert.isFalse(v.accepted);
              assert.include(phase1Codes(v), "insufficient-targets");
              return;
            }
            if (fault === 1) {
              const v = C.evaluateCrossTargetDigestScan({
                ...base,
                declaredTargets: ["native-rust", "native-rust", "wasm"],
              });
              assertValidPhase1(v);
              assert.isFalse(v.accepted);
              assert.include(phase1Codes(v), "duplicate-target");
              return;
            }
            if (fault === 2) {
              const v = C.evaluateCrossTargetDigestScan({
                ...base,
                referenceTarget: "unknown-target",
              });
              assertValidPhase1(v);
              assert.isFalse(v.accepted);
              assert.include(phase1Codes(v), "unknown-reference-target");
              return;
            }
            if (fault === 3) {
              const v = C.evaluateCrossTargetDigestScan({
                ...base,
                traces: [
                  { target: "native-rust", status: "ok", digests: clean },
                  { target: "wasm", status: "ok", digests: clean },
                ],
              });
              assertValidPhase1(v);
              assert.isFalse(v.accepted);
              assert.include(phase1Codes(v), "missing-target");
              return;
            }
            if (fault === 4) {
              const v = C.evaluateCrossTargetDigestScan({
                ...base,
                declaredTargets: ["native-rust", "wasm"],
                traces: [
                  { target: "native-rust", status: "ok", digests: clean },
                  { target: "wasm", status: "ok", digests: clean },
                  { target: "wgsl", status: "ok", digests: clean },
                ],
              });
              assertValidPhase1(v);
              assert.isFalse(v.accepted);
              assert.include(phase1Codes(v), "undeclared-target");
              return;
            }
            if (fault === 5) {
              const v = C.evaluateCrossTargetDigestScan({
                ...base,
                traces: [
                  { target: "native-rust", status: "ok", digests: clean },
                  { target: "wasm", status: "ok", digests: clean },
                  { target: "wgsl", status: "timeout", digests: [] },
                ],
              });
              assertValidPhase1(v);
              assert.isFalse(v.accepted);
              assert.include(phase1Codes(v), "target-incomplete");
              return;
            }
            if (fault === 6) {
              const v = C.evaluateCrossTargetDigestScan({
                ...base,
                traces: [
                  { target: "native-rust", status: "ok", digests: [] },
                  { target: "wasm", status: "ok", digests: [] },
                  { target: "wgsl", status: "ok", digests: [] },
                ],
              });
              assertValidPhase1(v);
              assert.isFalse(v.accepted);
              assert.include(phase1Codes(v), "empty-trace");
              return;
            }
            if (fault === 7) {
              const v = C.evaluateCrossTargetDigestScan({
                ...base,
                expectedTicks: tickCount + 5,
              });
              assertValidPhase1(v);
              assert.isFalse(v.accepted);
              assert.include(phase1Codes(v), "insufficient-ticks");
              return;
            }
            if (fault === 8) {
              const v = C.evaluateCrossTargetDigestScan({
                ...base,
                traces: [
                  { target: "native-rust", status: "ok", digests: clean },
                  {
                    target: "wasm",
                    status: "ok",
                    digests: clean.slice(0, tickCount - 1),
                  },
                  { target: "wgsl", status: "ok", digests: clean },
                ],
              });
              assertValidPhase1(v);
              assert.isFalse(v.accepted);
              assert.include(phase1Codes(v), "length-mismatch");
              return;
            }
            if (fault === 9) {
              const regressed = Arr.map(clean, (e, idx) =>
                idx === tickCount - 1 ? { ...e, tick: 0 } : e
              );
              const v = C.evaluateCrossTargetDigestScan({
                ...base,
                traces: [
                  { target: "native-rust", status: "ok", digests: regressed },
                  { target: "wasm", status: "ok", digests: regressed },
                  { target: "wgsl", status: "ok", digests: regressed },
                ],
              });
              assertValidPhase1(v);
              assert.isFalse(v.accepted);
              assert.include(phase1Codes(v), "tick-misalignment");
              return;
            }
            if (fault === 10) {
              const badDigest = Arr.map(clean, (e, idx) =>
                idx === 1 ? { tick: e.tick, digest: "not-a-sha256" } : e
              );
              const v = C.evaluateCrossTargetDigestScan({
                ...base,
                traces: [
                  { target: "native-rust", status: "ok", digests: clean },
                  { target: "wasm", status: "ok", digests: badDigest },
                  { target: "wgsl", status: "ok", digests: clean },
                ],
              });
              assertValidPhase1(v);
              assert.isFalse(v.accepted);
              assert.include(phase1Codes(v), "invalid-input");
              return;
            }
            const dupJson =
              '{"schemaVersion":"cross-target-digest-scan/1","seamId":"dup","seamId":"dup","seed":1,"caseId":"c","declaredTargets":["a","b"],"referenceTarget":"a","traces":[]}';
            const vDup = C.evaluateCrossTargetDigestScanJson(dupJson);
            assertValidPhase1(vDup);
            assert.isFalse(vDup.accepted);
            assert.include(phase1Codes(vDup), "invalid-input");
          }),
      })
  );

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

            if (scenario === 0) {
              const v = C.evaluateCrossTargetTickDrilldownJson(
                JSON.stringify({
                  schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                  seamId: "physics/drill",
                  seed: seedVal,
                  caseId,
                  tick: divergingTick,
                  declaredTargets: ["native-rust", "wasm", "wgsl"],
                  referenceTarget: "native-rust",
                  snapshots: [
                    {
                      target: "native-rust",
                      tick: divergingTick,
                      entities: refEntities,
                    },
                    {
                      target: "wasm",
                      tick: divergingTick,
                      entities: refEntities,
                    },
                    {
                      target: "wgsl",
                      tick: divergingTick,
                      entities: wgslEntities,
                    },
                  ],
                })
              );
              assertValidPhase2(v);
              assert.isFalse(v.accepted);
              assert.strictEqual(v.divergences.length, 3);
              const keys = Arr.map(
                v.divergences,
                (d) => `${d.target}:${d.entity}.${d.field}`
              );
              assert.include(keys, "wgsl:player-0.x");
              assert.include(keys, "wgsl:player-0.y");
              assert.include(keys, "wgsl:ball-1.vy");
              for (const d of v.divergences) {
                assert.strictEqual(d.tick, divergingTick);
                assert.strictEqual(d.seed, seedVal);
                assert.strictEqual(d.caseId, caseId);
                assert.isDefined(d.distance);
              }
              return;
            }

            if (scenario === 1) {
              const entitiesTol: ReadonlyArray<C.TickEntitySnapshot> = [
                { entity: "player-0", fields: { x: oneF32 } },
              ];
              const entitiesWgslTol: ReadonlyArray<C.TickEntitySnapshot> = [
                { entity: "player-0", fields: { x: onePlus1UlpF32 } },
              ];
              const entitiesWgslOver: ReadonlyArray<C.TickEntitySnapshot> = [
                { entity: "player-0", fields: { x: onePlus5UlpF32 } },
              ];
              const policy: C.SeamFloatPolicy = {
                mode: "exact",
                fieldPolicies: {
                  x: {
                    mode: "ulp",
                    maxUlps: 2,
                    precision: "f32",
                    reason: "wgsl f32 fma rounding",
                  },
                },
              };
              const vPass = C.evaluateCrossTargetTickDrilldown({
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/drill-tol",
                seed: seedVal,
                caseId,
                tick: divergingTick,
                declaredTargets: ["native-rust", "wgsl"],
                referenceTarget: "native-rust",
                tolerance: policy,
                snapshots: [
                  {
                    target: "native-rust",
                    tick: divergingTick,
                    entities: entitiesTol,
                  },
                  {
                    target: "wgsl",
                    tick: divergingTick,
                    entities: entitiesWgslTol,
                  },
                ],
              });
              assertValidPhase2(vPass);
              assert.isTrue(vPass.accepted);
              assert.strictEqual(vPass.toleratedDeviations.length, 1);
              assert.strictEqual(
                vPass.toleratedDeviations[0]?.reason,
                "wgsl f32 fma rounding"
              );

              const vOver = C.evaluateCrossTargetTickDrilldown({
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/drill-tol",
                seed: seedVal,
                caseId,
                tick: divergingTick,
                declaredTargets: ["native-rust", "wgsl"],
                referenceTarget: "native-rust",
                tolerance: policy,
                snapshots: [
                  {
                    target: "native-rust",
                    tick: divergingTick,
                    entities: entitiesTol,
                  },
                  {
                    target: "wgsl",
                    tick: divergingTick,
                    entities: entitiesWgslOver,
                  },
                ],
              });
              assertValidPhase2(vOver);
              assert.isFalse(vOver.accepted);
              assert.strictEqual(vOver.divergences[0]?.distance?.ulpDelta, "5");
              return;
            }

            if (scenario === 2) {
              const qNan: C.Ieee754BitsF64 = {
                kind: "f64",
                bits: "7ff8000000000000",
                display: "NaN",
              };
              const qNanAlt: C.Ieee754BitsF64 = {
                kind: "f64",
                bits: "7ff8000000000002",
                display: "NaN",
              };
              const vDefault = C.evaluateCrossTargetTickDrilldown({
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/nan-default",
                seed: seedVal,
                caseId,
                tick: divergingTick,
                declaredTargets: ["native-rust", "wasm"],
                referenceTarget: "native-rust",
                snapshots: [
                  {
                    target: "native-rust",
                    tick: divergingTick,
                    entities: [{ entity: "e0", fields: { energy: qNan } }],
                  },
                  {
                    target: "wasm",
                    tick: divergingTick,
                    entities: [{ entity: "e0", fields: { energy: qNan } }],
                  },
                ],
              });
              assertValidPhase2(vDefault);
              assert.isFalse(vDefault.accepted);
              assert.strictEqual(
                vDefault.divergences[0]?.distance?.nanInvolved,
                true
              );

              const vGlobalNanForbidden = C.evaluateCrossTargetTickDrilldown({
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/nan-global-forbidden",
                seed: seedVal,
                caseId,
                tick: divergingTick,
                declaredTargets: ["native-rust", "wasm"],
                referenceTarget: "native-rust",
                tolerance: {
                  mode: "exact",
                  nanPolicy: "bit-identical",
                },
                snapshots: [
                  {
                    target: "native-rust",
                    tick: divergingTick,
                    entities: [{ entity: "e0", fields: { energy: qNan } }],
                  },
                  {
                    target: "wasm",
                    tick: divergingTick,
                    entities: [{ entity: "e0", fields: { energy: qNan } }],
                  },
                ],
              });
              assertValidPhase2(vGlobalNanForbidden);
              assert.isFalse(vGlobalNanForbidden.accepted);
              assert.include(phase2Codes(vGlobalNanForbidden), "invalid-input");

              const vBitIdentical = C.evaluateCrossTargetTickDrilldown({
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/nan-bit-identical",
                seed: seedVal,
                caseId,
                tick: divergingTick,
                declaredTargets: ["native-rust", "wasm"],
                referenceTarget: "native-rust",
                tolerance: {
                  mode: "exact",
                  fieldPolicies: {
                    energy: {
                      mode: "exact",
                      nanPolicy: "bit-identical",
                      reason: "documented NaN payload parity on energy",
                    },
                  },
                },
                snapshots: [
                  {
                    target: "native-rust",
                    tick: divergingTick,
                    entities: [{ entity: "e0", fields: { energy: qNan } }],
                  },
                  {
                    target: "wasm",
                    tick: divergingTick,
                    entities: [{ entity: "e0", fields: { energy: qNan } }],
                  },
                ],
              });
              assertValidPhase2(vBitIdentical);
              assert.isTrue(vBitIdentical.accepted);

              const vNanPayloadDiff = C.evaluateCrossTargetTickDrilldown({
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/nan-bit-identical",
                seed: seedVal,
                caseId,
                tick: divergingTick,
                declaredTargets: ["native-rust", "wasm"],
                referenceTarget: "native-rust",
                tolerance: {
                  mode: "exact",
                  fieldPolicies: {
                    energy: {
                      mode: "exact",
                      nanPolicy: "bit-identical",
                      reason: "documented NaN payload parity on energy",
                    },
                  },
                },
                snapshots: [
                  {
                    target: "native-rust",
                    tick: divergingTick,
                    entities: [{ entity: "e0", fields: { energy: qNan } }],
                  },
                  {
                    target: "wasm",
                    tick: divergingTick,
                    entities: [{ entity: "e0", fields: { energy: qNanAlt } }],
                  },
                ],
              });
              assertValidPhase2(vNanPayloadDiff);
              assert.isFalse(vNanPayloadDiff.accepted);

              const vNativeNanBitIdentical = C.evaluateCrossTargetTickDrilldown(
                {
                  schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                  seamId: "physics/native-nan-bit-identical",
                  seed: seedVal,
                  caseId,
                  tick: divergingTick,
                  declaredTargets: ["native-rust", "wasm"],
                  referenceTarget: "native-rust",
                  tolerance: {
                    mode: "exact",
                    fieldPolicies: {
                      energy: {
                        mode: "exact",
                        nanPolicy: "bit-identical",
                        reason: "documented NaN payload parity on energy",
                      },
                    },
                  },
                  snapshots: [
                    {
                      target: "native-rust",
                      tick: divergingTick,
                      entities: [
                        { entity: "e0", fields: { energy: Number.NaN } },
                      ],
                    },
                    {
                      target: "wasm",
                      tick: divergingTick,
                      entities: [
                        { entity: "e0", fields: { energy: Number.NaN } },
                      ],
                    },
                  ],
                }
              );
              assertValidPhase2(vNativeNanBitIdentical);
              assert.isFalse(vNativeNanBitIdentical.accepted);
              assert.include(
                phase2Codes(vNativeNanBitIdentical),
                "field-divergence"
              );

              const vExemptPolicy: C.SeamFloatPolicy = {
                mode: "exact",
                fieldPolicies: {
                  v: {
                    mode: "exact",
                    signedZeroPolicy: "equivalent",
                    reason: "wgsl zero sign normalization on v only",
                  },
                },
              };
              const vAuthorized = C.evaluateCrossTargetTickDrilldown({
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/signed-zero-v-only",
                seed: seedVal,
                caseId,
                tick: divergingTick,
                declaredTargets: ["native-rust", "wasm"],
                referenceTarget: "native-rust",
                tolerance: vExemptPolicy,
                snapshots: [
                  {
                    target: "native-rust",
                    tick: divergingTick,
                    entities: [{ entity: "e0", fields: { v: -0 } }],
                  },
                  {
                    target: "wasm",
                    tick: divergingTick,
                    entities: [{ entity: "e0", fields: { v: 0 } }],
                  },
                ],
              });
              assertValidPhase2(vAuthorized);
              assert.isTrue(vAuthorized.accepted);
              assert.strictEqual(vAuthorized.toleratedDeviations.length, 1);
              assert.strictEqual(
                vAuthorized.toleratedDeviations[0]?.field,
                "v"
              );

              const vStatevLeak = C.evaluateCrossTargetTickDrilldown({
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/signed-zero-statev-no-leak",
                seed: seedVal,
                caseId,
                tick: divergingTick,
                declaredTargets: ["native-rust", "wasm"],
                referenceTarget: "native-rust",
                tolerance: vExemptPolicy,
                snapshots: [
                  {
                    target: "native-rust",
                    tick: divergingTick,
                    entities: [{ entity: "e0", fields: { statev: -0 } }],
                  },
                  {
                    target: "wasm",
                    tick: divergingTick,
                    entities: [{ entity: "e0", fields: { statev: 0 } }],
                  },
                ],
              });
              assertValidPhase2(vStatevLeak);
              assert.isFalse(vStatevLeak.accepted);
              assert.include(phase2Codes(vStatevLeak), "field-divergence");
              assert.strictEqual(vStatevLeak.divergences[0]?.field, "statev");
              assert.strictEqual(
                vStatevLeak.divergences[0]?.distance?.signedZeroDiff,
                true
              );
              return;
            }

            if (scenario === 3) {
              const vMismatchTick = C.evaluateCrossTargetTickDrilldown({
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/wrong-tick",
                seed: seedVal,
                caseId,
                tick: divergingTick + 1,
                phase1FirstDivergingTick: divergingTick,
                declaredTargets: ["native-rust", "wasm"],
                referenceTarget: "native-rust",
                snapshots: [
                  {
                    target: "native-rust",
                    tick: divergingTick + 1,
                    entities: refEntities,
                  },
                  {
                    target: "wasm",
                    tick: divergingTick + 1,
                    entities: wgslEntities,
                  },
                ],
              });
              assertValidPhase2(vMismatchTick);
              assert.isFalse(vMismatchTick.accepted);
              assert.include(
                phase2Codes(vMismatchTick),
                "phase1-tick-mismatch"
              );
              return;
            }

            if (scenario === 4) {
              const vUnexplained = C.evaluateCrossTargetTickDrilldown({
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/unexplained",
                seed: seedVal,
                caseId,
                tick: divergingTick,
                phase1FirstDivergingTick: divergingTick,
                declaredTargets: ["native-rust", "wasm"],
                referenceTarget: "native-rust",
                snapshots: [
                  {
                    target: "native-rust",
                    tick: divergingTick,
                    entities: refEntities,
                  },
                  {
                    target: "wasm",
                    tick: divergingTick,
                    entities: refEntities,
                  },
                ],
              });
              assertValidPhase2(vUnexplained);
              assert.isFalse(vUnexplained.accepted);
              assert.include(
                phase2Codes(vUnexplained),
                "unexplained-digest-divergence"
              );
              return;
            }

            if (scenario === 5) {
              const vEmpty = C.evaluateCrossTargetTickDrilldown({
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/empty-snap",
                seed: seedVal,
                caseId,
                tick: divergingTick,
                declaredTargets: ["native-rust", "wasm"],
                referenceTarget: "native-rust",
                snapshots: [
                  { target: "native-rust", tick: divergingTick, entities: [] },
                  { target: "wasm", tick: divergingTick, entities: [] },
                ],
              });
              assertValidPhase2(vEmpty);
              assert.isFalse(vEmpty.accepted);
              assert.include(phase2Codes(vEmpty), "empty-snapshot");

              const vDupEntity = C.evaluateCrossTargetTickDrilldown({
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/dup-entity",
                seed: seedVal,
                caseId,
                tick: divergingTick,
                declaredTargets: ["native-rust", "wasm"],
                referenceTarget: "native-rust",
                snapshots: [
                  {
                    target: "native-rust",
                    tick: divergingTick,
                    entities: [
                      { entity: "e0", fields: { x: oneF32 } },
                      { entity: "e0", fields: { x: oneF32 } },
                    ],
                  },
                  {
                    target: "wasm",
                    tick: divergingTick,
                    entities: [{ entity: "e0", fields: { x: oneF32 } }],
                  },
                ],
              });
              assertValidPhase2(vDupEntity);
              assert.isFalse(vDupEntity.accepted);
              assert.include(phase2Codes(vDupEntity), "duplicate-entity");
              return;
            }

            if (scenario === 6) {
              const vMissingEntity = C.evaluateCrossTargetTickDrilldown({
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/missing-entity",
                seed: seedVal,
                caseId,
                tick: divergingTick,
                declaredTargets: ["native-rust", "wasm"],
                referenceTarget: "native-rust",
                snapshots: [
                  {
                    target: "native-rust",
                    tick: divergingTick,
                    entities: refEntities,
                  },
                  {
                    target: "wasm",
                    tick: divergingTick,
                    entities: [
                      { entity: "player-0", fields: { x: oneF32 } },
                      { entity: "ghost-9", fields: { z: oneF32 } },
                    ],
                  },
                ],
              });
              assertValidPhase2(vMissingEntity);
              assert.isFalse(vMissingEntity.accepted);
              const codes = phase2Codes(vMissingEntity);
              assert.include(codes, "missing-entity");
              assert.include(codes, "unexpected-entity");
              assert.include(codes, "missing-field");
              return;
            }

            if (scenario === 7) {
              const d0 = C.computeTickSnapshotDigest(0, [
                { entity: "e0", fields: { x: oneF32 } },
              ]);
              const d1Ref = C.computeTickSnapshotDigest(1, [
                { entity: "e0", fields: { x: oneF32 } },
              ]);
              const d1Wgsl = C.computeTickSnapshotDigest(1, [
                { entity: "e0", fields: { x: onePlus1UlpF32 } },
              ]);
              const d2 = C.computeTickSnapshotDigest(2, [
                { entity: "e0", fields: { x: oneF32 } },
              ]);
              const twoPhaseSuffix = C.evaluateCrossTargetTwoPhase({
                phase1: {
                  schemaVersion: C.CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION,
                  seamId: "physics/two-phase-suffix",
                  seed: seedVal,
                  caseId,
                  declaredTargets: ["native-rust", "wgsl"],
                  referenceTarget: "native-rust",
                  traces: [
                    {
                      target: "native-rust",
                      status: "ok",
                      digests: [
                        { tick: 0, digest: d0 },
                        { tick: 1, digest: d1Ref },
                        { tick: 2, digest: d2 },
                      ],
                    },
                    {
                      target: "wgsl",
                      status: "ok",
                      digests: [
                        { tick: 0, digest: d0 },
                        { tick: 1, digest: d1Wgsl },
                        { tick: 2, digest: d2 },
                      ],
                    },
                  ],
                },
                phase2: {
                  schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                  seamId: "physics/two-phase-suffix",
                  seed: seedVal,
                  caseId,
                  tick: 1,
                  declaredTargets: ["native-rust", "wgsl"],
                  referenceTarget: "native-rust",
                  tolerance: {
                    mode: "exact",
                    fieldPolicies: {
                      x: {
                        mode: "ulp",
                        maxUlps: 1,
                        precision: "f32",
                        reason: "wgsl 1-ulp rounding",
                      },
                    },
                  },
                  snapshots: [
                    {
                      target: "native-rust",
                      tick: 1,
                      entities: [{ entity: "e0", fields: { x: oneF32 } }],
                    },
                    {
                      target: "wgsl",
                      tick: 1,
                      entities: [
                        { entity: "e0", fields: { x: onePlus1UlpF32 } },
                      ],
                    },
                  ],
                },
              });
              assertValidTwoPhase(twoPhaseSuffix);
              assert.isFalse(twoPhaseSuffix.accepted);
              assert.include(twoPhaseCodes(twoPhaseSuffix), "unscanned-suffix");

              const twoPhaseFinalTick = C.evaluateCrossTargetTwoPhase({
                phase1: {
                  schemaVersion: C.CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION,
                  seamId: "physics/two-phase-final",
                  seed: seedVal,
                  caseId,
                  declaredTargets: ["native-rust", "wgsl"],
                  referenceTarget: "native-rust",
                  traces: [
                    {
                      target: "native-rust",
                      status: "ok",
                      digests: [
                        { tick: 0, digest: d0 },
                        { tick: 1, digest: d1Ref },
                      ],
                    },
                    {
                      target: "wgsl",
                      status: "ok",
                      digests: [
                        { tick: 0, digest: d0 },
                        { tick: 1, digest: d1Wgsl },
                      ],
                    },
                  ],
                },
                phase2: {
                  schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                  seamId: "physics/two-phase-final",
                  seed: seedVal,
                  caseId,
                  tick: 1,
                  declaredTargets: ["native-rust", "wgsl"],
                  referenceTarget: "native-rust",
                  tolerance: {
                    mode: "exact",
                    fieldPolicies: {
                      x: {
                        mode: "ulp",
                        maxUlps: 1,
                        precision: "f32",
                        reason: "wgsl 1-ulp rounding",
                      },
                    },
                  },
                  snapshots: [
                    {
                      target: "native-rust",
                      tick: 1,
                      entities: [{ entity: "e0", fields: { x: oneF32 } }],
                    },
                    {
                      target: "wgsl",
                      tick: 1,
                      entities: [
                        { entity: "e0", fields: { x: onePlus1UlpF32 } },
                      ],
                    },
                  ],
                },
              });
              assertValidTwoPhase(twoPhaseFinalTick);
              assert.isTrue(twoPhaseFinalTick.accepted);
              return;
            }

            const cleanDigests = makeDigestTrace(5, seedVal);
            const passOnlyPhase1 = C.evaluateCrossTargetTwoPhase({
              phase1: {
                schemaVersion: C.CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION,
                seamId: "physics/two-phase-clean",
                seed: seedVal,
                caseId,
                declaredTargets: ["native-rust", "wasm"],
                referenceTarget: "native-rust",
                traces: [
                  {
                    target: "native-rust",
                    status: "ok",
                    digests: cleanDigests,
                  },
                  { target: "wasm", status: "ok", digests: cleanDigests },
                ],
              },
            });
            assertValidTwoPhase(passOnlyPhase1);
            assert.isTrue(passOnlyPhase1.accepted);
            assert.isNull(passOnlyPhase1.phase2);
          }),
      })
  );

  it.effect(
    "recomputes canonical tick digests from phase 2 snapshots and fails closed whenever a snapshot does not match its phase 1 tick digest",
    () =>
      checkTapeRuns({
        seed: 0x2844_0004,
        runs: 40,
        concurrency: 4,
        gen: (t) => ({
          tick: t.int(0, 50),
          seedVal: t.int(1, 500_000),
          hiddenDelta: t.int(1, 100),
        }),
        prop: ({ tick, seedVal, hiddenDelta }) =>
          Effect.sync(() => {
            const caseId = `case/digest-bind/${String(seedVal)}`;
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
            const realRefEntities: ReadonlyArray<C.TickEntitySnapshot> = [
              { entity: "e0", fields: { x: oneF32, secret: 1 } },
            ];
            const realWgslEntities: ReadonlyArray<C.TickEntitySnapshot> = [
              {
                entity: "e0",
                fields: { x: oneF32, secret: 1 + hiddenDelta },
              },
            ];
            const dRef = C.computeTickSnapshotDigest(tick, realRefEntities);
            const dWgsl = C.computeTickSnapshotDigest(tick, realWgslEntities);

            const forgedRefEntities: ReadonlyArray<C.TickEntitySnapshot> = [
              { entity: "e0", fields: { x: oneF32 } },
            ];
            const forgedWgslEntities: ReadonlyArray<C.TickEntitySnapshot> = [
              { entity: "e0", fields: { x: onePlus1UlpF32 } },
            ];
            const tolPolicy: C.SeamFloatPolicy = {
              mode: "exact",
              fieldPolicies: {
                x: {
                  mode: "ulp",
                  maxUlps: 1,
                  precision: "f32",
                  reason: "wgsl 1-ulp rounding",
                },
              },
            };

            const spoofedBoth = C.evaluateCrossTargetTwoPhase({
              phase1: {
                schemaVersion: C.CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION,
                seamId: "physics/spoofed-snapshots",
                seed: seedVal,
                caseId,
                declaredTargets: ["native-rust", "wgsl"],
                referenceTarget: "native-rust",
                traces: [
                  {
                    target: "native-rust",
                    status: "ok",
                    digests: [{ tick, digest: dRef }],
                  },
                  {
                    target: "wgsl",
                    status: "ok",
                    digests: [{ tick, digest: dWgsl }],
                  },
                ],
              },
              phase2: {
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/spoofed-snapshots",
                seed: seedVal,
                caseId,
                tick,
                declaredTargets: ["native-rust", "wgsl"],
                referenceTarget: "native-rust",
                tolerance: tolPolicy,
                snapshots: [
                  { target: "native-rust", tick, entities: forgedRefEntities },
                  { target: "wgsl", tick, entities: forgedWgslEntities },
                ],
              },
            });
            assertValidTwoPhase(spoofedBoth);
            assert.isFalse(spoofedBoth.accepted);
            assert.include(
              twoPhaseCodes(spoofedBoth),
              "snapshot-digest-mismatch"
            );
            const mismatchTargets = Arr.map(
              Arr.filter(
                spoofedBoth.violations,
                (w) => w.code === "snapshot-digest-mismatch"
              ),
              (w) => w.target
            );
            assert.include(mismatchTargets, "native-rust");
            assert.include(mismatchTargets, "wgsl");
            const wgslWitness = Arr.findFirst(
              spoofedBoth.violations,
              (w) =>
                w.code === "snapshot-digest-mismatch" && w.target === "wgsl"
            );
            assert.strictEqual(wgslWitness._tag, "Some");
            if (wgslWitness._tag === "Some") {
              assert.strictEqual(wgslWitness.value.tick, tick);
              assert.strictEqual(wgslWitness.value.entity, "<snapshot>");
              assert.strictEqual(wgslWitness.value.field, "digest");
              assert.strictEqual(wgslWitness.value.expected, dWgsl);
              assert.strictEqual(
                wgslWitness.value.actual,
                C.computeTickSnapshotDigest(tick, forgedWgslEntities)
              );
              assert.strictEqual(wgslWitness.value.seed, seedVal);
              assert.strictEqual(wgslWitness.value.caseId, caseId);
            }

            const dRefExact = C.computeTickSnapshotDigest(
              tick,
              forgedRefEntities
            );
            const spoofedPeerOnly = C.evaluateCrossTargetTwoPhase({
              phase1: {
                schemaVersion: C.CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION,
                seamId: "physics/spoofed-peer",
                seed: seedVal,
                caseId,
                declaredTargets: ["native-rust", "wgsl"],
                referenceTarget: "native-rust",
                traces: [
                  {
                    target: "native-rust",
                    status: "ok",
                    digests: [{ tick, digest: dRefExact }],
                  },
                  {
                    target: "wgsl",
                    status: "ok",
                    digests: [{ tick, digest: dWgsl }],
                  },
                ],
              },
              phase2: {
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/spoofed-peer",
                seed: seedVal,
                caseId,
                tick,
                declaredTargets: ["native-rust", "wgsl"],
                referenceTarget: "native-rust",
                tolerance: tolPolicy,
                snapshots: [
                  { target: "native-rust", tick, entities: forgedRefEntities },
                  { target: "wgsl", tick, entities: forgedWgslEntities },
                ],
              },
            });
            assertValidTwoPhase(spoofedPeerOnly);
            assert.isFalse(spoofedPeerOnly.accepted);
            assert.include(
              twoPhaseCodes(spoofedPeerOnly),
              "snapshot-digest-mismatch"
            );

            const standaloneBadDigest = C.evaluateCrossTargetTickDrilldown({
              schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
              seamId: "physics/standalone-digest-mismatch",
              seed: seedVal,
              caseId,
              tick,
              declaredTargets: ["native-rust", "wgsl"],
              referenceTarget: "native-rust",
              tolerance: tolPolicy,
              snapshots: [
                {
                  target: "native-rust",
                  tick,
                  digest: dRef,
                  entities: forgedRefEntities,
                },
                {
                  target: "wgsl",
                  tick,
                  digest: C.computeTickSnapshotDigest(tick, forgedWgslEntities),
                  entities: forgedWgslEntities,
                },
              ],
            });
            assertValidPhase2(standaloneBadDigest);
            assert.isFalse(standaloneBadDigest.accepted);
            assert.include(
              phase2Codes(standaloneBadDigest),
              "snapshot-digest-mismatch"
            );

            const dWgslMatching = C.computeTickSnapshotDigest(
              tick,
              forgedWgslEntities
            );
            const badVerdictDigest = C.evaluateCrossTargetTwoPhase({
              phase1: {
                schemaVersion: C.CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION,
                seamId: "physics/bad-p1-verdict-digest",
                seed: seedVal,
                caseId,
                declaredTargets: ["native-rust", "wgsl"],
                referenceTarget: "native-rust",
                traces: [
                  {
                    target: "native-rust",
                    status: "ok",
                    digests: [{ tick, digest: dRefExact }],
                  },
                  {
                    target: "wgsl",
                    status: "ok",
                    digests: [{ tick, digest: dWgslMatching }],
                  },
                ],
              },
              phase2: {
                schemaVersion: C.CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
                seamId: "physics/bad-p1-verdict-digest",
                seed: seedVal,
                caseId,
                tick,
                phase1VerdictDigest: syntheticDigest(99, seedVal, tick),
                declaredTargets: ["native-rust", "wgsl"],
                referenceTarget: "native-rust",
                tolerance: tolPolicy,
                snapshots: [
                  { target: "native-rust", tick, entities: forgedRefEntities },
                  { target: "wgsl", tick, entities: forgedWgslEntities },
                ],
              },
            });
            assertValidTwoPhase(badVerdictDigest);
            assert.isFalse(badVerdictDigest.accepted);
            assert.include(
              twoPhaseCodes(badVerdictDigest),
              "snapshot-digest-mismatch"
            );
          }),
      })
  );
});
