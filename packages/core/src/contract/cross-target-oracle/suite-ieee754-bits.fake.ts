import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import { assertValidVerdict } from "./shared.fake.ts";

export const registerIeee754BitsTests = () => {
  it.effect(
    "preserves IEEE-754 f64/f32 bit patterns across JSON, ignores display in equality/hashing, rejects malformed hex, and emits actionable witnesses",
    () =>
      checkTapeRuns({
        seed: 0x2842_0005,
        runs: 60,
        concurrency: 4,
        gen: (t, run) => ({
          mode: run % 6,
          rawInt: t.int(-1000, 1000),
          seedVal: t.int(1, 999_999),
        }),
        prop: ({ mode, rawInt, seedVal }) =>
          Effect.sync(() => {
            const f64Val = C.encodeIeee754F64(
              rawInt / 8,
              `approx-${String(rawInt)}`
            );
            const f64SameNoDisplay: C.Ieee754BitsF64 = {
              kind: "f64",
              bits: f64Val.bits,
            };
            const f64DiffDisplay: C.Ieee754BitsF64 = {
              kind: "f64",
              bits: f64Val.bits,
              display: "totally-different-human-label",
            };
            assert.strictEqual(
              C.encodeSeamValue(f64Val),
              C.encodeSeamValue(f64SameNoDisplay)
            );
            assert.strictEqual(
              C.encodeSeamValue(f64Val),
              C.encodeSeamValue(f64DiffDisplay)
            );

            const f32Val = C.encodeIeee754F32(rawInt / 4, "f32-label");
            assert.strictEqual(f32Val.bits.length, 8);
            assert.strictEqual(f64Val.bits.length, 16);
            assert.isTrue(Result.isSuccess(C.decodeIeee754Bits(f64Val)));
            assert.isTrue(Result.isSuccess(C.decodeIeee754Bits(f32Val)));

            if (mode === 0) {
              const jsonInput = JSON.stringify({
                schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                seamId: "ieee754/bits-display-ignored",
                seed: seedVal,
                caseId: `case/${String(seedVal)}`,
                declaredTargets: ["native-rust", "wasm"],
                traces: [
                  {
                    target: "native-rust",
                    status: "ok",
                    steps: [{ tick: 0, state: { pos: f64Val }, events: [] }],
                  },
                  {
                    target: "wasm",
                    status: "ok",
                    steps: [
                      { tick: 0, state: { pos: f64DiffDisplay }, events: [] },
                    ],
                  },
                ],
              });
              const v = C.evaluateCrossTargetOracleJson(jsonInput);
              assertValidVerdict(v);
              assert.isTrue(v.accepted);
              return;
            }
            if (mode === 1) {
              const negZero: C.Ieee754BitsF64 = {
                kind: "f64",
                bits: "8000000000000000",
                display: "-0.0",
              };
              const posZero: C.Ieee754BitsF64 = {
                kind: "f64",
                bits: "0000000000000000",
                display: "+0.0",
              };
              assert.strictEqual(C.classifyIeee754Bits(negZero), "neg-zero");
              assert.strictEqual(C.classifyIeee754Bits(posZero), "pos-zero");
              assert.strictEqual(
                C.ieee754BitsUlpDistance(negZero, posZero),
                1n
              );

              const v = C.evaluateCrossTargetOracleJson(
                JSON.stringify({
                  schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                  seamId: "ieee754/bits-signed-zero",
                  seed: seedVal,
                  caseId: `case/sz/${String(seedVal)}`,
                  declaredTargets: ["native-rust", "wasm"],
                  traces: [
                    {
                      target: "native-rust",
                      status: "ok",
                      steps: [
                        {
                          tick: 3,
                          state: { entities: [{ id: 0, vel: negZero }] },
                          events: [],
                        },
                      ],
                    },
                    {
                      target: "wasm",
                      status: "ok",
                      steps: [
                        {
                          tick: 3,
                          state: { entities: [{ id: 0, vel: posZero }] },
                          events: [],
                        },
                      ],
                    },
                  ],
                })
              );
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.isNotNull(v.firstMismatch);
              assert.strictEqual(v.firstMismatch.target, "wasm");
              assert.strictEqual(v.firstMismatch.tick, 3);
              assert.strictEqual(v.firstMismatch.entity, "entities[0]");
              assert.strictEqual(v.firstMismatch.field, "vel");
              assert.strictEqual(v.firstMismatch.seed, seedVal);
              assert.strictEqual(
                v.firstMismatch.caseId,
                `case/sz/${String(seedVal)}`
              );
              assert.strictEqual(
                v.firstMismatch.distance?.signedZeroDiff,
                true
              );
              return;
            }
            if (mode === 2) {
              const qNanA: C.Ieee754BitsF64 = {
                kind: "f64",
                bits: "7ff8000000000000",
                display: "NaN",
              };
              const qNanB: C.Ieee754BitsF64 = {
                kind: "f64",
                bits: "7ff8000000000001",
                display: "NaN",
              };
              assert.strictEqual(C.classifyIeee754Bits(qNanA), "nan");

              const defaultForbid = C.compareIeee754Bits({
                left: qNanA,
                right: qNanA,
              });
              assert.isFalse(defaultForbid.equal);

              const unreasonedBitIdentical = C.compareIeee754Bits({
                left: qNanA,
                right: qNanA,
                policy: { mode: "exact", nanPolicy: "bit-identical" },
              });
              assert.isFalse(unreasonedBitIdentical.equal);

              const unreasonedSignedZeroBits = C.compareIeee754Bits({
                left: { kind: "f64", bits: "8000000000000000" },
                right: { kind: "f64", bits: "0000000000000000" },
                policy: { mode: "exact", signedZeroPolicy: "equivalent" },
              });
              assert.isFalse(unreasonedSignedZeroBits.equal);

              const bitIdenticalSame = C.compareIeee754Bits({
                left: qNanA,
                right: qNanA,
                policy: {
                  mode: "exact",
                  nanPolicy: "bit-identical",
                  reason: "documented NaN payload parity",
                },
              });
              assert.isTrue(bitIdenticalSame.equal);

              const bitIdenticalDiffPayload = C.compareIeee754Bits({
                left: qNanA,
                right: qNanB,
                policy: {
                  mode: "exact",
                  nanPolicy: "bit-identical",
                  reason: "documented NaN payload parity",
                },
              });
              assert.isFalse(bitIdenticalDiffPayload.equal);
              return;
            }
            if (mode === 3) {
              const posInf: C.Ieee754BitsF32 = {
                kind: "f32",
                bits: "7f800000",
                display: "+Infinity",
              };
              const negInf: C.Ieee754BitsF32 = {
                kind: "f32",
                bits: "ff800000",
                display: "-Infinity",
              };
              assert.strictEqual(C.classifyIeee754Bits(posInf), "pos-inf");
              assert.strictEqual(C.classifyIeee754Bits(negInf), "neg-inf");
              assert.isTrue(
                C.compareIeee754Bits({ left: posInf, right: posInf }).equal
              );
              assert.isFalse(
                C.compareIeee754Bits({ left: posInf, right: negInf }).equal
              );
              return;
            }
            if (mode === 4) {
              const malformedCases: ReadonlyArray<unknown> = [
                { kind: "f64", bits: "3ff00000" },
                { kind: "f32", bits: "3ff0000000000000" },
                { kind: "f64", bits: "3FF0000000000000" },
                { kind: "f32", bits: "zzzzzzzz" },
                { kind: "f64", bits: "3ff0000000000000", extra: 1 },
                { kind: "f32", bits: "3f800000", display: "bad\0nul" },
              ];
              for (const bad of malformedCases) {
                assert.isTrue(Result.isFailure(C.decodeIeee754Bits(bad)));
                const v = C.evaluateCrossTargetOracle({
                  schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
                  seamId: "ieee754/malformed",
                  seed: seedVal,
                  caseId: "case/malformed",
                  declaredTargets: ["native-rust", "wasm"],
                  traces: [
                    {
                      target: "native-rust",
                      status: "ok",
                      steps: [{ tick: 0, state: { x: bad }, events: [] }],
                    },
                    {
                      target: "wasm",
                      status: "ok",
                      steps: [{ tick: 0, state: { x: bad }, events: [] }],
                    },
                  ],
                });
                assertValidVerdict(v);
                assert.isFalse(v.accepted);
              }
              return;
            }
            const f32One: C.Ieee754BitsF32 = {
              kind: "f32",
              bits: "3f800000",
              display: "1.0",
            };
            const f32OnePlus2Ulp: C.Ieee754BitsF32 = {
              kind: "f32",
              bits: "3f800002",
              display: "1.0+2ulp",
            };
            assert.strictEqual(
              C.ieee754BitsUlpDistance(f32One, f32OnePlus2Ulp),
              2n
            );
            const strictFail = C.evaluateCrossTargetOracle({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "ieee754/f32-ulp",
              seed: seedVal,
              caseId: "case/f32-ulp",
              declaredTargets: ["native-rust", "wgsl"],
              traces: [
                {
                  target: "native-rust",
                  status: "ok",
                  steps: [{ tick: 0, state: { x: f32One }, events: [] }],
                },
                {
                  target: "wgsl",
                  status: "ok",
                  steps: [
                    { tick: 0, state: { x: f32OnePlus2Ulp }, events: [] },
                  ],
                },
              ],
            });
            assertValidVerdict(strictFail);
            assert.isFalse(strictFail.accepted);
            assert.strictEqual(
              strictFail.firstMismatch?.distance?.ulpDelta,
              "2"
            );

            const tolPass = C.evaluateCrossTargetOracle({
              schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
              seamId: "ieee754/f32-ulp",
              seed: seedVal,
              caseId: "case/f32-ulp",
              declaredTargets: ["native-rust", "wgsl"],
              tolerance: {
                mode: "exact",
                fieldPolicies: {
                  x: {
                    mode: "ulp",
                    maxUlps: 2,
                    precision: "f32",
                    reason: "wgsl f32 trig drift",
                  },
                },
              },
              traces: [
                {
                  target: "native-rust",
                  status: "ok",
                  steps: [{ tick: 0, state: { x: f32One }, events: [] }],
                },
                {
                  target: "wgsl",
                  status: "ok",
                  steps: [
                    { tick: 0, state: { x: f32OnePlus2Ulp }, events: [] },
                  ],
                },
              ],
            });
            assertValidVerdict(tolPass);
            assert.isTrue(tolPass.accepted);
          }),
      })
  );
};
