import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import {
  assertValidPhase1,
  phase1Codes,
  twoPhaseOps,
} from "./fixtures.fake.ts";

const { makeDigestTrace } = twoPhaseOps;

export const registerPhase1Scan = (): void => {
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
};
