import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import {
  assertValidPhase2,
  assertValidTwoPhase,
  phase2Codes,
  twoPhaseCodes,
  twoPhaseOps,
} from "./fixtures.fake.ts";

const { syntheticDigest } = twoPhaseOps;

export const registerDigestBinding = (): void => {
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
};
