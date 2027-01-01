import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";

import {
  assertValidPhase2,
  assertValidTwoPhase,
  phase2Codes,
  twoPhaseCodes,
  twoPhaseOps,
} from "./fixtures.fake.ts";

const { makeDigestTrace } = twoPhaseOps;

interface StructuralDrilldownArgs {
  readonly scenario: number;
  readonly divergingTick: number;
  readonly seedVal: number;
  readonly caseId: string;
  readonly oneF32: C.Ieee754BitsF32;
  readonly onePlus1UlpF32: C.Ieee754BitsF32;
  readonly refEntities: ReadonlyArray<C.TickEntitySnapshot>;
  readonly wgslEntities: ReadonlyArray<C.TickEntitySnapshot>;
}

export const runStructuralScenario = (args: StructuralDrilldownArgs): void => {
  const {
    caseId,
    divergingTick,
    oneF32,
    onePlus1UlpF32,
    refEntities,
    scenario,
    seedVal,
    wgslEntities,
  } = args;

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
    assert.include(phase2Codes(vMismatchTick), "phase1-tick-mismatch");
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
    assert.include(phase2Codes(vUnexplained), "unexplained-digest-divergence");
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
            entities: [{ entity: "e0", fields: { x: onePlus1UlpF32 } }],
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
            entities: [{ entity: "e0", fields: { x: onePlus1UlpF32 } }],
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
};
