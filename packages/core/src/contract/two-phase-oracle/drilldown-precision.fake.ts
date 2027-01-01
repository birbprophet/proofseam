import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";

import { assertValidPhase2, phase2Codes } from "./fixtures.fake.ts";

interface PrecisionDrilldownArgs {
  readonly scenario: number;
  readonly divergingTick: number;
  readonly seedVal: number;
  readonly caseId: string;
  readonly oneF32: C.Ieee754BitsF32;
  readonly onePlus1UlpF32: C.Ieee754BitsF32;
  readonly onePlus5UlpF32: C.Ieee754BitsF32;
  readonly refEntities: ReadonlyArray<C.TickEntitySnapshot>;
  readonly wgslEntities: ReadonlyArray<C.TickEntitySnapshot>;
}

export const runPrecisionScenario = (args: PrecisionDrilldownArgs): void => {
  const {
    caseId,
    divergingTick,
    oneF32,
    onePlus1UlpF32,
    onePlus5UlpF32,
    refEntities,
    scenario,
    seedVal,
    wgslEntities,
  } = args;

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
  assert.strictEqual(vDefault.divergences[0]?.distance?.nanInvolved, true);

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

  const vNativeNanBitIdentical = C.evaluateCrossTargetTickDrilldown({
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
        entities: [{ entity: "e0", fields: { energy: Number.NaN } }],
      },
      {
        target: "wasm",
        tick: divergingTick,
        entities: [{ entity: "e0", fields: { energy: Number.NaN } }],
      },
    ],
  });
  assertValidPhase2(vNativeNanBitIdentical);
  assert.isFalse(vNativeNanBitIdentical.accepted);
  assert.include(phase2Codes(vNativeNanBitIdentical), "field-divergence");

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
  assert.strictEqual(vAuthorized.toleratedDeviations[0]?.field, "v");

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
};
