import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";

import { assertValidVerdict, codesOf, oracleTestOps } from "./shared.fake.ts";

const { pair } = oracleTestOps;

export const checkIeee754ZeroNanInfEdge = (edge: number): boolean => {
  if (edge === 0) {
    const strictNegZero = pair(-0, 0);
    assertValidVerdict(strictNegZero);
    assert.isFalse(strictNegZero.accepted);
    assert.strictEqual(strictNegZero.firstMismatch?.leftValue, '["n","-0"]');
    assert.strictEqual(strictNegZero.firstMismatch?.rightValue, '["n",0]');

    const ulpNegZero = pair(-0, 0, {
      mode: "exact",
      fieldPolicies: {
        v: {
          mode: "ulp",
          maxUlps: 4,
          reason: "f32 rounding envelope",
        },
      },
    });
    assert.isFalse(ulpNegZero.accepted);

    const globalEquivNegZero = pair(-0, 0, {
      mode: "exact",
      signedZeroPolicy: "equivalent",
    });
    assertValidVerdict(globalEquivNegZero);
    assert.isFalse(globalEquivNegZero.accepted);
    assert.include(codesOf(globalEquivNegZero), "invalid-input");

    const globalEquivWithReason = pair(-0, 0, {
      mode: "exact",
      signedZeroPolicy: "equivalent",
      reason: "global relaxation must fail",
    });
    assertValidVerdict(globalEquivWithReason);
    assert.isFalse(globalEquivWithReason.accepted);
    assert.include(codesOf(globalEquivWithReason), "invalid-input");

    const unreasonedFieldNegZero = pair(-0, 0, {
      mode: "exact",
      fieldPolicies: {
        v: { mode: "exact", signedZeroPolicy: "equivalent" },
      },
    });
    assertValidVerdict(unreasonedFieldNegZero);
    assert.isFalse(unreasonedFieldNegZero.accepted);
    assert.include(codesOf(unreasonedFieldNegZero), "invalid-input");

    const perFieldNegZero = pair(-0, 0, {
      mode: "exact",
      fieldPolicies: {
        v: {
          mode: "exact",
          signedZeroPolicy: "equivalent",
          reason: "wgsl zero sign normalization",
        },
      },
    });
    assertValidVerdict(perFieldNegZero);
    assert.isTrue(perFieldNegZero.accepted);

    const directUnreasoned = C.compareSeamNumbers({
      left: -0,
      right: 0,
      policy: { mode: "exact", signedZeroPolicy: "equivalent" },
    });
    assert.isFalse(directUnreasoned.equal);

    const bypassPolicy: C.SeamFloatPolicy = { mode: "exact" };
    Object.assign(bypassPolicy, {
      signedZeroPolicy: "equivalent",
      reason: "attempted global bypass",
    });
    const directBypass = C.compareSeamValues({
      left: { other: -0 },
      right: { other: 0 },
      policy: bypassPolicy,
    });
    assert.isDefined(directBypass);

    const vOnlyPolicy: C.SeamFloatPolicy = {
      mode: "exact",
      fieldPolicies: {
        v: {
          mode: "exact",
          signedZeroPolicy: "equivalent",
          reason: "wgsl zero sign normalization",
        },
      },
    };
    assert.isUndefined(
      C.compareSeamValues({
        left: -0,
        right: 0,
        policy: vOnlyPolicy,
        rootPath: "v",
      })
    );
    assert.isUndefined(
      C.compareSeamValues({
        left: -0,
        right: 0,
        policy: vOnlyPolicy,
        rootPath: "state.v",
      })
    );
    for (const prefixed of ["statev", "eventsv", "actionsv"]) {
      const leaked = C.compareSeamValues({
        left: -0,
        right: 0,
        policy: vOnlyPolicy,
        rootPath: prefixed,
      });
      assert.isDefined(leaked);
      assert.strictEqual(leaked.path, prefixed);
      assert.strictEqual(leaked.distance?.signedZeroDiff, true);
    }
    const statevOracle = C.evaluateCrossTargetOracle({
      schemaVersion: C.CROSS_TARGET_ORACLE_SCHEMA_VERSION,
      seamId: "ieee754/statev-no-leak",
      declaredTargets: ["native-rust", "wasm"],
      tolerance: vOnlyPolicy,
      traces: [
        {
          target: "native-rust",
          status: "ok",
          steps: [{ tick: 0, state: { statev: -0 }, events: [] }],
        },
        {
          target: "wasm",
          status: "ok",
          steps: [{ tick: 0, state: { statev: 0 }, events: [] }],
        },
      ],
    });
    assertValidVerdict(statevOracle);
    assert.isFalse(statevOracle.accepted);
    assert.strictEqual(statevOracle.firstMismatch?.field, "statev");
    return true;
  }
  if (edge === 1) {
    const nanDefault = pair(Number.NaN, Number.NaN);
    assertValidVerdict(nanDefault);
    assert.isFalse(nanDefault.accepted);

    const globalNanEqual = pair(Number.NaN, Number.NaN, {
      mode: "exact",
      nanPolicy: "canonical-equal",
    });
    assertValidVerdict(globalNanEqual);
    assert.isFalse(globalNanEqual.accepted);
    assert.include(codesOf(globalNanEqual), "invalid-input");

    const globalNanWithReason = pair(Number.NaN, Number.NaN, {
      mode: "exact",
      nanPolicy: "canonical-equal",
      reason: "global NaN relaxation must fail",
    });
    assertValidVerdict(globalNanWithReason);
    assert.isFalse(globalNanWithReason.accepted);
    assert.include(codesOf(globalNanWithReason), "invalid-input");

    const unreasonedNanField = pair(Number.NaN, Number.NaN, {
      mode: "exact",
      fieldPolicies: {
        v: { mode: "exact", nanPolicy: "canonical-equal" },
      },
    });
    assertValidVerdict(unreasonedNanField);
    assert.isFalse(unreasonedNanField.accepted);
    assert.include(codesOf(unreasonedNanField), "invalid-input");

    const directNativeBitIdentical = C.compareSeamNumbers({
      left: Number.NaN,
      right: Number.NaN,
      policy: {
        mode: "exact",
        nanPolicy: "bit-identical",
        reason: "bit-identical requires tagged IEEE-754 bits",
      },
    });
    assert.isFalse(directNativeBitIdentical.equal);
    assert.strictEqual(directNativeBitIdentical.reason, "nan-forbidden");

    const nativeNanBitIdentical = pair(Number.NaN, Number.NaN, {
      mode: "exact",
      fieldPolicies: {
        v: {
          mode: "exact",
          nanPolicy: "bit-identical",
          reason: "bit-identical requires tagged IEEE-754 bits",
        },
      },
    });
    assertValidVerdict(nativeNanBitIdentical);
    assert.isFalse(nativeNanBitIdentical.accepted);
    assert.include(codesOf(nativeNanBitIdentical), "trace-divergence");

    const nanEqual = pair(Number.NaN, Number.NaN, {
      mode: "exact",
      fieldPolicies: {
        v: {
          mode: "exact",
          nanPolicy: "canonical-equal",
          reason: "documented NaN parity on v",
        },
      },
    });
    assertValidVerdict(nanEqual);
    assert.isTrue(nanEqual.accepted);

    const nanVsZero = pair(Number.NaN, 0, {
      mode: "exact",
      fieldPolicies: {
        v: {
          mode: "abs",
          epsilon: 100,
          nanPolicy: "canonical-equal",
          reason: "wide finite envelope",
        },
      },
    });
    assert.isFalse(nanVsZero.accepted);
    return true;
  }
  if (edge === 2) {
    const posInfEq = pair(Number.POSITIVE_INFINITY, Number.POSITIVE_INFINITY);
    assert.isTrue(posInfEq.accepted);

    const signInf = pair(Number.POSITIVE_INFINITY, Number.NEGATIVE_INFINITY, {
      mode: "exact",
      fieldPolicies: {
        v: {
          mode: "abs",
          epsilon: 1e10,
          reason: "large finite envelope",
        },
      },
    });
    assert.isFalse(signInf.accepted);

    const infForbid = pair(Number.POSITIVE_INFINITY, Number.POSITIVE_INFINITY, {
      mode: "exact",
      infinityPolicy: "forbid",
    });
    assert.isFalse(infForbid.accepted);

    const infVsFinite = pair(Number.POSITIVE_INFINITY, 1e308, {
      mode: "exact",
      fieldPolicies: {
        v: {
          mode: "ulp",
          maxUlps: 10,
          reason: "finite rounding envelope",
        },
      },
    });
    assert.isFalse(infVsFinite.accepted);
    return true;
  }
  if (edge === 3) {
    const f32Overflow = pair(1e100, 2e100, {
      mode: "exact",
      fieldPolicies: {
        v: {
          mode: "ulp",
          maxUlps: 1,
          precision: "f32",
          reason: "wgsl f32 parity",
        },
      },
    });
    assertValidVerdict(f32Overflow);
    assert.isFalse(f32Overflow.accepted);
    return true;
  }
  return false;
};
