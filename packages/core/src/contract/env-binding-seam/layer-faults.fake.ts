import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";

import { baseValidInput, envBindingOps } from "./fixtures.fake.ts";

const { hasCode } = envBindingOps;

const FAULT_CASES = [
  "emptyRuntime",
  "emptyStack",
  "emptyWrappers",
  "invalidNameWhitespace",
  "invalidNameDash",
  "invalidNameProto",
  "duplicateRuntime",
  "duplicateStack",
  "duplicateSecretGrant",
  "duplicateWrapper",
  "duplicateWrapperBinding",
  "duplicateAllowlist",
  "caseCollisionCrossLayer",
  "caseCollisionSameLayer",
  "missingInRuntimeFromStack",
  "missingInRuntimeFromWrapper",
  "missingInStackFromRuntime",
  "stackSourceUnset",
  "missingInPassthroughWrapper",
  "wrapperOmitAction",
  "wrapperUnsetNames",
  "wrapperDenylist",
  "wrapperStripAction",
  "wrapperUnsetAction",
  "wrapperAllowlistOmission",
  "wrapperScrubsEnvWithoutForward",
  "kindMismatchStack",
  "kindMismatchWrapper",
  "missingSecretGrant",
  "secretGrantDenied",
  "orphanSecretGrant",
  "nonSecretGrantedAsSecret",
  "defaultOffMissingFlag",
  "defaultOffMissingBehavior",
  "defaultOffMissingExpr",
  "defaultOffRequiredMissing",
  "requiredMissingUnsetBehavior",
  "defaultOffFalse",
  "defaultOnBehavior",
  "optionalFailClosed",
  "ambiguousBehavior",
  "unsetBehaviorValue",
  "truthyDefaultExpr",
  "booleanFalseFallbackExpr",
  "mismatchedBindingDefaultExpr",
] as const;

type FaultCase = (typeof FAULT_CASES)[number];

const EXPECTED_FAULT_CODE: Readonly<
  Record<FaultCase, C.EnvBindingViolationCode>
> = {
  emptyRuntime: "empty-runtime-bindings",
  emptyStack: "empty-stack-bindings",
  emptyWrappers: "empty-deploy-wrappers",
  invalidNameWhitespace: "invalid-binding-name",
  invalidNameDash: "invalid-binding-name",
  invalidNameProto: "invalid-binding-name",
  duplicateRuntime: "duplicate-binding",
  duplicateStack: "duplicate-binding",
  duplicateSecretGrant: "duplicate-binding",
  duplicateWrapper: "duplicate-wrapper",
  duplicateWrapperBinding: "duplicate-binding",
  duplicateAllowlist: "duplicate-binding",
  caseCollisionCrossLayer: "case-collision",
  caseCollisionSameLayer: "case-collision",
  missingInRuntimeFromStack: "missing-in-worker-runtime",
  missingInRuntimeFromWrapper: "missing-in-worker-runtime",
  missingInStackFromRuntime: "missing-in-stack-iac",
  stackSourceUnset: "missing-in-stack-iac",
  missingInPassthroughWrapper: "missing-in-deploy-wrapper",
  wrapperOmitAction: "missing-in-deploy-wrapper",
  wrapperUnsetNames: "wrapper-silent-strip",
  wrapperDenylist: "wrapper-silent-strip",
  wrapperStripAction: "wrapper-silent-strip",
  wrapperUnsetAction: "wrapper-silent-strip",
  wrapperAllowlistOmission: "wrapper-silent-strip",
  wrapperScrubsEnvWithoutForward: "wrapper-silent-strip",
  kindMismatchStack: "kind-mismatch",
  kindMismatchWrapper: "kind-mismatch",
  missingSecretGrant: "missing-secret-grant",
  secretGrantDenied: "secret-grant-denied",
  orphanSecretGrant: "orphan-secret-grant",
  nonSecretGrantedAsSecret: "non-secret-granted-as-secret",
  defaultOffMissingFlag: "default-off-missing",
  defaultOffMissingBehavior: "default-off-missing",
  defaultOffMissingExpr: "default-off-missing",
  defaultOffRequiredMissing: "default-off-missing",
  requiredMissingUnsetBehavior: "default-off-missing",
  defaultOffFalse: "default-off-violated",
  defaultOnBehavior: "default-off-violated",
  optionalFailClosed: "default-off-violated",
  ambiguousBehavior: "ambiguous-unset-behavior",
  unsetBehaviorValue: "ambiguous-unset-behavior",
  truthyDefaultExpr: "truthy-default-expression",
  booleanFalseFallbackExpr: "truthy-default-expression",
  mismatchedBindingDefaultExpr: "truthy-default-expression",
};

const mutateFault = (
  base: C.EnvBindingInput,
  fault: FaultCase
): C.EnvBindingInput => {
  const [rt0, rt1, rt2, rt3] = base.runtimeBindings;
  const [st0, st1, st2, st3] = base.stackBindings;
  const [w0, w1] = base.deployWrappers;
  const [g0, g1] = base.secretGrants;
  if (
    !rt0 ||
    !rt1 ||
    !rt2 ||
    !rt3 ||
    !st0 ||
    !st1 ||
    !st2 ||
    !st3 ||
    !w0 ||
    !w1 ||
    !g0 ||
    !g1
  )
    return base;
  switch (fault) {
    case "emptyRuntime":
      return { ...base, runtimeBindings: [] };
    case "emptyStack":
      return { ...base, stackBindings: [] };
    case "emptyWrappers":
      return { ...base, deployWrappers: [] };
    case "invalidNameWhitespace":
      return {
        ...base,
        runtimeBindings: [{ ...rt0, name: " API_ORIGIN " }, rt1, rt2, rt3],
      };
    case "invalidNameDash":
      return {
        ...base,
        runtimeBindings: [{ ...rt0, name: "API-ORIGIN" }, rt1, rt2, rt3],
      };
    case "invalidNameProto":
      return {
        ...base,
        runtimeBindings: [{ ...rt0, name: "__proto__" }, rt1, rt2, rt3],
      };
    case "duplicateRuntime":
      return { ...base, runtimeBindings: [rt0, rt0, rt1, rt2, rt3] };
    case "duplicateStack":
      return { ...base, stackBindings: [st0, st0, st1, st2, st3] };
    case "duplicateSecretGrant":
      return { ...base, secretGrants: [g0, g0, g1] };
    case "duplicateWrapper":
      return {
        ...base,
        deployWrappers: [w0, { ...w1, wrapperId: w0.wrapperId }],
      };
    case "duplicateWrapperBinding": {
      const firstBinding = w0.bindings[0];
      if (!firstBinding) return base;
      return {
        ...base,
        deployWrappers: [
          { ...w0, bindings: [firstBinding, ...w0.bindings] },
          w1,
        ],
      };
    }
    case "duplicateAllowlist":
      return {
        ...base,
        deployWrappers: [
          w0,
          { ...w1, allowlist: ["API_ORIGIN", ...(w1.allowlist ?? [])] },
        ],
      };
    case "caseCollisionCrossLayer":
      return {
        ...base,
        stackBindings: [{ ...st0, name: "api_origin" }, st1, st2, st3],
      };
    case "caseCollisionSameLayer":
      return {
        ...base,
        runtimeBindings: [rt0, { ...rt0, name: "api_origin" }, rt1, rt2, rt3],
      };
    case "missingInRuntimeFromStack":
      return { ...base, runtimeBindings: [rt1, rt2, rt3] };
    case "missingInRuntimeFromWrapper":
      return {
        ...base,
        deployWrappers: [
          {
            ...w0,
            bindings: [
              ...w0.bindings,
              { name: "GHOST_FLAG", action: "forward" },
            ],
          },
          w1,
        ],
      };
    case "missingInStackFromRuntime":
      return { ...base, stackBindings: [st1, st2, st3] };
    case "stackSourceUnset":
      return {
        ...base,
        stackBindings: [{ ...st0, source: "unset" }, st1, st2, st3],
      };
    case "missingInPassthroughWrapper":
      return {
        ...base,
        deployWrappers: [{ ...w0, bindings: w0.bindings.slice(1) }, w1],
      };
    case "wrapperOmitAction":
      return {
        ...base,
        deployWrappers: [
          {
            ...w0,
            bindings: [
              { name: "API_ORIGIN", action: "omit", kind: "env" },
              ...w0.bindings.slice(1),
            ],
          },
          w1,
        ],
      };
    case "wrapperUnsetNames":
      return {
        ...base,
        deployWrappers: [{ ...w0, unsetNames: ["ENABLE_HEDGING"] }, w1],
      };
    case "wrapperDenylist":
      return {
        ...base,
        deployWrappers: [{ ...w0, denylist: ["API_ORIGIN"] }, w1],
      };
    case "wrapperStripAction":
      return {
        ...base,
        deployWrappers: [
          {
            ...w0,
            bindings: [
              { name: "API_ORIGIN", action: "strip", kind: "env" },
              ...w0.bindings.slice(1),
            ],
          },
          w1,
        ],
      };
    case "wrapperUnsetAction":
      return {
        ...base,
        deployWrappers: [
          {
            ...w0,
            bindings: [
              { name: "API_ORIGIN", action: "unset", kind: "env" },
              ...w0.bindings.slice(1),
            ],
          },
          w1,
        ],
      };
    case "wrapperAllowlistOmission":
      return {
        ...base,
        deployWrappers: [
          w0,
          { ...w1, allowlist: ["API_ORIGIN", "SIGNING_KEY", "SHADOW_SECRET"] },
        ],
      };
    case "wrapperScrubsEnvWithoutForward":
      return {
        ...base,
        deployWrappers: [
          {
            ...w0,
            scrubsEnv: true,
            bindings: w0.bindings.slice(1),
          },
          w1,
        ],
      };
    case "kindMismatchStack":
      return {
        ...base,
        stackBindings: [{ ...st0, kind: "secret" }, st1, st2, st3],
      };
    case "kindMismatchWrapper":
      return {
        ...base,
        deployWrappers: [
          {
            ...w0,
            bindings: [
              { name: "API_ORIGIN", action: "forward", kind: "secret" },
              ...w0.bindings.slice(1),
            ],
          },
          w1,
        ],
      };
    case "missingSecretGrant":
      return { ...base, secretGrants: [g0] };
    case "secretGrantDenied":
      return { ...base, secretGrants: [g0, { ...g1, status: "denied" }] };
    case "orphanSecretGrant":
      return {
        ...base,
        secretGrants: [g0, g1, { name: "UNUSED_SECRET", status: "granted" }],
      };
    case "nonSecretGrantedAsSecret":
      return {
        ...base,
        secretGrants: [g0, g1, { name: "API_ORIGIN", status: "granted" }],
      };
    case "defaultOffMissingFlag":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          {
            name: rt1.name,
            kind: rt1.kind,
            necessity: "optional",
            unsetBehavior: "default-off",
            defaultExpression: 'env.ENABLE_HEDGING === "true"',
          },
          rt2,
          rt3,
        ],
      };
    case "defaultOffMissingBehavior":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          {
            name: rt1.name,
            kind: rt1.kind,
            necessity: "optional",
            defaultOffWhenUnset: true,
            defaultExpression: 'env.ENABLE_HEDGING === "true"',
          },
          rt2,
          rt3,
        ],
      };
    case "defaultOffMissingExpr":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          {
            name: rt1.name,
            kind: rt1.kind,
            necessity: "optional",
            defaultOffWhenUnset: true,
            unsetBehavior: "default-off",
          },
          rt2,
          rt3,
        ],
      };
    case "defaultOffRequiredMissing":
      return {
        ...base,
        runtimeBindings: [{ ...rt0, defaultOffRequired: true }, rt1, rt2, rt3],
      };
    case "requiredMissingUnsetBehavior":
      return {
        ...base,
        runtimeBindings: [
          {
            name: rt0.name,
            kind: rt0.kind,
            necessity: "required",
          },
          rt1,
          rt2,
          rt3,
        ],
      };
    case "defaultOffFalse":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          { ...rt1, defaultOffWhenUnset: false },
          rt2,
          rt3,
        ],
      };
    case "defaultOnBehavior":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          { ...rt1, unsetBehavior: "default-on" },
          rt2,
          rt3,
        ],
      };
    case "optionalFailClosed":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          { ...rt1, unsetBehavior: "fail-closed" },
          rt2,
          rt3,
        ],
      };
    case "ambiguousBehavior":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          { ...rt1, unsetBehavior: "ambiguous" },
          rt2,
          rt3,
        ],
      };
    case "unsetBehaviorValue":
      return {
        ...base,
        runtimeBindings: [rt0, { ...rt1, unsetBehavior: "unset" }, rt2, rt3],
      };
    case "truthyDefaultExpr":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          { ...rt1, defaultExpression: 'env.ENABLE_HEDGING !== "false"' },
          rt2,
          rt3,
        ],
      };
    case "booleanFalseFallbackExpr":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          {
            ...rt1,
            defaultExpression: 'Boolean(env.ENABLE_HEDGING ?? "false")',
          },
          rt2,
          rt3,
        ],
      };
    case "mismatchedBindingDefaultExpr":
      return {
        ...base,
        runtimeBindings: [
          rt0,
          {
            ...rt1,
            defaultExpression: 'env.API_ORIGIN === "true"',
          },
          rt2,
          rt3,
        ],
      };
  }
};

export const registerLayerFaults = (): void => {
  it.effect(
    "exhaustively detects every single-layer omission, silent strip, kind drift, grant drift, and default-off fault",
    () =>
      Effect.gen(function* () {
        const clean = C.evaluateEnvBindingSeam(baseValidInput());
        assert.isTrue(clean.accepted, JSON.stringify(clean.violations));
        const verdict = yield* exhaustive({
          axes: { fault: FAULT_CASES },
          prop: ({ fault }) =>
            Effect.sync(() => {
              const mutated = mutateFault(baseValidInput(), fault);
              const res = C.evaluateEnvBindingSeam(mutated);
              assert.isFalse(res.accepted, fault);
              assert.strictEqual(
                res.accepted,
                res.violations.length === 0,
                fault
              );
              assert.isTrue(
                hasCode(res, EXPECTED_FAULT_CODE[fault]),
                `${fault}: expected ${EXPECTED_FAULT_CODE[fault]}, got ${JSON.stringify(res.violations)}`
              );
              if (fault === "missingInRuntimeFromWrapper") {
                assert.isTrue(hasCode(res, "missing-in-stack-iac"), fault);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
  );
};
