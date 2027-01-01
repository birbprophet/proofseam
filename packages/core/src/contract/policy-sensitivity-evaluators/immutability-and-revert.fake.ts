import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import {
  assertShadowKnobsRejected,
  isJsonRecord,
  policySensitivityOps,
} from "./fixtures.fake.ts";

const { assertAllSensitive, assertDeadFieldRejected, mergeRecord } =
  policySensitivityOps;

const encodeReceiptJson = S.encodeSync(S.fromJsonString(C.VerificationReceipt));

const VerificationPolicyParams = S.Struct({
  maxTcbLoc: S.Int.check(S.isGreaterThanOrEqualTo(1)),
  leanDeps: S.Array(
    S.Struct({
      root: C.WellFormedString,
      sha256: S.NullOr(C.Sha256Digest),
      meta: S.Boolean,
    })
  ),
  sandboxMode: C.SandboxMode,
  allowAxioms: S.Array(C.WellFormedString),
  vacuityMode: C.NonVacuityMode,
});

const decodePolicyParams = S.decodeUnknownResult(VerificationPolicyParams);

const buildReceipt = (
  policy: C.VerificationPolicy,
  moduleName: string,
  specHash: C.Sha256Digest
): C.VerificationReceipt => ({
  moduleName,
  specHash,
  backend: "lean4",
  toolchain: "tc-4.29",
  tcbLoc: 120,
  deBruijnBudgetLoc: policy.maxTcbLoc,
  theoremCount: 1,
  claims: [
    {
      name: `${moduleName}.sound`,
      status: "proven",
      evidence:
        "lean4 kernel: axiom-free proof; premises=0; mem=systemd; sandbox=bwrap",
      premises: [],
    },
  ],
  mode: "strict",
  policy,
});

const immutabilityPolicyEvaluator: C.PolicySensitivityEvaluator = (
  policy,
  input
) => {
  if (!isJsonRecord(input))
    return { status: "reject", diagnosticCode: "invalid-input" };
  const baseRaw = decodePolicyParams(input["basePolicy"]);
  const headRaw = decodePolicyParams(policy);
  const moduleName = input["moduleName"];
  const specHash = input["specHash"];
  if (
    Result.isFailure(baseRaw) ||
    Result.isFailure(headRaw) ||
    typeof moduleName !== "string" ||
    !S.is(C.Sha256Digest)(specHash)
  )
    return { status: "reject", diagnosticCode: "invalid-input" };
  const basePolicy = C.makeVerificationPolicy(baseRaw.success);
  const headPolicy = C.makeVerificationPolicy(headRaw.success);
  const baseReceipt = buildReceipt(basePolicy, moduleName, specHash);
  const headReceipt = buildReceipt(headPolicy, moduleName, specHash);
  const verdict = V.compareReceiptJsonPair({
    baseReceiptJson: encodeReceiptJson(baseReceipt),
    headReceiptJson: encodeReceiptJson(headReceipt),
  });
  return verdict.accepted
    ? { status: "accept", diagnosticCode: "preserved" }
    : {
        status: "reject",
        diagnosticCode: verdict.violations[0]?.code ?? "refused",
      };
};

const revertPersistenceEvaluator: C.PolicySensitivityEvaluator = (
  policy,
  input
) => {
  if (!isJsonRecord(input))
    return { status: "reject", diagnosticCode: "invalid-input" };
  const decoded = C.decodeRevertPersistenceSeamInput(
    mergeRecord(input, { policy })
  );
  if (Result.isFailure(decoded))
    return { status: "reject", diagnosticCode: "invalid-schema" };
  const verdict = C.evaluateRevertPersistenceSeam(decoded.success);
  return verdict.accepted
    ? { status: "accept", diagnosticCode: "accepted" }
    : {
        status: "reject",
        diagnosticCode: verdict.findings[0]?.code ?? "refused",
      };
};

export const registerImmutabilityAndRevert = (): void => {
  it.effect(
    "proves VerificationPolicy fields in compareReceiptJsonPair are causally sensitive and rejects dead/shadow knobs",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x298_0003,
          runs: 40,
          gen: (t) => ({
            budget: 2_000 + t.int(0, 500),
            tag: String(t.int(1, 999)),
          }),
          prop: ({ budget, tag }) =>
            Effect.sync(() => {
              const pinA = C.sha256Digest(`dep-a-${tag}`);
              const pinB = C.sha256Digest(`dep-b-${tag}`);
              const specHash = C.sha256Digest(`imm-spec-${tag}`);
              const basePolicy = {
                maxTcbLoc: budget,
                leanDeps: [{ root: "Dep", sha256: pinA, meta: false }],
                sandboxMode: "strict",
                allowAxioms: [],
                vacuityMode: "require-witness",
              } satisfies Record<string, S.Json>;
              const input: S.Json = {
                basePolicy,
                moduleName: `Mod${tag}`,
                specHash,
              };
              const req: C.PolicySensitivityInput = {
                declaredFields: [
                  "allowAxioms",
                  "leanDeps",
                  "maxTcbLoc",
                  "sandboxMode",
                  "vacuityMode",
                ],
                perturbations: [
                  {
                    id: "p-allowAxioms",
                    field: "allowAxioms",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      allowAxioms: ["Custom.gift"],
                    },
                    input,
                  },
                  {
                    id: "p-leanDeps",
                    field: "leanDeps",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      leanDeps: [{ root: "Dep", sha256: pinB, meta: false }],
                    },
                    input,
                  },
                  {
                    id: "p-maxTcbLoc",
                    field: "maxTcbLoc",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      maxTcbLoc: budget + 50,
                    },
                    input,
                  },
                  {
                    id: "p-sandboxMode",
                    field: "sandboxMode",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      sandboxMode: "auto",
                    },
                    input,
                  },
                  {
                    id: "p-vacuityMode",
                    field: "vacuityMode",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      vacuityMode: "refute-vacuous",
                    },
                    input,
                  },
                ],
                evaluator: immutabilityPolicyEvaluator,
              };
              assertAllSensitive(req, {
                allowAxioms: "policy-weakened",
                leanDeps: "policy-weakened",
                maxTcbLoc: "budget-raised",
                sandboxMode: "policy-weakened",
                vacuityMode: "policy-weakened",
              });
              assertDeadFieldRejected(req, "unusedAuditLabel", "v1", "v2");
              assertShadowKnobsRejected(req);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 40);
      }),
    30_000
  );

  it.effect(
    "proves all 9 CircuitBreakerPolicy fields in evaluateRevertPersistenceSeam are causally sensitive",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x298_0004,
          runs: 30,
          gen: (t) => ({
            slot0: 1_000 + t.int(0, 500),
            ts0: 1_780_000_000_000 + t.int(0, 50_000),
          }),
          prop: ({ slot0, ts0 }) =>
            Effect.sync(() => {
              const basePolicy = {
                maxDrawdownBps: 1500,
                breachComparison: "gte",
                guardedActions: ["fillOrder", "openPosition", "withdraw"],
                additionalThresholds: [
                  {
                    metric: "netDeltaExposure",
                    maxValue: "10000",
                    comparison: "gte",
                  },
                ],
                allowAuthorizedReset: true,
                resetAuthorities: ["RiskCouncil"],
                resetCooldownSlots: 10,
                resetCooldownMs: 60_000,
                allowPeakRebaseOnReset: true,
              } satisfies Record<string, S.Json>;

              const healthyPre = {
                halted: false,
                tripCount: 0,
                peakEquity: "10000",
                currentEquity: "10000",
                metrics: { netDeltaExposure: "1000" },
              } satisfies Record<string, S.Json>;

              const drawdownPost = {
                halted: false,
                tripCount: 0,
                peakEquity: "10000",
                currentEquity: "8800",
                metrics: { netDeltaExposure: "5000" },
              } satisfies Record<string, S.Json>;

              const normalTrace: S.Json = {
                schemaVersion: C.REVERT_PERSISTENCE_SCHEMA_VERSION,
                seamId: "cb-normal",
                initialState: healthyPre,
                steps: [
                  {
                    txId: "tx-fill",
                    slot: slot0,
                    timestampMs: ts0,
                    actor: "Trader",
                    kind: "fillOrder",
                    txOutcome: "committed",
                    actionExecuted: true,
                    attemptedTrip: false,
                    breachObserved: false,
                    evaluatedEquity: "8800",
                    evaluatedMetrics: { netDeltaExposure: "5000" },
                    preState: healthyPre,
                    postState: drawdownPost,
                  },
                ],
              };

              const boundaryPost = {
                halted: false,
                tripCount: 0,
                peakEquity: "10000",
                currentEquity: "8500",
                metrics: { netDeltaExposure: "1000" },
              } satisfies Record<string, S.Json>;

              const boundaryTrace: S.Json = {
                schemaVersion: C.REVERT_PERSISTENCE_SCHEMA_VERSION,
                seamId: "cb-boundary",
                initialState: healthyPre,
                steps: [
                  {
                    txId: "tx-boundary",
                    slot: slot0,
                    timestampMs: ts0,
                    actor: "Trader",
                    kind: "fillOrder",
                    txOutcome: "committed",
                    actionExecuted: true,
                    attemptedTrip: false,
                    breachObserved: false,
                    evaluatedEquity: "8500",
                    evaluatedMetrics: { netDeltaExposure: "1000" },
                    preState: healthyPre,
                    postState: boundaryPost,
                  },
                ],
              };

              const trippedState = {
                halted: true,
                tripCount: 1,
                peakEquity: "10000",
                currentEquity: "8000",
                trippedAtSlot: slot0,
                trippedAtTimestampMs: ts0,
                tripReason: "drawdown-breach",
                metrics: { netDeltaExposure: "1000" },
              } satisfies Record<string, S.Json>;

              const tripStep = {
                txId: "tx-trip",
                slot: slot0,
                timestampMs: ts0,
                actor: "Keeper",
                kind: "tripBreaker",
                txOutcome: "committed-trip",
                actionExecuted: false,
                attemptedTrip: true,
                breachObserved: true,
                evaluatedEquity: "8000",
                evaluatedMetrics: { netDeltaExposure: "1000" },
                preState: healthyPre,
                postState: trippedState,
              } satisfies Record<string, S.Json>;

              const haltedSettleTrace: S.Json = {
                schemaVersion: C.REVERT_PERSISTENCE_SCHEMA_VERSION,
                seamId: "cb-guarded",
                initialState: healthyPre,
                steps: [
                  tripStep,
                  {
                    txId: "tx-settle-while-halted",
                    slot: slot0 + 1,
                    timestampMs: ts0 + 1_000,
                    actor: "Keeper",
                    kind: "settle",
                    txOutcome: "committed",
                    actionExecuted: true,
                    attemptedTrip: false,
                    breachObserved: false,
                    evaluatedEquity: "8000",
                    evaluatedMetrics: { netDeltaExposure: "1000" },
                    preState: trippedState,
                    postState: trippedState,
                  },
                ],
              };

              const resetPostRebased = {
                halted: false,
                tripCount: 1,
                peakEquity: "8000",
                currentEquity: "8000",
                metrics: { netDeltaExposure: "1000" },
              } satisfies Record<string, S.Json>;

              const resetTrace: S.Json = {
                schemaVersion: C.REVERT_PERSISTENCE_SCHEMA_VERSION,
                seamId: "cb-reset",
                initialState: healthyPre,
                steps: [
                  tripStep,
                  {
                    txId: "tx-reset",
                    slot: slot0 + 20,
                    timestampMs: ts0 + 100_000,
                    actor: "RiskCouncil",
                    kind: "resetBreaker",
                    txOutcome: "committed",
                    actionExecuted: false,
                    attemptedTrip: false,
                    breachObserved: false,
                    evaluatedEquity: "8000",
                    evaluatedMetrics: { netDeltaExposure: "1000" },
                    rebasePeakEquity: true,
                    preState: trippedState,
                    postState: resetPostRebased,
                  },
                ],
              };

              const req: C.PolicySensitivityInput = {
                declaredFields: [
                  "additionalThresholds",
                  "allowAuthorizedReset",
                  "allowPeakRebaseOnReset",
                  "breachComparison",
                  "guardedActions",
                  "maxDrawdownBps",
                  "resetAuthorities",
                  "resetCooldownMs",
                  "resetCooldownSlots",
                ],
                perturbations: [
                  {
                    id: "p-maxDrawdownBps",
                    field: "maxDrawdownBps",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, maxDrawdownBps: 1000 },
                    input: normalTrace,
                  },
                  {
                    id: "p-breachComparison",
                    field: "breachComparison",
                    basePolicy,
                    perturbedPolicy: { ...basePolicy, breachComparison: "gt" },
                    input: boundaryTrace,
                  },
                  {
                    id: "p-guardedActions",
                    field: "guardedActions",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      guardedActions: [
                        "fillOrder",
                        "openPosition",
                        "withdraw",
                        "settle",
                      ],
                    },
                    input: haltedSettleTrace,
                  },
                  {
                    id: "p-additionalThresholds",
                    field: "additionalThresholds",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      additionalThresholds: [
                        {
                          metric: "netDeltaExposure",
                          maxValue: "4000",
                          comparison: "gte",
                        },
                      ],
                    },
                    input: normalTrace,
                  },
                  {
                    id: "p-allowAuthorizedReset",
                    field: "allowAuthorizedReset",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      allowAuthorizedReset: false,
                    },
                    input: resetTrace,
                  },
                  {
                    id: "p-resetAuthorities",
                    field: "resetAuthorities",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      resetAuthorities: ["OtherCouncil"],
                    },
                    input: resetTrace,
                  },
                  {
                    id: "p-resetCooldownSlots",
                    field: "resetCooldownSlots",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      resetCooldownSlots: 30,
                    },
                    input: resetTrace,
                  },
                  {
                    id: "p-resetCooldownMs",
                    field: "resetCooldownMs",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      resetCooldownMs: 150_000,
                    },
                    input: resetTrace,
                  },
                  {
                    id: "p-allowPeakRebaseOnReset",
                    field: "allowPeakRebaseOnReset",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      allowPeakRebaseOnReset: false,
                    },
                    input: resetTrace,
                  },
                ],
                evaluator: revertPersistenceEvaluator,
              };

              assertAllSensitive(req);
              assertDeadFieldRejected(req, "deadBreakerFlag", false, true);
              assertShadowKnobsRejected(req);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 30);
      }),
    30_000
  );
};
