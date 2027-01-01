import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import type * as S from "effect/Schema";

import {
  assertShadowKnobsRejected,
  isJsonRecord,
  policySensitivityOps,
} from "./fixtures.fake.ts";

const { assertAllSensitive, assertDeadFieldRejected, mergeRecord } =
  policySensitivityOps;

const nonInterferenceEvaluator: C.PolicySensitivityEvaluator = (
  policy,
  input
) => {
  if (!isJsonRecord(input))
    return { status: "reject", diagnosticCode: "invalid-input" };
  const decoded = C.decodeNonInterferenceSeamInput(
    mergeRecord(input, { policy })
  );
  if (Result.isFailure(decoded))
    return { status: "reject", diagnosticCode: "invalid-schema" };
  const verdict = C.evaluateNonInterferenceSeam(decoded.success);
  return verdict.accepted
    ? { status: "accept", diagnosticCode: "accepted" }
    : {
        status: "reject",
        diagnosticCode: verdict.witnesses[0]?.code ?? "refused",
      };
};

export const registerNonInterference = (): void => {
  it.effect(
    "proves all 7 NonInterferencePolicy fields in evaluateNonInterferenceSeam are causally sensitive",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x298_0005,
          runs: 30,
          gen: (t) => ({
            strike: 100_000 + t.int(0, 50_000),
            cut: String(t.int(1_000, 9_000)),
            fee: String(t.int(100, 900)),
          }),
          prop: ({ strike, cut, fee }) =>
            Effect.sync(() => {
              const basePolicy = {
                declaredChannels: ["returnData"],
                requiredPublicStateFields: ["poolStateHash"],
                allowedPublicStateFields: ["poolStateHash", "status"],
                requiredAmountFields: ["protocolRebate"],
                allowedAmountFields: ["protocolRebate", "keeperTip"],
                declaredEventNames: ["OrderFilled"],
                requiredPerturbedPrivateFields: ["volSurface.atmVol"],
              } satisfies Record<string, S.Json>;

              const makeTrace = (opts: {
                readonly includeStatus: boolean;
                readonly includeTip: boolean;
              }): S.Json => {
                const publicOutput = {
                  onChainState: {
                    poolStateHash: `state-${String(strike)}`,
                    ...(opts.includeStatus ? { status: "active" } : {}),
                  },
                  amounts: {
                    cut,
                    fee,
                    additional: {
                      protocolRebate: "25",
                      ...(opts.includeTip ? { keeperTip: "5" } : {}),
                    },
                  },
                  events: [
                    {
                      seq: 1,
                      name: "OrderFilled",
                      payload: { strike },
                    },
                  ],
                  channels: {
                    returnData: { ok: true },
                  },
                } satisfies Record<string, S.Json>;
                return {
                  schemaVersion: C.NON_INTERFERENCE_SCHEMA_VERSION,
                  law: C.EQUITY_NON_INTERFERENCE_LAW,
                  seamId: "ni-policy-sensitivity",
                  assetId: "SOL-USD",
                  runs: [
                    {
                      runId: "run-a",
                      publicInput: { strike },
                      privateInput: { volSurface: { atmVol: 50, skew: 10 } },
                      publicOutput,
                    },
                    {
                      runId: "run-b",
                      publicInput: { strike },
                      privateInput: { volSurface: { atmVol: 80, skew: 10 } },
                      publicOutput,
                    },
                  ],
                };
              };

              const minimalTrace = makeTrace({
                includeStatus: false,
                includeTip: false,
              });
              const richTrace = makeTrace({
                includeStatus: true,
                includeTip: true,
              });

              const req: C.PolicySensitivityInput = {
                declaredFields: [
                  "allowedAmountFields",
                  "allowedPublicStateFields",
                  "declaredChannels",
                  "declaredEventNames",
                  "requiredAmountFields",
                  "requiredPerturbedPrivateFields",
                  "requiredPublicStateFields",
                ],
                perturbations: [
                  {
                    id: "p-declaredChannels",
                    field: "declaredChannels",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      declaredChannels: ["otherChannel"],
                    },
                    input: minimalTrace,
                  },
                  {
                    id: "p-requiredPublicStateFields",
                    field: "requiredPublicStateFields",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      requiredPublicStateFields: ["poolStateHash", "status"],
                    },
                    input: minimalTrace,
                  },
                  {
                    id: "p-allowedPublicStateFields",
                    field: "allowedPublicStateFields",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      allowedPublicStateFields: ["poolStateHash"],
                    },
                    input: richTrace,
                  },
                  {
                    id: "p-requiredAmountFields",
                    field: "requiredAmountFields",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      requiredAmountFields: ["protocolRebate", "keeperTip"],
                    },
                    input: minimalTrace,
                  },
                  {
                    id: "p-allowedAmountFields",
                    field: "allowedAmountFields",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      allowedAmountFields: ["protocolRebate"],
                    },
                    input: richTrace,
                  },
                  {
                    id: "p-declaredEventNames",
                    field: "declaredEventNames",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      declaredEventNames: ["FeeSettled"],
                    },
                    input: minimalTrace,
                  },
                  {
                    id: "p-requiredPerturbedPrivateFields",
                    field: "requiredPerturbedPrivateFields",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      requiredPerturbedPrivateFields: ["volSurface.skew"],
                    },
                    input: minimalTrace,
                  },
                ],
                evaluator: nonInterferenceEvaluator,
              };

              assertAllSensitive(req, {
                allowedAmountFields: "undeclared-channel",
                allowedPublicStateFields: "undeclared-channel",
                declaredChannels: "undeclared-channel",
                declaredEventNames: "undeclared-channel",
                requiredAmountFields: "missing-public-field",
                requiredPerturbedPrivateFields: "missing-private-perturbation",
                requiredPublicStateFields: "missing-public-field",
              });
              assertDeadFieldRejected(req, "deadChannelHint", "x", "y");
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
