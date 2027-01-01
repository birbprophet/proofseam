import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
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

const UTC_DAY_MS = 86_400_000;
const BASE_MIDNIGHT_MS = 1_780_272_000_000;

const conservationOutflowEvaluator: C.PolicySensitivityEvaluator = (
  policy,
  input
) => {
  if (!isJsonRecord(input))
    return { status: "reject", diagnosticCode: "invalid-input" };
  const decoded = S.decodeUnknownResult(C.ConservationOutflowInput)(
    mergeRecord(input, { policy }),
    { onExcessProperty: "error" }
  );
  if (Result.isFailure(decoded))
    return { status: "reject", diagnosticCode: "invalid-schema" };
  const verdict = C.evaluateConservationOutflow(decoded.success);
  return verdict.accepted
    ? { status: "accept", diagnosticCode: "accepted" }
    : {
        status: "reject",
        diagnosticCode: verdict.findings[0]?.code ?? "refused",
      };
};

const makeClaimTrace = (params: {
  readonly baseSlot: number;
  readonly baseTs: number;
  readonly claims: ReadonlyArray<{
    readonly slotOffset: number;
    readonly tsOffset: number;
    readonly actor: string;
    readonly amount: bigint;
    readonly sponsorCost?: bigint | undefined;
  }>;
}): S.Json => {
  let vault = 10_000_000n;
  let trackedVault = 10_000_000n;
  let owed = 5_000_000n;
  let sponsorVault = 1_000_000n;
  const stateJson = (): Record<string, S.Json> => ({
    vault: vault.toString(),
    trackedVault: trackedVault.toString(),
    hardReserve: "0",
    owed: owed.toString(),
    fees: "0",
    peakPayout: "0",
    cuts: "0",
    totalStakes: "0",
    sponsorVault: sponsorVault.toString(),
  });
  const initialState = stateJson();
  const transitions: Array<S.Json> = [];
  for (const c of params.claims) {
    vault -= c.amount;
    trackedVault -= c.amount;
    owed -= c.amount;
    const sponsorCost = c.sponsorCost ?? 0n;
    sponsorVault -= sponsorCost;
    transitions.push({
      kind: "claim",
      slot: params.baseSlot + c.slotOffset,
      timestampMs: params.baseTs + c.tsOffset,
      actor: c.actor,
      outflow: c.amount.toString(),
      expectedOutflow: c.amount.toString(),
      ...(sponsorCost > 0n ? { sponsorOutflow: sponsorCost.toString() } : {}),
      after: stateJson(),
    });
  }
  return {
    schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
    initialState,
    transitions,
  };
};

export const registerConservationOutflow = (): void => {
  it.effect(
    "proves all 15 OutflowCapPolicy fields in evaluateConservationOutflow are causally sensitive",
    () =>
      Effect.gen(function* () {
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x298_0006,
          runs: 25,
          gen: (t) => ({
            baseSlot: 50_000 + t.int(0, 500),
            dayOffset: t.int(1_000, 10_000),
          }),
          prop: ({ baseSlot, dayOffset }) =>
            Effect.sync(() => {
              const baseTs = BASE_MIDNIGHT_MS + dayOffset;
              const basePolicy = {
                rollingWindowMs: UTC_DAY_MS,
                perWalletSlotOutflowCap: "400000",
                globalSlotOutflowCap: "600000",
                perWalletSlotOpCap: 2,
                globalSlotOpCap: 3,
                perWalletRollingOutflowCap: "500000",
                globalRollingOutflowCap: "800000",
                perWalletRollingOpCap: 3,
                globalRollingOpCap: 4,
                perWalletUtcDayOutflowCap: "500000",
                globalUtcDayOutflowCap: "800000",
                sponsorPerWalletSlotCap: "10000",
                sponsorGlobalSlotCap: "20000",
                sponsorPerWalletRollingCap: "25000",
                sponsorGlobalRollingCap: "50000",
              } satisfies Record<string, S.Json>;

              const singleClaimTrace = makeClaimTrace({
                baseSlot,
                baseTs,
                claims: [
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletA",
                    amount: 100_000n,
                    sponsorCost: 5_000n,
                  },
                ],
              });

              const sameSlotTwoWalletAClaims = makeClaimTrace({
                baseSlot,
                baseTs,
                claims: [
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletA",
                    amount: 100_000n,
                  },
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletA",
                    amount: 100_000n,
                  },
                ],
              });

              const sameSlotTwoWalletsClaims = makeClaimTrace({
                baseSlot,
                baseTs,
                claims: [
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletA",
                    amount: 100_000n,
                  },
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletB",
                    amount: 100_000n,
                  },
                ],
              });

              const multiSlotWalletAClaims = makeClaimTrace({
                baseSlot,
                baseTs,
                claims: [
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletA",
                    amount: 150_000n,
                  },
                  {
                    slotOffset: 5,
                    tsOffset: 60_000,
                    actor: "WalletA",
                    amount: 150_000n,
                  },
                ],
              });

              const multiSlotTwoWalletsClaims = makeClaimTrace({
                baseSlot,
                baseTs,
                claims: [
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletA",
                    amount: 150_000n,
                  },
                  {
                    slotOffset: 5,
                    tsOffset: 60_000,
                    actor: "WalletB",
                    amount: 150_000n,
                  },
                ],
              });

              const wideRollingClaims = makeClaimTrace({
                baseSlot,
                baseTs,
                claims: [
                  {
                    slotOffset: 0,
                    tsOffset: 0,
                    actor: "WalletA",
                    amount: 300_000n,
                  },
                  {
                    slotOffset: 1_000,
                    tsOffset: Math.floor(UTC_DAY_MS * 1.5),
                    actor: "WalletA",
                    amount: 300_000n,
                  },
                ],
              });

              const req: C.PolicySensitivityInput = {
                declaredFields: [
                  "globalRollingOpCap",
                  "globalRollingOutflowCap",
                  "globalSlotOpCap",
                  "globalSlotOutflowCap",
                  "globalUtcDayOutflowCap",
                  "perWalletRollingOpCap",
                  "perWalletRollingOutflowCap",
                  "perWalletSlotOpCap",
                  "perWalletSlotOutflowCap",
                  "perWalletUtcDayOutflowCap",
                  "rollingWindowMs",
                  "sponsorGlobalRollingCap",
                  "sponsorGlobalSlotCap",
                  "sponsorPerWalletRollingCap",
                  "sponsorPerWalletSlotCap",
                ],
                perturbations: [
                  {
                    id: "p-rollingWindowMs",
                    field: "rollingWindowMs",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      rollingWindowMs: UTC_DAY_MS * 2,
                    },
                    input: wideRollingClaims,
                  },
                  {
                    id: "p-perWalletSlotOutflowCap",
                    field: "perWalletSlotOutflowCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      perWalletSlotOutflowCap: "50000",
                    },
                    input: singleClaimTrace,
                  },
                  {
                    id: "p-globalSlotOutflowCap",
                    field: "globalSlotOutflowCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      globalSlotOutflowCap: "50000",
                    },
                    input: singleClaimTrace,
                  },
                  {
                    id: "p-perWalletSlotOpCap",
                    field: "perWalletSlotOpCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      perWalletSlotOpCap: 1,
                    },
                    input: sameSlotTwoWalletAClaims,
                  },
                  {
                    id: "p-globalSlotOpCap",
                    field: "globalSlotOpCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      globalSlotOpCap: 1,
                    },
                    input: sameSlotTwoWalletsClaims,
                  },
                  {
                    id: "p-perWalletRollingOutflowCap",
                    field: "perWalletRollingOutflowCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      perWalletRollingOutflowCap: "200000",
                    },
                    input: multiSlotWalletAClaims,
                  },
                  {
                    id: "p-globalRollingOutflowCap",
                    field: "globalRollingOutflowCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      globalRollingOutflowCap: "200000",
                    },
                    input: multiSlotTwoWalletsClaims,
                  },
                  {
                    id: "p-perWalletRollingOpCap",
                    field: "perWalletRollingOpCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      perWalletRollingOpCap: 1,
                    },
                    input: multiSlotWalletAClaims,
                  },
                  {
                    id: "p-globalRollingOpCap",
                    field: "globalRollingOpCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      globalRollingOpCap: 1,
                    },
                    input: multiSlotTwoWalletsClaims,
                  },
                  {
                    id: "p-perWalletUtcDayOutflowCap",
                    field: "perWalletUtcDayOutflowCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      perWalletUtcDayOutflowCap: "50000",
                    },
                    input: singleClaimTrace,
                  },
                  {
                    id: "p-globalUtcDayOutflowCap",
                    field: "globalUtcDayOutflowCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      globalUtcDayOutflowCap: "50000",
                    },
                    input: singleClaimTrace,
                  },
                  {
                    id: "p-sponsorPerWalletSlotCap",
                    field: "sponsorPerWalletSlotCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      sponsorPerWalletSlotCap: "2000",
                    },
                    input: singleClaimTrace,
                  },
                  {
                    id: "p-sponsorGlobalSlotCap",
                    field: "sponsorGlobalSlotCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      sponsorGlobalSlotCap: "2000",
                    },
                    input: singleClaimTrace,
                  },
                  {
                    id: "p-sponsorPerWalletRollingCap",
                    field: "sponsorPerWalletRollingCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      sponsorPerWalletRollingCap: "2000",
                    },
                    input: singleClaimTrace,
                  },
                  {
                    id: "p-sponsorGlobalRollingCap",
                    field: "sponsorGlobalRollingCap",
                    basePolicy,
                    perturbedPolicy: {
                      ...basePolicy,
                      sponsorGlobalRollingCap: "2000",
                    },
                    input: singleClaimTrace,
                  },
                ],
                evaluator: conservationOutflowEvaluator,
              };

              assertAllSensitive(req, {
                globalRollingOpCap: "global-rolling-op-cap-exceeded",
                globalRollingOutflowCap: "global-rolling-outflow-exceeded",
                globalSlotOpCap: "global-slot-op-cap-exceeded",
                globalSlotOutflowCap: "global-slot-outflow-exceeded",
                globalUtcDayOutflowCap: "global-utc-day-outflow-exceeded",
                perWalletRollingOpCap: "per-wallet-rolling-op-cap-exceeded",
                perWalletRollingOutflowCap:
                  "per-wallet-rolling-outflow-exceeded",
                perWalletSlotOpCap: "per-wallet-slot-op-cap-exceeded",
                perWalletSlotOutflowCap: "per-wallet-slot-outflow-exceeded",
                perWalletUtcDayOutflowCap:
                  "per-wallet-utc-day-outflow-exceeded",
                rollingWindowMs: "per-wallet-rolling-outflow-exceeded",
                sponsorGlobalRollingCap: "sponsor-outflow-cap-exceeded",
                sponsorGlobalSlotCap: "sponsor-outflow-cap-exceeded",
                sponsorPerWalletRollingCap: "sponsor-outflow-cap-exceeded",
                sponsorPerWalletSlotCap: "sponsor-outflow-cap-exceeded",
              });
              assertDeadFieldRejected(req, "deadOutflowCap", "100", "200");
              assertShadowKnobsRejected(req);
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 25);
      }),
    30_000
  );
};
