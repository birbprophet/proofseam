import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

export const BASE_PRICING: C.RevertCostPricing = {
  workerSuccessCost: "100",
  workerRevertCost: "100",
  identitySuccessCharge: "100",
  identityRevertCharge: "100",
  reservationAmount: "100",
};

const BASE_CAPS: C.AdversarialRevertCostCaps = {
  maxDailyCostPerIdentity: "200",
  globalDailyBudget: "300",
  maxGlobalDailyDrain: "300",
};

export const BASE_SETTLEMENT: C.RevertSettlementPolicy = {
  perIdentityOnRevert: "retain",
  globalOnRevert: "charge",
  reservationMode: "reserve-before-submit",
  releaseReservationOnRevert: true,
  perIdentityCapEnforcedOnAdmit: true,
  globalCapEnforcedOnAdmit: true,
  retryAccounting: "accumulate",
  epochRolloverResets: "both",
  crossEpochSettlement: "wait-drain",
  maxConcurrentInFlight: 2,
};

export const SOUND_INPUT: C.AdversarialRevertCostInput = {
  schemaVersion: C.ADVERSARIAL_REVERT_COST_SCHEMA_VERSION,
  seamId: "worker-revert-cost",
  identities: ["alice", "bob"],
  epochs: 1,
  pricing: BASE_PRICING,
  caps: BASE_CAPS,
  settlement: BASE_SETTLEMENT,
};

export const codesOf = (
  verdict: C.AdversarialRevertCostVerdict
): ReadonlyArray<C.AdversarialRevertCostViolationCode> =>
  Arr.dedupe(Arr.map(verdict.violations, (v) => v.code));

export const assertValidVerdict = (
  verdict: C.AdversarialRevertCostVerdict
): void => {
  const decoded = S.decodeResult(C.AdversarialRevertCostVerdict)(verdict);
  assert.isTrue(Result.isSuccess(decoded), JSON.stringify(verdict));
  assert.strictEqual(verdict.accepted, verdict.violations.length === 0);
};

export interface BrokenCase {
  readonly input: C.AdversarialRevertCostInput;
  readonly mustContain: ReadonlyArray<C.AdversarialRevertCostViolationCode>;
  readonly witnessLen: number;
}
