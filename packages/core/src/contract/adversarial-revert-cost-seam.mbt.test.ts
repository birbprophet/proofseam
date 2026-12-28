import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const BASE_PRICING: C.RevertCostPricing = {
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

const BASE_SETTLEMENT: C.RevertSettlementPolicy = {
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

const SOUND_INPUT: C.AdversarialRevertCostInput = {
  schemaVersion: C.ADVERSARIAL_REVERT_COST_SCHEMA_VERSION,
  seamId: "worker-revert-cost",
  identities: ["alice", "bob"],
  epochs: 1,
  pricing: BASE_PRICING,
  caps: BASE_CAPS,
  settlement: BASE_SETTLEMENT,
};

const codesOf = (
  verdict: C.AdversarialRevertCostVerdict
): ReadonlyArray<C.AdversarialRevertCostViolationCode> =>
  Arr.dedupe(Arr.map(verdict.violations, (v) => v.code));

const assertValidVerdict = (verdict: C.AdversarialRevertCostVerdict): void => {
  const decoded = S.decodeResult(C.AdversarialRevertCostVerdict)(verdict);
  assert.isTrue(Result.isSuccess(decoded), JSON.stringify(verdict));
  assert.strictEqual(verdict.accepted, verdict.violations.length === 0);
};

it.effect(
  "accepts sound revert-cost accounting under 100% revert and mixed schedules",
  () =>
    Effect.gen(function* () {
      const variants = {
        basicTwoIdentities: SOUND_INPUT,
        singleIdentity: {
          ...SOUND_INPUT,
          identities: ["alice"],
          caps: {
            maxDailyCostPerIdentity: "200",
            globalDailyBudget: "200",
            maxGlobalDailyDrain: "200",
          },
        },
        multiEpochWaitDrain: {
          ...SOUND_INPUT,
          epochs: 2,
          caps: {
            maxDailyCostPerIdentity: "100",
            globalDailyBudget: "200",
            maxGlobalDailyDrain: "200",
          },
          settlement: {
            ...BASE_SETTLEMENT,
            maxConcurrentInFlight: 1,
            crossEpochSettlement: "wait-drain",
          },
        },
        multiEpochChargeCurrent: {
          ...SOUND_INPUT,
          epochs: 2,
          identities: ["alice"],
          caps: {
            maxDailyCostPerIdentity: "100",
            globalDailyBudget: "100",
            maxGlobalDailyDrain: "100",
          },
          settlement: {
            ...BASE_SETTLEMENT,
            maxConcurrentInFlight: 1,
            crossEpochSettlement: "charge-current",
          },
        },
        singleInFlightDebitOnSettle: {
          ...SOUND_INPUT,
          identities: ["alice"],
          caps: {
            maxDailyCostPerIdentity: "200",
            globalDailyBudget: "200",
            maxGlobalDailyDrain: "200",
          },
          settlement: {
            ...BASE_SETTLEMENT,
            reservationMode: "debit-on-settle",
            maxConcurrentInFlight: 1,
          },
        },
        conservativeLeakedReservation: {
          ...SOUND_INPUT,
          identities: ["alice"],
          caps: {
            maxDailyCostPerIdentity: "200",
            globalDailyBudget: "200",
            maxGlobalDailyDrain: "200",
          },
          settlement: {
            ...BASE_SETTLEMENT,
            releaseReservationOnRevert: false,
          },
        },
        bigIntU128Precision: {
          ...SOUND_INPUT,
          identities: ["alice", "bob"],
          pricing: {
            workerSuccessCost: "1000000000000000000000000000000",
            workerRevertCost: "1000000000000000000000000000000",
            identitySuccessCharge: "1000000000000000000000000000000",
            identityRevertCharge: "1000000000000000000000000000000",
            reservationAmount: "1000000000000000000000000000000",
          },
          caps: {
            maxDailyCostPerIdentity: "2000000000000000000000000000000",
            globalDailyBudget: "3000000000000000000000000000000",
            maxGlobalDailyDrain: "3000000000000000000000000000000",
          },
        },
        explicitSafeSchedule: {
          ...SOUND_INPUT,
          schedules: [
            {
              id: "safe-interleave",
              events: [
                { action: "admit", identity: "alice" },
                { action: "settle", identity: "alice", ok: false },
                { action: "admit", identity: "bob" },
                { action: "settle", identity: "bob", ok: true },
                { action: "retry", identity: "alice" },
                { action: "settle", identity: "alice", ok: false },
                { action: "admit", identity: "alice" },
              ],
            },
          ],
        },
        boundedPerIdentityConcurrent: {
          ...SOUND_INPUT,
          settlement: {
            ...BASE_SETTLEMENT,
            maxConcurrentInFlight: 2,
            maxConcurrentPerIdentity: 1,
          },
        },
        zeroCostRevertRetain: {
          ...SOUND_INPUT,
          identities: ["alice"],
          pricing: {
            workerSuccessCost: "100",
            workerRevertCost: "0",
            identitySuccessCharge: "100",
            identityRevertCharge: "0",
            reservationAmount: "100",
          },
          caps: {
            maxDailyCostPerIdentity: "200",
            globalDailyBudget: "200",
            maxGlobalDailyDrain: "200",
          },
          settlement: {
            ...BASE_SETTLEMENT,
            perIdentityOnRevert: "retain",
            globalOnRevert: "charge",
            retryAccounting: "accumulate",
            maxConcurrentInFlight: 1,
          },
        },
        debitOnSettleAsymmetricSafe: {
          ...SOUND_INPUT,
          identities: ["alice"],
          pricing: {
            workerSuccessCost: "200",
            workerRevertCost: "100",
            identitySuccessCharge: "200",
            identityRevertCharge: "100",
            reservationAmount: "0",
          },
          caps: {
            maxDailyCostPerIdentity: "150",
            globalDailyBudget: "500",
            maxGlobalDailyDrain: "500",
          },
          settlement: {
            ...BASE_SETTLEMENT,
            reservationMode: "debit-on-settle",
            maxConcurrentInFlight: 1,
          },
        },
      } satisfies Readonly<Record<string, C.AdversarialRevertCostInput>>;

      const verdict = yield* exhaustive({
        axes: {
          name: Rec.keys(variants),
        },
        prop: ({ name }) =>
          Effect.sync(() => {
            const input = variants[name];
            assert.isDefined(input);
            const res = C.evaluateAdversarialRevertCostSeam(input);
            assertValidVerdict(res);
            assert.isTrue(res.accepted, `${name}: ${JSON.stringify(res)}`);
            assert.isNull(res.shortestCounterexample, name);
            assert.isFalse(res.counterexampleTruncated, name);
            assert.includeMembers(
              [...res.checkedSchedules],
              ["adversary-100pct-revert", "adversary-mixed-fault"]
            );
            assert.isTrue(
              BigInt(res.totals.maxObservedIdentityCost) <=
                BigInt(input.caps.maxDailyCostPerIdentity),
              name
            );
            assert.isTrue(
              BigInt(res.totals.maxObservedGlobalDrain) <=
                BigInt(input.caps.globalDailyBudget),
              name
            );
            assert.isTrue(
              BigInt(res.totals.maxObservedGlobalDrain) <=
                BigInt(input.caps.maxGlobalDailyDrain),
              name
            );
            assert.isAtMost(
              res.totals.maxObservedInFlight,
              input.settlement.maxConcurrentInFlight,
              name
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "rejects broken revert rollback, undercharging, concurrency, retry, rollover, mixed, and sybil drains with replayable shortest witnesses",
  () =>
    Effect.gen(function* () {
      const cases = {
        revertCapResetToZero: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              perIdentityOnRevert: "reset-to-zero",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: [
            "per-identity-revert-cap-reset",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 4,
        },
        revertRefund: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              perIdentityOnRevert: "refund",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: [
            "per-identity-revert-refund",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 4,
        },
        unchargedRevertZero: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              ...BASE_PRICING,
              identityRevertCharge: "0",
            },
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: [
            "per-identity-revert-undercharged",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 4,
        },
        partialUnderchargeRevert: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              ...BASE_PRICING,
              identityRevertCharge: "50",
            },
            caps: {
              maxDailyCostPerIdentity: "150",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: [
            "per-identity-revert-undercharged",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 4,
        },
        globalRefundOnRevert: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            caps: {
              maxDailyCostPerIdentity: "500",
              globalDailyBudget: "100",
              maxGlobalDailyDrain: "100",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              globalOnRevert: "refund",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: [
            "global-revert-undercharged",
            "global-daily-budget-exceeded",
          ],
          witnessLen: 4,
        },
        globalIgnoreOnRevert: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            caps: {
              maxDailyCostPerIdentity: "500",
              globalDailyBudget: "100",
              maxGlobalDailyDrain: "100",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              globalOnRevert: "ignore",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: [
            "global-revert-undercharged",
            "global-daily-budget-exceeded",
          ],
          witnessLen: 4,
        },
        debitOnSettleConcurrentBypass: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              reservationMode: "debit-on-settle",
              maxConcurrentInFlight: 2,
            },
          },
          mustContain: [
            "unbounded-concurrent-reservations",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 4,
        },
        underReservedInFlight: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              ...BASE_PRICING,
              reservationAmount: "50",
            },
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              reservationMode: "reserve-before-submit",
              maxConcurrentInFlight: 2,
            },
          },
          mustContain: [
            "unbounded-concurrent-reservations",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 4,
        },
        noReservationMode: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              reservationMode: "none",
              maxConcurrentInFlight: 2,
            },
          },
          mustContain: [
            "unbounded-concurrent-reservations",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 4,
        },
        perIdentityAdmitCapBypass: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              perIdentityCapEnforcedOnAdmit: false,
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: ["admit-cap-bypass", "per-identity-daily-cost-exceeded"],
          witnessLen: 4,
        },
        globalAdmitCapBypass: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            caps: {
              maxDailyCostPerIdentity: "500",
              globalDailyBudget: "100",
              maxGlobalDailyDrain: "100",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              globalCapEnforcedOnAdmit: false,
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: ["admit-cap-bypass", "global-daily-budget-exceeded"],
          witnessLen: 4,
        },
        retryResetAccountingLoss: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              retryAccounting: "reset-on-retry",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: [
            "retry-accounting-loss",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 4,
        },
        retryDropDebitLoss: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              retryAccounting: "drop-debit",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: [
            "retry-accounting-loss",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 4,
        },
        epochRolloverPerIdentityOnly: {
          input: {
            ...SOUND_INPUT,
            epochs: 2,
            identities: ["alice"],
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "100",
              maxGlobalDailyDrain: "100",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              epochRolloverResets: "per-identity-only",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: ["epoch-rollover-accounting-leak"],
          witnessLen: 0,
        },
        epochRolloverGlobalOnly: {
          input: {
            ...SOUND_INPUT,
            epochs: 2,
            identities: ["alice"],
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "100",
              maxGlobalDailyDrain: "100",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              epochRolloverResets: "global-only",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: ["epoch-rollover-accounting-leak"],
          witnessLen: 0,
        },
        epochRolloverNone: {
          input: {
            ...SOUND_INPUT,
            epochs: 2,
            identities: ["alice"],
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "100",
              maxGlobalDailyDrain: "100",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              epochRolloverResets: "none",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: ["epoch-rollover-accounting-leak"],
          witnessLen: 0,
        },
        crossEpochDropStale: {
          input: {
            ...SOUND_INPUT,
            epochs: 2,
            identities: ["alice"],
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              crossEpochSettlement: "drop-stale",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: [
            "cross-epoch-accounting-leak",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 5,
        },
        mixedOnlySuccessUndercharge: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              workerSuccessCost: "200",
              workerRevertCost: "100",
              identitySuccessCharge: "100",
              identityRevertCharge: "100",
              reservationAmount: "100",
            },
            caps: {
              maxDailyCostPerIdentity: "200",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: ["per-identity-daily-cost-exceeded"],
          witnessLen: 4,
        },
        sybilGlobalDrainCapExceeded: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice", "bob"],
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "300",
              maxGlobalDailyDrain: "150",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: ["global-drain-cap-exceeded"],
          witnessLen: 4,
        },
        underchargedWithinTightGlobalCap: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              ...BASE_PRICING,
              identityRevertCharge: "0",
            },
            caps: {
              maxDailyCostPerIdentity: "500",
              globalDailyBudget: "100",
              maxGlobalDailyDrain: "100",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: ["per-identity-revert-undercharged"],
          witnessLen: 0,
        },
        zeroCostRevertResetToZero: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              workerSuccessCost: "100",
              workerRevertCost: "0",
              identitySuccessCharge: "100",
              identityRevertCharge: "0",
              reservationAmount: "100",
            },
            caps: {
              maxDailyCostPerIdentity: "200",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              perIdentityOnRevert: "reset-to-zero",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: [
            "per-identity-revert-cap-reset",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 8,
        },
        zeroCostRevertResetToZeroTightCap: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              workerSuccessCost: "100",
              workerRevertCost: "0",
              identitySuccessCharge: "100",
              identityRevertCharge: "0",
              reservationAmount: "100",
            },
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              perIdentityOnRevert: "reset-to-zero",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: ["per-identity-revert-cap-reset"],
          witnessLen: 0,
        },
        zeroCostRevertRefund: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              workerSuccessCost: "100",
              workerRevertCost: "0",
              identitySuccessCharge: "100",
              identityRevertCharge: "100",
              reservationAmount: "100",
            },
            caps: {
              maxDailyCostPerIdentity: "200",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              perIdentityOnRevert: "refund",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: [
            "per-identity-revert-refund",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 8,
        },
        zeroCostRevertRetryReset: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              workerSuccessCost: "100",
              workerRevertCost: "0",
              identitySuccessCharge: "100",
              identityRevertCharge: "100",
              reservationAmount: "100",
            },
            caps: {
              maxDailyCostPerIdentity: "100",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              retryAccounting: "reset-on-retry",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: [
            "retry-accounting-loss",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 4,
        },
        zeroCostRevertGlobalRefund: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              workerSuccessCost: "100",
              workerRevertCost: "0",
              identitySuccessCharge: "100",
              identityRevertCharge: "0",
              reservationAmount: "100",
            },
            caps: {
              maxDailyCostPerIdentity: "200",
              globalDailyBudget: "200",
              maxGlobalDailyDrain: "200",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              globalOnRevert: "refund",
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: ["global-revert-undercharged"],
          witnessLen: 0,
        },
        u128TrackedPlusReservedOverflow: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              workerSuccessCost: "100",
              workerRevertCost: "100",
              identitySuccessCharge: "100",
              identityRevertCharge: String((1n << 128n) - 1n),
              reservationAmount: "100",
            },
            caps: {
              maxDailyCostPerIdentity: "200",
              globalDailyBudget: "200",
              maxGlobalDailyDrain: "200",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              maxConcurrentInFlight: 2,
            },
          },
          mustContain: ["accounting-overflow"],
          witnessLen: 3,
        },
        u128TrackedDoubleRevertOverflow: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              workerSuccessCost: "100",
              workerRevertCost: "100",
              identitySuccessCharge: "100",
              identityRevertCharge: String((1n << 128n) - 1n),
              reservationAmount: "0",
            },
            caps: {
              maxDailyCostPerIdentity: String((1n << 128n) - 1n),
              globalDailyBudget: String((1n << 128n) - 1n),
              maxGlobalDailyDrain: String((1n << 128n) - 1n),
            },
            settlement: {
              ...BASE_SETTLEMENT,
              reservationMode: "debit-on-settle",
              maxConcurrentInFlight: 2,
            },
          },
          mustContain: [
            "unbounded-concurrent-reservations",
            "accounting-overflow",
          ],
          witnessLen: 4,
        },
        u128ActualSpendOverflow: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              workerSuccessCost: String((1n << 128n) - 1n),
              workerRevertCost: String((1n << 128n) - 1n),
              identitySuccessCharge: String((1n << 128n) - 1n),
              identityRevertCharge: String((1n << 128n) - 1n),
              reservationAmount: "0",
            },
            caps: {
              maxDailyCostPerIdentity: String((1n << 128n) - 1n),
              globalDailyBudget: String((1n << 128n) - 1n),
              maxGlobalDailyDrain: String((1n << 128n) - 1n),
            },
            settlement: {
              ...BASE_SETTLEMENT,
              reservationMode: "debit-on-settle",
              maxConcurrentInFlight: 2,
            },
          },
          mustContain: [
            "unbounded-concurrent-reservations",
            "accounting-overflow",
          ],
          witnessLen: 4,
        },
        debitOnSettleAsymmetricPricing: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              workerSuccessCost: "200",
              workerRevertCost: "100",
              identitySuccessCharge: "200",
              identityRevertCharge: "100",
              reservationAmount: "0",
            },
            caps: {
              maxDailyCostPerIdentity: "200",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              reservationMode: "debit-on-settle",
              maxConcurrentInFlight: 2,
            },
          },
          mustContain: [
            "unbounded-concurrent-reservations",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 4,
        },
        globallyShortestMixedBeatsRevertOnly: {
          input: {
            ...SOUND_INPUT,
            identities: ["alice"],
            pricing: {
              workerSuccessCost: "300",
              workerRevertCost: "100",
              identitySuccessCharge: "100",
              identityRevertCharge: "50",
              reservationAmount: "100",
            },
            caps: {
              maxDailyCostPerIdentity: "200",
              globalDailyBudget: "500",
              maxGlobalDailyDrain: "500",
            },
            settlement: {
              ...BASE_SETTLEMENT,
              maxConcurrentInFlight: 1,
            },
          },
          mustContain: [
            "per-identity-revert-undercharged",
            "per-identity-daily-cost-exceeded",
          ],
          witnessLen: 2,
        },
      } satisfies Readonly<
        Record<
          string,
          {
            readonly input: C.AdversarialRevertCostInput;
            readonly mustContain: ReadonlyArray<C.AdversarialRevertCostViolationCode>;
            readonly witnessLen: number;
          }
        >
      >;

      const maxU128 = (1n << 128n) - 1n;
      const verdict = yield* exhaustive({
        axes: {
          name: Rec.keys(cases),
        },
        prop: ({ name }) =>
          Effect.sync(() => {
            const spec = cases[name];
            const res = C.evaluateAdversarialRevertCostSeam(spec.input);
            assertValidVerdict(res);
            assert.isFalse(res.accepted, name);
            assert.includeMembers(
              [...codesOf(res)],
              [...spec.mustContain],
              name
            );
            for (const f of res.violations) {
              if (
                (f.code === "accounting-overflow" ||
                  f.code === "per-identity-daily-cost-exceeded" ||
                  f.code === "global-daily-budget-exceeded" ||
                  f.code === "global-drain-cap-exceeded") &&
                f.observedCost !== undefined &&
                f.limitCost !== undefined
              ) {
                assert.isTrue(
                  BigInt(f.observedCost) > BigInt(f.limitCost),
                  `${name}: observed ${f.observedCost} must exceed limit ${f.limitCost}`
                );
              }
            }
            if (spec.witnessLen > 0) {
              assert.isNotNull(res.shortestCounterexample, name);
              assert.strictEqual(
                res.shortestCounterexample.length,
                spec.witnessLen,
                `${name}: ${JSON.stringify(res.shortestCounterexample)}`
              );
              assert.notInclude(codesOf(res), "witness-replay-mismatch", name);
              if (
                name === "mixedOnlySuccessUndercharge" ||
                name === "globallyShortestMixedBeatsRevertOnly"
              ) {
                assert.isTrue(
                  Arr.some(
                    res.shortestCounterexample,
                    (w) => w.action === "settle" && w.ok === true
                  ),
                  name
                );
                assert.include(res.checkedSchedules, "adversary-mixed-fault");
              }
              if (name === "u128TrackedDoubleRevertOverflow") {
                const lastStep =
                  res.shortestCounterexample[
                    res.shortestCounterexample.length - 1
                  ];
                assert.strictEqual(
                  lastStep?.identityTrackedSpent,
                  String(2n * maxU128)
                );
              }
              if (name === "u128ActualSpendOverflow") {
                assert.strictEqual(
                  res.totals.maxObservedIdentityCost,
                  String(2n * maxU128)
                );
                assert.strictEqual(
                  res.totals.maxObservedGlobalDrain,
                  String(2n * maxU128)
                );
              }
              const replayEvents = Arr.map(res.shortestCounterexample, (w) => ({
                action: w.action,
                ...(w.identity === undefined ? {} : { identity: w.identity }),
                ...(w.ok === undefined ? {} : { ok: w.ok }),
              }));
              if (Arr.isReadonlyArrayNonEmpty(replayEvents)) {
                const replayed = C.evaluateAdversarialRevertCostSeam({
                  ...spec.input,
                  schedules: [
                    {
                      id: "bfs-witness-replay",
                      events: replayEvents,
                    },
                  ],
                });
                assertValidVerdict(replayed);
                assert.isFalse(replayed.accepted, `${name}: replay`);
                const replayFindings = Arr.filter(
                  replayed.violations,
                  (v) => v.schedule === "bfs-witness-replay"
                );
                assert.isAbove(
                  replayFindings.length,
                  0,
                  `${name}: BFS witness did not replay as explicit schedule`
                );
                assert.isTrue(
                  Arr.some(
                    replayFindings,
                    (v) =>
                      v.code === "schedule-invariant-violation" ||
                      v.code === "accounting-overflow"
                  ),
                  `${name}: unexpected replay findings ${JSON.stringify(replayFindings)}`
                );
                assert.isFalse(
                  Arr.some(
                    replayFindings,
                    (v) => v.code === "malformed-schedule-event"
                  ),
                  `${name}: witness replay was malformed`
                );
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "fails closed on vacuous, duplicate, limit-exhausted, malformed, and invalid-schedule inputs",
  () =>
    Effect.gen(function* () {
      const vacuous = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        pricing: {
          workerSuccessCost: "0",
          workerRevertCost: "0",
          identitySuccessCharge: "0",
          identityRevertCharge: "0",
          reservationAmount: "0",
        },
      });
      assertValidVerdict(vacuous);
      assert.isFalse(vacuous.accepted);
      assert.include(codesOf(vacuous), "vacuous-pricing");

      const stateLimit = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        caps: {
          maxDailyCostPerIdentity: "1000",
          globalDailyBudget: "2000",
          maxGlobalDailyDrain: "2000",
        },
        limits: {
          maxStates: 2,
        },
      });
      assertValidVerdict(stateLimit);
      assert.isFalse(stateLimit.accepted);
      assert.include(codesOf(stateLimit), "state-limit-exceeded");

      const stepLimit = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        limits: {
          maxSteps: 1,
        },
      });
      assertValidVerdict(stepLimit);
      assert.isFalse(stepLimit.accepted);
      assert.include(codesOf(stepLimit), "step-limit-exceeded");

      const tooManyIdentities = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        identities: ["a", "b", "c"],
        limits: {
          maxIdentities: 2,
        },
      });
      assertValidVerdict(tooManyIdentities);
      assert.isFalse(tooManyIdentities.accepted);
      assert.include(codesOf(tooManyIdentities), "state-limit-exceeded");

      const tooManyEpochs = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        epochs: 3,
        limits: {
          maxEpochs: 2,
        },
      });
      assertValidVerdict(tooManyEpochs);
      assert.isFalse(tooManyEpochs.accepted);
      assert.include(codesOf(tooManyEpochs), "state-limit-exceeded");

      const tooManyInFlight = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        settlement: {
          ...BASE_SETTLEMENT,
          maxConcurrentInFlight: 5,
        },
        limits: {
          maxInFlight: 2,
        },
      });
      assertValidVerdict(tooManyInFlight);
      assert.isFalse(tooManyInFlight.accepted);
      assert.include(codesOf(tooManyInFlight), "state-limit-exceeded");

      const manyDupes = Arr.flatMap(
        Arr.makeBy(100, (i) => `id_${String(i)}`),
        (id) => [id, id]
      );
      const dupeBounded = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        identities: manyDupes,
      });
      assertValidVerdict(dupeBounded);
      assert.isFalse(dupeBounded.accepted);
      assert.isAtMost(
        Arr.filter(
          dupeBounded.violations,
          (v) => v.code === "duplicate-identity"
        ).length,
        C.MAX_REVERT_COST_DUPLICATE_DIAGNOSTICS
      );
      assert.isAtMost(
        dupeBounded.violations.length,
        C.MAX_REVERT_COST_TOTAL_DIAGNOSTICS
      );

      const combinedManyViolations = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        identities: manyDupes,
        schedules: Arr.flatMap(
          Arr.makeBy(10, (i) => `sched_${String(i)}`),
          (id) => [
            { id, events: [{ action: "admit" as const, identity: "id_0" }] },
            { id, events: [{ action: "admit" as const, identity: "id_0" }] },
          ]
        ),
        settlement: {
          ...BASE_SETTLEMENT,
          perIdentityOnRevert: "reset-to-zero",
          globalOnRevert: "refund",
          retryAccounting: "reset-on-retry",
        },
      });
      assertValidVerdict(combinedManyViolations);
      assert.isFalse(combinedManyViolations.accepted);
      assert.isAtMost(
        combinedManyViolations.violations.length,
        C.MAX_REVERT_COST_TOTAL_DIAGNOSTICS
      );

      const badScheduleCases = {
        unknownId: {
          schedule: {
            id: "s-unknown",
            events: [{ action: "admit" as const, identity: "mallory" }],
          },
          code: "unknown-schedule-identity" as const,
        },
        admitWithOk: {
          schedule: {
            id: "s-admit-ok",
            events: [
              { action: "admit" as const, identity: "alice", ok: false },
            ],
          },
          code: "malformed-schedule-event" as const,
        },
        settleWithoutOk: {
          schedule: {
            id: "s-settle-no-ok",
            events: [{ action: "settle" as const, identity: "alice" }],
          },
          code: "malformed-schedule-event" as const,
        },
        settleWithoutInFlight: {
          schedule: {
            id: "s-settle-empty",
            events: [
              { action: "settle" as const, identity: "alice", ok: false },
            ],
          },
          code: "malformed-schedule-event" as const,
        },
        rolloverWithIdentity: {
          schedule: {
            id: "s-rollover-id",
            events: [{ action: "rollover" as const, identity: "alice" }],
          },
          code: "malformed-schedule-event" as const,
        },
        rolloverPastEpochs: {
          schedule: {
            id: "s-rollover-over",
            events: [{ action: "rollover" as const }],
          },
          code: "malformed-schedule-event" as const,
        },
        retryWithoutPriorSpend: {
          schedule: {
            id: "s-retry-no-spend",
            events: [{ action: "retry" as const, identity: "alice" }],
          },
          code: "malformed-schedule-event" as const,
        },
        retryZeroCap: {
          schedule: {
            id: "s-retry-zero-cap",
            events: [
              { action: "retry" as const, identity: "alice" },
              { action: "settle" as const, identity: "alice", ok: false },
            ],
          },
          code: "malformed-schedule-event" as const,
        },
        retryZeroCapAfterSpend: {
          schedule: {
            id: "s-retry-zero-cap-after-spend",
            events: [
              { action: "admit" as const, identity: "alice" },
              { action: "settle" as const, identity: "alice", ok: false },
              { action: "retry" as const, identity: "alice" },
            ],
          },
          code: "malformed-schedule-event" as const,
        },
        retryExceedsCapAfterSpend: {
          schedule: {
            id: "s-retry-over-cap",
            events: [
              { action: "admit" as const, identity: "alice" },
              { action: "settle" as const, identity: "alice", ok: false },
              { action: "retry" as const, identity: "alice" },
              { action: "settle" as const, identity: "alice", ok: false },
              { action: "retry" as const, identity: "alice" },
            ],
          },
          code: "malformed-schedule-event" as const,
        },
        breachingSchedule: {
          schedule: {
            id: "s-breach",
            events: [
              { action: "admit" as const, identity: "alice" },
              { action: "settle" as const, identity: "alice", ok: false },
              { action: "admit" as const, identity: "alice" },
              { action: "settle" as const, identity: "alice", ok: false },
            ],
          },
          code: "schedule-invariant-violation" as const,
        },
      } satisfies Readonly<
        Record<
          string,
          {
            readonly schedule: C.RevertCostFaultSchedule;
            readonly code: C.AdversarialRevertCostViolationCode;
          }
        >
      >;

      const scVerdict = yield* exhaustive({
        axes: {
          name: Rec.keys(badScheduleCases),
        },
        prop: ({ name }) =>
          Effect.sync(() => {
            const spec = badScheduleCases[name];
            let input: C.AdversarialRevertCostInput = {
              ...SOUND_INPUT,
              schedules: [spec.schedule],
            };
            if (name === "breachingSchedule") {
              input = {
                ...SOUND_INPUT,
                identities: ["alice"],
                caps: {
                  maxDailyCostPerIdentity: "100",
                  globalDailyBudget: "500",
                  maxGlobalDailyDrain: "500",
                },
                settlement: {
                  ...BASE_SETTLEMENT,
                  perIdentityOnRevert: "reset-to-zero",
                  maxConcurrentInFlight: 1,
                },
                schedules: [spec.schedule],
              };
            } else if (
              name === "retryZeroCap" ||
              name === "retryZeroCapAfterSpend"
            ) {
              input = {
                ...SOUND_INPUT,
                limits: { maxRetriesPerIdentity: 0 },
                schedules: [spec.schedule],
              };
            } else if (name === "retryExceedsCapAfterSpend") {
              input = {
                ...SOUND_INPUT,
                caps: {
                  maxDailyCostPerIdentity: "500",
                  globalDailyBudget: "500",
                  maxGlobalDailyDrain: "500",
                },
                limits: { maxRetriesPerIdentity: 1 },
                schedules: [spec.schedule],
              };
            }
            const res = C.evaluateAdversarialRevertCostSeam(input);
            assertValidVerdict(res);
            assert.isFalse(res.accepted, name);
            assert.include(codesOf(res), spec.code, name);
          }),
      });
      assert.strictEqual(scVerdict._tag, "Passed", JSON.stringify(scVerdict));

      const malformedRaws: ReadonlyArray<string> = [
        "{",
        JSON.stringify({ ...SOUND_INPUT, extra: true }),
        `{"seamId":"dup",${Str.slice(1)(JSON.stringify(SOUND_INPUT))}`,
        JSON.stringify({
          ...SOUND_INPUT,
          pricing: { ...BASE_PRICING, workerRevertCost: "-1" },
        }),
        JSON.stringify({
          ...SOUND_INPUT,
          pricing: { ...BASE_PRICING, workerRevertCost: "01" },
        }),
        JSON.stringify({
          ...SOUND_INPUT,
          pricing: { ...BASE_PRICING, workerRevertCost: "1.5" },
        }),
        JSON.stringify({
          ...SOUND_INPUT,
          pricing: {
            ...BASE_PRICING,
            workerRevertCost: String(1n << 128n),
          },
        }),
        JSON.stringify({
          ...SOUND_INPUT,
          pricing: {
            ...BASE_PRICING,
            workerRevertCost: `1${Str.repeat(40)("0")}`,
          },
        }),
        JSON.stringify({
          ...SOUND_INPUT,
          identities: Arr.makeBy(
            C.MAX_REVERT_COST_RAW_IDENTITIES + 1,
            (i) => `raw_id_${String(i)}`
          ),
        }),
        JSON.stringify({
          ...SOUND_INPUT,
          schedules: Arr.makeBy(C.MAX_REVERT_COST_RAW_SCHEDULES + 1, (i) => ({
            id: `raw_s_${String(i)}`,
            events: [{ action: "admit", identity: "alice" }],
          })),
        }),
        JSON.stringify({
          ...SOUND_INPUT,
          schedules: [
            {
              id: "raw-too-many-events",
              events: Arr.makeBy(C.MAX_REVERT_COST_SCHEDULE_EVENTS + 1, () => ({
                action: "admit",
                identity: "alice",
              })),
            },
          ],
        }),
        JSON.stringify({
          ...SOUND_INPUT,
          sources: Arr.makeBy(C.MAX_REVERT_COST_SOURCE_SPECS + 1, (i) => ({
            path: `src/f_${String(i)}.rs`,
            target: "rust",
            symbol: "guard",
            role: "settle-revert",
          })),
        }),
        JSON.stringify({
          ...SOUND_INPUT,
          sources: [
            {
              path: "../escape.rs",
              target: "rust",
              symbol: "guard",
              role: "settle-revert",
            },
          ],
        }),
        JSON.stringify({
          ...SOUND_INPUT,
          sources: [
            {
              path: "src/worker.rs",
              target: "rust",
              symbol: Str.repeat(C.MAX_REVERT_COST_SYMBOL_LENGTH + 1)("x"),
              role: "settle-revert",
            },
          ],
        }),
        JSON.stringify({
          ...SOUND_INPUT,
          sources: [
            {
              path: `src/${Str.repeat(C.MAX_REVERT_COST_SOURCE_PATH_LENGTH - 6)("p")}.rs`,
              target: "rust",
              symbol: "guard",
              role: "settle-revert",
            },
          ],
        }),
        JSON.stringify({
          ...SOUND_INPUT,
          limits: { maxStates: C.MAX_REVERT_COST_STATES + 1 },
        }),
      ];
      for (const raw of malformedRaws) {
        const res = C.evaluateAdversarialRevertCostSeamJson(raw);
        assertValidVerdict(res);
        assert.isFalse(res.accepted);
        assert.include(codesOf(res), "invalid-input");
      }

      const maxPathExact = `src/${Str.repeat(C.MAX_REVERT_COST_SOURCE_PATH_LENGTH - 7)("p")}.rs`;
      assert.strictEqual(
        maxPathExact.length,
        C.MAX_REVERT_COST_SOURCE_PATH_LENGTH
      );
      const maxPathOver = `src/${Str.repeat(C.MAX_REVERT_COST_SOURCE_PATH_LENGTH - 6)("p")}.rs`;
      assert.strictEqual(
        maxPathOver.length,
        C.MAX_REVERT_COST_SOURCE_PATH_LENGTH + 1
      );
      const exactPathRes = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        sources: [
          {
            path: maxPathExact,
            target: "rust",
            symbol: "guard",
            role: "settle-revert",
          },
        ],
      });
      assertValidVerdict(exactPathRes);
      assert.isTrue(exactPathRes.accepted);

      const overPathInput = {
        ...SOUND_INPUT,
        sources: [
          {
            path: maxPathOver,
            target: "rust" as const,
            symbol: "guard",
            role: "settle-revert" as const,
          },
        ],
      };
      const overPathOrdinary =
        C.evaluateAdversarialRevertCostSeam(overPathInput);
      const overPathWithSources =
        C.evaluateAdversarialRevertCostSeamWithSources({
          input: overPathInput,
          sources: [],
        });
      assertValidVerdict(overPathOrdinary);
      assertValidVerdict(overPathWithSources);
      assert.isFalse(overPathOrdinary.accepted);
      assert.isFalse(overPathWithSources.accepted);
      assert.include(codesOf(overPathOrdinary), "invalid-input");
      assert.strictEqual(
        overPathOrdinary.verdictDigest,
        overPathWithSources.verdictDigest
      );
      assert.isTrue(
        Result.isFailure(C.decodeAdversarialRevertCostInput(overPathInput))
      );

      const rawSourceBoundCases = {
        tooManySources: Arr.makeBy(C.MAX_REVERT_COST_SOURCES + 1, (i) => ({
          path: `src/f_${String(i)}.rs`,
          content: "fn guard() {}",
        })),
        oversizedSourceContent: [
          {
            path: "src/big.rs",
            content: Str.repeat(C.MAX_REVERT_COST_SOURCE_CHARS + 1)("a"),
          },
        ],
        oversizedSourcePath: [
          {
            path: `src/${Str.repeat(C.MAX_REVERT_COST_SOURCE_PATH_LENGTH)("p")}.rs`,
            content: "fn guard() {}",
          },
        ],
      };
      const rawSourceVerdict = yield* exhaustive({
        axes: { name: Rec.keys(rawSourceBoundCases) },
        prop: ({ name }) =>
          Effect.sync(() => {
            const res = C.evaluateAdversarialRevertCostSeamWithSources({
              input: SOUND_INPUT,
              sources: rawSourceBoundCases[name],
            });
            assertValidVerdict(res);
            assert.isFalse(res.accepted, name);
            assert.include(codesOf(res), "invalid-input", name);
            assert.isNull(res.sourcesDigest, name);
          }),
      });
      assert.strictEqual(
        rawSourceVerdict._tag,
        "Passed",
        JSON.stringify(rawSourceVerdict)
      );

      const loneSurrogate = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        seamId: "bad\ud800seam",
      });
      assertValidVerdict(loneSurrogate);
      assert.isFalse(loneSurrogate.accepted);
      assert.include(codesOf(loneSurrogate), "invalid-input");

      const negZero = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        epochs: -0,
      });
      assertValidVerdict(negZero);
      assert.isFalse(negZero.accepted);
      assert.include(codesOf(negZero), "invalid-input");

      const tooManySchedules = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        schedules: Arr.makeBy(C.MAX_REVERT_COST_SCHEDULES + 1, (i) => ({
          id: `s${String(i)}`,
          events: [{ action: "admit" as const, identity: "alice" }],
        })),
      });
      assertValidVerdict(tooManySchedules);
      assert.isFalse(tooManySchedules.accepted);
      assert.include(codesOf(tooManySchedules), "step-limit-exceeded");

      const tooManyEvents = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        limits: { maxScheduleEvents: 2 },
        schedules: [
          {
            id: "s-long",
            events: [
              { action: "admit", identity: "alice" },
              { action: "settle", identity: "alice", ok: false },
              { action: "admit", identity: "alice" },
            ],
          },
        ],
      });
      assertValidVerdict(tooManyEvents);
      assert.isFalse(tooManyEvents.accepted);
      assert.include(codesOf(tooManyEvents), "step-limit-exceeded");

      const truncatedWitness = C.evaluateAdversarialRevertCostSeam({
        ...SOUND_INPUT,
        identities: ["alice"],
        caps: {
          maxDailyCostPerIdentity: "100",
          globalDailyBudget: "500",
          maxGlobalDailyDrain: "500",
        },
        settlement: {
          ...BASE_SETTLEMENT,
          perIdentityOnRevert: "reset-to-zero",
          maxConcurrentInFlight: 1,
        },
        limits: { maxWitnessSteps: 2 },
      });
      assertValidVerdict(truncatedWitness);
      assert.isFalse(truncatedWitness.accepted);
      assert.isTrue(truncatedWitness.counterexampleTruncated);
      assert.strictEqual(truncatedWitness.shortestCounterexample?.length, 2);
    })
);

it.effect(
  "produces permutation-invariant digests including conflicting duplicates and exact UTF-16 source digests",
  () =>
    Effect.gen(function* () {
      const schedA: C.RevertCostFaultSchedule = {
        id: "dup-sched",
        events: [{ action: "admit", identity: "alice" }],
      };
      const schedB: C.RevertCostFaultSchedule = {
        id: "dup-sched",
        events: [
          { action: "admit", identity: "bob" },
          { action: "settle", identity: "bob", ok: false },
        ],
      };
      const schedC: C.RevertCostFaultSchedule = {
        id: "z-sched",
        events: [{ action: "admit", identity: "alice" }],
      };
      const srcA: C.AdversarialRevertCostSourceSpec = {
        path: "src/a.rs",
        target: "rust",
        symbol: "charge_revert",
        role: "settle-revert",
      };
      const srcB: C.AdversarialRevertCostSourceSpec = {
        path: "src/b.ts",
        target: "ts",
        symbol: "reserveCost",
        role: "reservation",
      };

      const order1: C.AdversarialRevertCostInput = {
        ...SOUND_INPUT,
        identities: ["bob", "alice", "alice"],
        schedules: [schedA, schedC, schedB],
        sources: [srcA, srcB, srcA],
      };
      const order2: C.AdversarialRevertCostInput = {
        ...SOUND_INPUT,
        identities: ["alice", "bob", "alice"],
        schedules: [schedB, schedA, schedC],
        sources: [srcB, srcA, srcA],
      };

      const sources1: ReadonlyArray<C.AdversarialRevertCostSource> = [
        { path: "src/a.rs", content: "fn charge_revert() {}" },
        { path: "src/b.ts", content: "export function reserveCost() {}" },
      ];
      const sources2: ReadonlyArray<C.AdversarialRevertCostSource> = [
        { path: "src/b.ts", content: "export function reserveCost() {}" },
        { path: "src/a.rs", content: "fn charge_revert() {}" },
      ];

      assert.strictEqual(
        C.computeAdversarialRevertCostInputDigest(order1),
        C.computeAdversarialRevertCostInputDigest(order2)
      );
      assert.strictEqual(
        C.computeAdversarialRevertCostSourcesDigest(sources1),
        C.computeAdversarialRevertCostSourcesDigest(sources2)
      );

      const v1 = C.evaluateAdversarialRevertCostSeamWithSources({
        input: order1,
        sources: sources1,
      });
      const v2 = C.evaluateAdversarialRevertCostSeamWithSources({
        input: order2,
        sources: sources2,
      });
      assertValidVerdict(v1);
      assertValidVerdict(v2);
      assert.strictEqual(v1.inputDigest, v2.inputDigest);
      assert.strictEqual(v1.sourcesDigest, v2.sourcesDigest);
      assert.strictEqual(v1.verdictDigest, v2.verdictDigest);
      assert.includeMembers(
        [...codesOf(v1)],
        ["duplicate-identity", "duplicate-schedule", "duplicate-source-spec"]
      );

      const dupSourceInput: C.AdversarialRevertCostInput = {
        ...SOUND_INPUT,
        sources: [
          {
            path: "src/a.ts",
            target: "ts",
            symbol: "guard",
            role: "settle-revert",
          },
        ],
      };
      const dupSourcePermVerdict = yield* exhaustive({
        axes: {
          secondContent: ["", null] as const,
        },
        prop: ({ secondContent }) =>
          Effect.sync(() => {
            const pairA: ReadonlyArray<C.AdversarialRevertCostSource> = [
              { path: "src/a.ts", content: "guard();" },
              { path: "src/a.ts", content: secondContent },
            ];
            const pairB: ReadonlyArray<C.AdversarialRevertCostSource> = [
              { path: "src/a.ts", content: secondContent },
              { path: "src/a.ts", content: "guard();" },
            ];
            const ra = C.evaluateAdversarialRevertCostSeamWithSources({
              input: dupSourceInput,
              sources: pairA,
            });
            const rb = C.evaluateAdversarialRevertCostSeamWithSources({
              input: dupSourceInput,
              sources: pairB,
            });
            assertValidVerdict(ra);
            assertValidVerdict(rb);
            assert.isFalse(ra.accepted);
            assert.isFalse(rb.accepted);
            assert.include(codesOf(ra), "invalid-input");
            assert.notInclude(codesOf(ra), "unwired-guard-symbol");
            assert.isNotNull(ra.sourcesDigest);
            assert.strictEqual(ra.sourcesDigest, rb.sourcesDigest);
            assert.strictEqual(ra.verdictDigest, rb.verdictDigest);
          }),
      });
      assert.strictEqual(
        dupSourcePermVerdict._tag,
        "Passed",
        JSON.stringify(dupSourcePermVerdict)
      );

      const utf16Verdict = yield* exhaustive({
        axes: {
          prefix: ["\u{1f600}", "\u{1d11e}"],
          trail: [0xd800, 0xd801, 0xdc00],
        } as const,
        prop: ({ prefix, trail }) =>
          Effect.sync(() => {
            const otherTrail = trail === 0xd800 ? 0xd801 : 0xd800;
            const c1 = `guard(); // ${prefix}${String.fromCharCode(trail)}`;
            const c2 = `guard(); // ${prefix}${String.fromCharCode(otherTrail)}`;
            const d1 = C.computeAdversarialRevertCostSourcesDigest([
              {
                path: "src/a.ts",
                content: c1,
              },
            ]);
            const d2 = C.computeAdversarialRevertCostSourcesDigest([
              {
                path: "src/a.ts",
                content: c2,
              },
            ]);
            assert.notStrictEqual(d1, d2);

            const r1 = C.evaluateAdversarialRevertCostSeamWithSources({
              input: dupSourceInput,
              sources: [{ path: "src/a.ts", content: c1 }],
            });
            const r2 = C.evaluateAdversarialRevertCostSeamWithSources({
              input: dupSourceInput,
              sources: [{ path: "src/a.ts", content: c2 }],
            });
            assertValidVerdict(r1);
            assertValidVerdict(r2);
            assert.isFalse(r1.accepted);
            assert.isFalse(r2.accepted);
            assert.include(codesOf(r1), "invalid-input");
            assert.include(codesOf(r2), "invalid-input");
            assert.strictEqual(r1.sourcesDigest, d1);
            assert.strictEqual(r2.sourcesDigest, d2);
            assert.notStrictEqual(r1.sourcesDigest, r2.sourcesDigest);
            assert.notStrictEqual(r1.verdictDigest, r2.verdictDigest);
          }),
      });
      assert.strictEqual(
        utf16Verdict._tag,
        "Passed",
        JSON.stringify(utf16Verdict)
      );

      const malformedPathRes = C.evaluateAdversarialRevertCostSeamWithSources({
        input: dupSourceInput,
        sources: [{ path: "src/bad\ud800.ts", content: "guard();" }],
      });
      assertValidVerdict(malformedPathRes);
      assert.isFalse(malformedPathRes.accepted);
      assert.include(codesOf(malformedPathRes), "invalid-input");
    })
);

it.effect(
  "verifies source guard symbols lexically across Rust, TypeScript, Wasm, and FFI",
  () =>
    Effect.gen(function* () {
      const sourceCases = {
        tsRealCall: {
          target: "ts" as const,
          content: "const x = a / b; debit_revert();",
          expected: true,
        },
        tsRegexFake: {
          target: "ts" as const,
          content: 'const r = /debit_revert/; const s = "debit_revert";',
          expected: false,
        },
        tsRegexCharClass: {
          target: "ts" as const,
          content: 'const r = /[/"]/; const s = "debit_revert";',
          expected: false,
        },
        tsRegexFollowedByCode: {
          target: "ts" as const,
          content: 'const r = /"/; const s = "a"; debit_revert();',
          expected: true,
        },
        tsAsiDebuggerRegex: {
          target: "ts" as const,
          content: 'function f() {\n  debugger\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiBreakRegex: {
          target: "ts" as const,
          content: 'while (true) {\n  break\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiContinueRegex: {
          target: "ts" as const,
          content: 'while (true) {\n  continue\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiBreakLabelRegex: {
          target: "ts" as const,
          content:
            'outer: while (true) {\n  break outer\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiContinueLabelBlockCommentNewline: {
          target: "ts" as const,
          content:
            'outer: while (true) {\n  continue outer /*\n*/ /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiLetRegex: {
          target: "ts" as const,
          content: 'function f() {\n  let x\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiVarRegex: {
          target: "ts" as const,
          content: 'function f() {\n  var x\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiConstRegex: {
          target: "ts" as const,
          content:
            'function f() {\n  const a = 1\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiLetBlockCommentNewlineRegex: {
          target: "ts" as const,
          content: 'function f() {\n  let x /*\n*/ /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiLetLineCommentRegex: {
          target: "ts" as const,
          content:
            'function f() {\n  let x // note\n  /debit_revert/.test("x")\n}',
          expected: false,
        },
        tsAsiLetRegexEscapeAndCharClass: {
          target: "ts" as const,
          content:
            'function f() {\n  let x\n  /a\\/b[c/d]debit_revert/.test("x")\n}',
          expected: false,
        },
        tsDivisionAcrossNewline: {
          target: "ts" as const,
          content: "const x = a\n/ b;\ndebit_revert();",
          expected: true,
        },
        tsDivisionAcrossNewlineSameLine: {
          target: "ts" as const,
          content: "const x = a\n/ b + debit_revert();",
          expected: true,
        },
        tsDivisionAcrossNewlineCharClass: {
          target: "ts" as const,
          content: "const x = a\n/ arr[a / b] + debit_revert();",
          expected: true,
        },
        tsPropertyDebuggerDivision: {
          target: "ts" as const,
          content: "const x = obj.debugger / b + debit_revert() / c;",
          expected: true,
        },
        tsLineCommentBackslashNotSpliced: {
          target: "ts" as const,
          content: "// comment \\\ndebit_revert();",
          expected: true,
        },
        tsCrlfContinuationString: {
          target: "ts" as const,
          content: 'const s = "line1\\\r\ndebit_revert";',
          expected: false,
        },
        tsTemplateString: {
          target: "ts" as const,
          content: "const s = `debit_revert`;",
          expected: false,
        },
        tsLongUnicodeEscapePrefix: {
          target: "ts" as const,
          content:
            "\\u{000000000000000000000000000000000000000061}debit_revert();",
          expected: false,
        },
        rustNestedBlockComment: {
          target: "rust" as const,
          content: "/* outer /* inner */ debit_revert(); */",
          expected: false,
        },
        rustRawString: {
          target: "rust" as const,
          content: 'let s = r#"debit_revert();"#;',
          expected: false,
        },
        wasmBlockComment: {
          target: "wasm" as const,
          content: "(; outer (; inner ;) debit_revert ;)",
          expected: false,
        },
        wasmRealSymbol: {
          target: "wasm" as const,
          content: "(call debit_revert)",
          expected: true,
        },
        ffiSingleQuotedString: {
          target: "ffi" as const,
          content: "const char *s = 'debit_revert';",
          expected: false,
        },
        ffiLineCommentSpliceLf: {
          target: "ffi" as const,
          content: "// comment \\\ndebit_revert();",
          expected: false,
        },
        ffiLineCommentSpliceCrlf: {
          target: "ffi" as const,
          content: "// comment \\\r\ndebit_revert();",
          expected: false,
        },
        ffiLineCommentDoubleBackslashSplice: {
          target: "ffi" as const,
          content: "// comment \\\\\ndebit_revert();",
          expected: false,
        },
        ffiLineCommentNoSplice: {
          target: "ffi" as const,
          content: "// comment\ndebit_revert();",
          expected: true,
        },
      };

      const verdict = yield* exhaustive({
        axes: {
          name: Rec.keys(sourceCases),
        },
        prop: ({ name }) =>
          Effect.sync(() => {
            const spec = sourceCases[name];
            const res = C.evaluateAdversarialRevertCostSeamWithSources({
              input: {
                ...SOUND_INPUT,
                sources: [
                  {
                    path: "src/guard.ext",
                    target: spec.target,
                    symbol: "debit_revert",
                    role: "settle-revert",
                  },
                ],
              },
              sources: [{ path: "src/guard.ext", content: spec.content }],
            });
            assertValidVerdict(res);
            assert.strictEqual(res.accepted, spec.expected, name);
            if (!spec.expected) {
              assert.include(codesOf(res), "unwired-guard-symbol", name);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const dedupedScan = C.evaluateAdversarialRevertCostSeamWithSources({
        input: {
          ...SOUND_INPUT,
          sources: [
            {
              path: "src/dup.ts",
              target: "ts",
              symbol: "missing_guard",
              role: "settle-revert",
            },
            {
              path: "src/dup.ts",
              target: "ts",
              symbol: "missing_guard",
              role: "settle-revert",
            },
            {
              path: "src/dup.ts",
              target: "ts",
              symbol: "present_guard",
              role: "admit",
            },
          ],
        },
        sources: [{ path: "src/dup.ts", content: "present_guard();" }],
      });
      assertValidVerdict(dedupedScan);
      assert.isFalse(dedupedScan.accepted);
      assert.strictEqual(
        Arr.filter(
          dedupedScan.violations,
          (v) => v.code === "unwired-guard-symbol"
        ).length,
        1
      );

      const missing = C.evaluateAdversarialRevertCostSeamWithSources({
        input: {
          ...SOUND_INPUT,
          sources: [
            {
              path: "src/missing.rs",
              target: "rust",
              symbol: "debit_revert",
              role: "settle-revert",
            },
          ],
        },
        sources: [{ path: "src/missing.rs", content: null }],
      });
      assertValidVerdict(missing);
      assert.isFalse(missing.accepted);
      assert.include(codesOf(missing), "unresolved-source");
    })
);
