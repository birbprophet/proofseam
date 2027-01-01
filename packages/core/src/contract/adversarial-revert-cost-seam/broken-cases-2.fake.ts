import {
  BASE_PRICING,
  BASE_SETTLEMENT,
  type BrokenCase,
  SOUND_INPUT,
} from "./fixtures.fake.ts";

export const BROKEN_CASES_2 = {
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
    mustContain: ["retry-accounting-loss", "per-identity-daily-cost-exceeded"],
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
    mustContain: ["unbounded-concurrent-reservations", "accounting-overflow"],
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
    mustContain: ["unbounded-concurrent-reservations", "accounting-overflow"],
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
} satisfies Readonly<Record<string, BrokenCase>>;
