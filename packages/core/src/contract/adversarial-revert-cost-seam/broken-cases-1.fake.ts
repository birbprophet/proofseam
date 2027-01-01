import {
  BASE_PRICING,
  BASE_SETTLEMENT,
  type BrokenCase,
  SOUND_INPUT,
} from "./fixtures.fake.ts";

export const BROKEN_CASES_1 = {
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
    mustContain: ["global-revert-undercharged", "global-daily-budget-exceeded"],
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
    mustContain: ["global-revert-undercharged", "global-daily-budget-exceeded"],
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
    mustContain: ["retry-accounting-loss", "per-identity-daily-cost-exceeded"],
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
    mustContain: ["retry-accounting-loss", "per-identity-daily-cost-exceeded"],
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
} satisfies Readonly<Record<string, BrokenCase>>;
