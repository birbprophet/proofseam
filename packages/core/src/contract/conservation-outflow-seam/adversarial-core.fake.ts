import * as C from "@proofseam/core/contract";

import {
  type AdversarialCase,
  BASE_MIDNIGHT_MS,
  basePolicy,
  conservationOps,
  makeFreshBase,
  type SimState,
  toRawState,
  UTC_DAY_MS,
} from "./fixtures.fake.ts";

const { maxBig } = conservationOps;

export const ADVERSARIAL_CORE_CASES: ReadonlyArray<AdversarialCase> = [
  {
    name: "solvencyBreachAndDonationSubsidized",
    build: (t) => {
      const extra = BigInt(t.int(1, 50_000));
      const base: SimState = {
        vault: 1_000_000n,
        trackedVault: 1_000_000n,
        hardReserve: 600_000n,
        owed: 300_000n,
        fees: 100_000n + extra,
        peakPayout: 500_000n,
        cuts: 100_000n,
        totalStakes: 400_000n,
        sponsorVault: 50_000n,
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: toRawState(base),
        policy: basePolicy(),
        transitions: [],
      };
    },
    expectedCodes: ["donation-subsidized-insolvency", "solvency-violation"],
  },
  {
    name: "donationSubsidizedInsolvencyOnly",
    build: (t) => {
      const donation = BigInt(t.int(50_000, 200_000));
      const base: SimState = {
        vault: 1_000_000n + donation,
        trackedVault: 999_999n,
        hardReserve: 600_000n,
        owed: 300_000n,
        fees: 100_000n,
        peakPayout: 500_000n,
        cuts: 100_000n,
        totalStakes: 400_000n,
        sponsorVault: 50_000n,
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: toRawState(base),
        policy: basePolicy(),
        transitions: [],
      };
    },
    expectedCodes: ["donation-subsidized-insolvency"],
  },
  {
    name: "donatedVaultLockRegression3816",
    build: (t) => {
      const { state, raw } = makeFreshBase();
      const donation = BigInt(t.int(1, 999_999));
      const afterDonate: SimState = { ...state, vault: state.vault + donation };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: raw,
        policy: basePolicy(),
        transitions: [
          {
            kind: "donateVault",
            slot: 200,
            timestampMs: BASE_MIDNIGHT_MS + 1000,
            actor: "Attacker",
            inflow: donation.toString(),
            after: toRawState(afterDonate),
          },
          {
            kind: "claim",
            slot: 201,
            timestampMs: BASE_MIDNIGHT_MS + 2000,
            actor: "UserVictim",
            blocked: true,
            blockReason: "vault !== trackedVault mismatch freeze",
            after: toRawState(afterDonate),
          },
        ],
      };
    },
    expectedCodes: ["donated-vault-lock"],
  },
  {
    name: "donatedVaultAccountingDrift3816",
    build: (t) => {
      const { state, raw } = makeFreshBase();
      const donation = BigInt(t.int(10, 50_000));
      const corrupted: SimState = {
        ...state,
        vault: state.vault + donation,
        trackedVault: state.trackedVault + donation,
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: raw,
        policy: basePolicy(),
        transitions: [
          {
            kind: "donateVault",
            slot: 200,
            timestampMs: BASE_MIDNIGHT_MS + 1000,
            actor: "Attacker",
            inflow: donation.toString(),
            after: toRawState(corrupted),
          },
        ],
      };
    },
    expectedCodes: ["donated-vault-accounting-drift"],
  },
  {
    name: "voidDominatesSettlement3875",
    build: (t) => {
      const { state, raw } = makeFreshBase();
      const deficit = BigInt(t.int(1, 10_000));
      const stake = 100_000n;
      const after: SimState = {
        ...state,
        vault: state.vault + stake,
        trackedVault: state.trackedVault + stake,
        peakPayout: 850_000n,
        cuts: 100_000n,
        totalStakes: 1_100_000n,
        hardReserve: 1_100_000n - deficit,
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: raw,
        policy: basePolicy(),
        transitions: [
          {
            kind: "open",
            slot: 200,
            timestampMs: BASE_MIDNIGHT_MS + 1000,
            actor: "UserA",
            inflow: stake.toString(),
            after: toRawState(after),
          },
        ],
      };
    },
    expectedCodes: ["reserve-dominance-violation"],
  },
  {
    name: "settlementDominatesVoid3875",
    build: (t) => {
      const { state, raw } = makeFreshBase();
      const deficit = BigInt(t.int(1, 10_000));
      const stake = 50_000n;
      const after: SimState = {
        ...state,
        vault: state.vault + stake,
        trackedVault: state.trackedVault + stake,
        peakPayout: 1_200_000n,
        cuts: 100_000n,
        totalStakes: 1_050_000n,
        hardReserve: 1_300_000n - deficit,
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: raw,
        policy: basePolicy(),
        transitions: [
          {
            kind: "open",
            slot: 200,
            timestampMs: BASE_MIDNIGHT_MS + 1000,
            actor: "UserA",
            inflow: stake.toString(),
            after: toRawState(after),
          },
        ],
      };
    },
    expectedCodes: ["reserve-dominance-violation"],
  },
  {
    name: "singleSlotOpenCashOutBurst3879",
    build: (t) => {
      const { state, raw } = makeFreshBase();
      const amt = BigInt(t.int(260_000, 300_000));
      const s1: SimState = {
        ...state,
        vault: state.vault - amt,
        trackedVault: state.trackedVault - amt,
        totalStakes: state.totalStakes - amt,
        peakPayout: state.peakPayout - amt,
        hardReserve: maxBig(
          state.peakPayout - amt + state.cuts,
          state.totalStakes - amt
        ),
      };
      const s2: SimState = {
        ...s1,
        vault: s1.vault - amt,
        trackedVault: s1.trackedVault - amt,
        totalStakes: s1.totalStakes - amt,
        peakPayout: s1.peakPayout - amt,
        hardReserve: maxBig(
          s1.peakPayout - amt + s1.cuts,
          s1.totalStakes - amt
        ),
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: raw,
        policy: basePolicy({ perWalletSlotOutflowCap: "500000" }),
        transitions: [
          {
            kind: "cashOut",
            slot: 300,
            timestampMs: BASE_MIDNIGHT_MS + 10_000,
            actor: "Drainer",
            outflow: amt.toString(),
            after: toRawState(s1),
          },
          {
            kind: "cashOut",
            slot: 300,
            timestampMs: BASE_MIDNIGHT_MS + 10_000,
            actor: "Drainer",
            outflow: amt.toString(),
            after: toRawState(s2),
          },
        ],
      };
    },
    expectedCodes: ["per-wallet-slot-outflow-exceeded"],
  },
  {
    name: "claimCloseAtaRepeatSponsorDrain3879",
    build: () => {
      const { state, raw } = makeFreshBase();
      const claimAmt = 10_000n;
      const rent = 4_000n;
      const s1: SimState = {
        ...state,
        vault: state.vault - claimAmt,
        trackedVault: state.trackedVault - claimAmt,
        owed: state.owed - claimAmt,
        sponsorVault: state.sponsorVault - rent,
      };
      const s2: SimState = {
        ...s1,
        sponsorVault: s1.sponsorVault - rent,
      };
      const s3: SimState = {
        ...s2,
        vault: s2.vault - claimAmt,
        trackedVault: s2.trackedVault - claimAmt,
        owed: s2.owed - claimAmt,
        sponsorVault: s2.sponsorVault - rent,
      };
      const s4: SimState = {
        ...s3,
        sponsorVault: s3.sponsorVault - rent,
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: raw,
        policy: basePolicy({
          perWalletSlotOpCap: 3,
          sponsorPerWalletSlotCap: "10000",
        }),
        transitions: [
          {
            kind: "claim",
            slot: 400,
            timestampMs: BASE_MIDNIGHT_MS + 5_000,
            actor: "AtaDrainer",
            outflow: claimAmt.toString(),
            sponsorOutflow: rent.toString(),
            after: toRawState(s1),
          },
          {
            kind: "closeAta",
            slot: 400,
            timestampMs: BASE_MIDNIGHT_MS + 5_000,
            actor: "AtaDrainer",
            sponsorOutflow: rent.toString(),
            after: toRawState(s2),
          },
          {
            kind: "claim",
            slot: 400,
            timestampMs: BASE_MIDNIGHT_MS + 5_000,
            actor: "AtaDrainer",
            outflow: claimAmt.toString(),
            sponsorOutflow: rent.toString(),
            after: toRawState(s3),
          },
          {
            kind: "closeAta",
            slot: 400,
            timestampMs: BASE_MIDNIGHT_MS + 5_000,
            actor: "AtaDrainer",
            sponsorOutflow: rent.toString(),
            after: toRawState(s4),
          },
        ],
      };
    },
    expectedCodes: [
      "per-wallet-slot-op-cap-exceeded",
      "sponsor-outflow-cap-exceeded",
    ],
  },
  {
    name: "utcMidnightStraddleDoubleSpend3879",
    build: (t) => {
      const { state, raw } = makeFreshBase();
      const leg = BigInt(t.int(600_000, 750_000));
      const beforeMidnight = BASE_MIDNIGHT_MS + UTC_DAY_MS - 1_000;
      const afterMidnight = BASE_MIDNIGHT_MS + UTC_DAY_MS + 1_000;
      const s1: SimState = {
        ...state,
        vault: state.vault - leg,
        trackedVault: state.trackedVault - leg,
        owed: state.owed - leg,
      };
      const s2: SimState = {
        ...s1,
        vault: s1.vault - leg,
        trackedVault: s1.trackedVault - leg,
        owed: s1.owed - leg,
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: raw,
        policy: basePolicy({
          perWalletSlotOutflowCap: "900000",
          globalSlotOutflowCap: "1000000",
          perWalletRollingOutflowCap: "1000000",
          globalRollingOutflowCap: "2000000",
          perWalletUtcDayOutflowCap: "1000000",
          globalUtcDayOutflowCap: "2000000",
        }),
        transitions: [
          {
            kind: "claim",
            slot: 500,
            timestampMs: beforeMidnight,
            actor: "MidnightAttacker",
            outflow: leg.toString(),
            after: toRawState(s1),
          },
          {
            kind: "claim",
            slot: 505,
            timestampMs: afterMidnight,
            actor: "MidnightAttacker",
            outflow: leg.toString(),
            after: toRawState(s2),
          },
        ],
      };
    },
    expectedCodes: [
      "per-wallet-rolling-outflow-exceeded",
      "utc-midnight-straddle-outflow-exceeded",
    ],
  },
];
