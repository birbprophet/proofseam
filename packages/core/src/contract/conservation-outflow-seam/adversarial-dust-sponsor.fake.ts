import * as C from "@proofseam/core/contract";

import {
  BASE_MIDNIGHT_MS,
  basePolicy,
  makeFreshBase,
  MAX_U128,
  toRawState,
  UTC_DAY_MS,
  type AdversarialCase,
  type SimState,
} from "./fixtures.fake.ts";

export const ADVERSARIAL_DUST_SPONSOR_CASES: ReadonlyArray<AdversarialCase> = [
  {
    name: "roundingDustLeakSingleMinorUnit",
    build: () => {
      const { state, raw } = makeFreshBase();
      const claimAmt = 100_000n;
      const leaked: SimState = {
        ...state,
        vault: state.vault - claimAmt - 1n,
        trackedVault: state.trackedVault - claimAmt - 1n,
        owed: state.owed - claimAmt,
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: raw,
        policy: basePolicy(),
        transitions: [
          {
            kind: "claim",
            slot: 600,
            timestampMs: BASE_MIDNIGHT_MS + 10_000,
            actor: "DustUser",
            outflow: claimAmt.toString(),
            expectedOutflow: claimAmt.toString(),
            after: toRawState(leaked),
          },
        ],
      };
    },
    expectedCodes: ["rounding-dust-leak"],
  },
  {
    name: "expectedOutflowOverpaymentDustLeak",
    build: () => {
      const { state, raw } = makeFreshBase();
      const paid = 100_001n;
      const after: SimState = {
        ...state,
        vault: state.vault - paid,
        trackedVault: state.trackedVault - paid,
        owed: state.owed - paid,
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: raw,
        policy: basePolicy(),
        transitions: [
          {
            kind: "claim",
            slot: 601,
            timestampMs: BASE_MIDNIGHT_MS + 10_000,
            actor: "DustUser",
            outflow: paid.toString(),
            expectedOutflow: "100000",
            after: toRawState(after),
          },
        ],
      };
    },
    expectedCodes: ["rounding-dust-leak"],
  },
  {
    name: "negativeBigIntAmount",
    build: () => {
      const { raw } = makeFreshBase();
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: { ...raw, fees: "-1" },
        policy: basePolicy(),
        transitions: [],
      };
    },
    expectedCodes: ["negative-amount"],
  },
  {
    name: "overflowBigIntAmount",
    build: () => {
      const { raw } = makeFreshBase();
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: { ...raw, vault: (MAX_U128 + 1n).toString() },
        policy: basePolicy(),
        transitions: [],
      };
    },
    expectedCodes: ["integer-overflow"],
  },
  {
    name: "malformedFloatMoneyString",
    build: () => {
      const { raw } = makeFreshBase();
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: { ...raw, vault: "1000.50" },
        policy: basePolicy(),
        transitions: [],
      };
    },
    expectedCodes: ["invalid-amount"],
  },
  {
    name: "nonMonotonicSlotAndTimestamp",
    build: () => {
      const { state, raw } = makeFreshBase();
      const s1: SimState = { ...state, vault: state.vault + 10n };
      const s2: SimState = { ...s1, vault: s1.vault + 10n };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: raw,
        policy: basePolicy(),
        transitions: [
          {
            kind: "donateVault",
            slot: 500,
            timestampMs: BASE_MIDNIGHT_MS + 20_000,
            actor: "Donor",
            inflow: "10",
            after: toRawState(s1),
          },
          {
            kind: "donateVault",
            slot: 499,
            timestampMs: BASE_MIDNIGHT_MS + 19_999,
            actor: "Donor",
            inflow: "10",
            after: toRawState(s2),
          },
        ],
      };
    },
    expectedCodes: ["non-monotonic-slot", "non-monotonic-timestamp"],
  },
  {
    name: "withdrawFeeDoubleSpend",
    build: () => {
      const { state, raw } = makeFreshBase();
      const feeAmt = 50_000n;
      const badAfter: SimState = {
        ...state,
        vault: state.vault - feeAmt,
        trackedVault: state.trackedVault - feeAmt,
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: raw,
        policy: basePolicy(),
        transitions: [
          {
            kind: "withdrawFee",
            slot: 700,
            timestampMs: BASE_MIDNIGHT_MS + 10_000,
            actor: "FeeCollector",
            outflow: feeAmt.toString(),
            after: toRawState(badAfter),
          },
        ],
      };
    },
    expectedCodes: ["conservation-violation"],
  },
  {
    name: "sponsorMidnightStraddleDrain3879",
    build: () => {
      const { state, raw } = makeFreshBase();
      const leg = 15_000n;
      const beforeMidnight = BASE_MIDNIGHT_MS + UTC_DAY_MS - 1_000;
      const afterMidnight = BASE_MIDNIGHT_MS + UTC_DAY_MS + 1_000;
      const s1: SimState = { ...state, sponsorVault: state.sponsorVault - leg };
      const s2: SimState = { ...s1, sponsorVault: s1.sponsorVault - leg };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: raw,
        policy: basePolicy({
          sponsorPerWalletSlotCap: "20000",
          sponsorGlobalSlotCap: "40000",
          sponsorPerWalletRollingCap: "25000",
          sponsorGlobalRollingCap: "50000",
        }),
        transitions: [
          {
            kind: "closeAta",
            slot: 800,
            timestampMs: beforeMidnight,
            actor: "SponsorDrainer",
            sponsorOutflow: leg.toString(),
            after: toRawState(s1),
          },
          {
            kind: "closeAta",
            slot: 805,
            timestampMs: afterMidnight,
            actor: "SponsorDrainer",
            sponsorOutflow: leg.toString(),
            after: toRawState(s2),
          },
        ],
      };
    },
    expectedCodes: [
      "sponsor-outflow-cap-exceeded",
      "utc-midnight-straddle-outflow-exceeded",
    ],
  },
  {
    name: "vaultOnlySingleMinorUnitDustLeak",
    build: () => {
      const { state } = makeFreshBase();
      const withSurplus: SimState = { ...state, vault: state.vault + 100n };
      const claimAmt = 100_000n;
      const skimmed: SimState = {
        ...withSurplus,
        vault: withSurplus.vault - claimAmt - 1n,
        trackedVault: withSurplus.trackedVault - claimAmt,
        owed: withSurplus.owed - claimAmt,
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: toRawState(withSurplus),
        policy: basePolicy(),
        transitions: [
          {
            kind: "claim",
            slot: 810,
            timestampMs: BASE_MIDNIGHT_MS + 10_000,
            actor: "VaultSkimmer",
            outflow: claimAmt.toString(),
            expectedOutflow: claimAmt.toString(),
            after: toRawState(skimmed),
          },
        ],
      };
    },
    expectedCodes: ["rounding-dust-leak"],
  },
  {
    name: "donationDrainsSponsorVaultCounterexample",
    build: (t) => {
      const { state } = makeFreshBase();
      const startState: SimState = { ...state, sponsorVault: 10n };
      const donation = BigInt(t.int(1, 50));
      const afterState: SimState = {
        ...startState,
        vault: startState.vault + donation,
        sponsorVault: 0n,
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: toRawState(startState),
        policy: basePolicy(),
        transitions: [
          {
            kind: "donateVault",
            slot: 820,
            timestampMs: BASE_MIDNIGHT_MS + 10_000,
            actor: "AttackerDonor",
            inflow: donation.toString(),
            after: toRawState(afterState),
          },
        ],
      };
    },
    expectedCodes: ["donated-vault-accounting-drift"],
  },
  {
    name: "donationDropsOptionalSponsorVault",
    build: () => {
      const { state, raw } = makeFreshBase();
      const afterWithSponsor = toRawState({
        ...state,
        vault: state.vault + 1n,
      });
      const { sponsorVault: _dropped, ...afterWithoutSponsor } =
        afterWithSponsor;
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: raw,
        policy: basePolicy(),
        transitions: [
          {
            kind: "donateVault",
            slot: 821,
            timestampMs: BASE_MIDNIGHT_MS + 10_000,
            actor: "AttackerDonor",
            inflow: "1",
            after: afterWithoutSponsor,
          },
        ],
      };
    },
    expectedCodes: ["donated-vault-accounting-drift"],
  },
  {
    name: "sponsorVaultUnexpectedIncrease",
    build: (t) => {
      const { state } = makeFreshBase();
      const startState: SimState = { ...state, sponsorVault: 10n };
      const bump = BigInt(t.int(1, 25));
      const afterState: SimState = {
        ...startState,
        sponsorVault: startState.sponsorVault + bump,
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: toRawState(startState),
        policy: basePolicy(),
        transitions: [
          {
            kind: "settle",
            slot: 830,
            timestampMs: BASE_MIDNIGHT_MS + 10_000,
            actor: "SponsorInflator",
            after: toRawState(afterState),
          },
        ],
      };
    },
    expectedCodes: ["conservation-violation"],
  },
  {
    name: "sponsorVaultUnexpectedDecrease",
    build: (t) => {
      const { state } = makeFreshBase();
      const startState: SimState = { ...state, sponsorVault: 100n };
      const leak = BigInt(t.int(1, 25));
      const afterState: SimState = {
        ...startState,
        sponsorVault: startState.sponsorVault - leak,
      };
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: toRawState(startState),
        policy: basePolicy(),
        transitions: [
          {
            kind: "settle",
            slot: 831,
            timestampMs: BASE_MIDNIGHT_MS + 10_000,
            actor: "SponsorSkimmer",
            after: toRawState(afterState),
          },
        ],
      };
    },
    expectedCodes: ["rounding-dust-leak"],
  },
  {
    name: "sponsorVaultDroppedMidTransition",
    build: () => {
      const { raw } = makeFreshBase();
      const { sponsorVault: _dropped, ...afterWithoutSponsor } = raw;
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: raw,
        policy: basePolicy(),
        transitions: [
          {
            kind: "settle",
            slot: 832,
            timestampMs: BASE_MIDNIGHT_MS + 10_000,
            actor: "SponsorDropper",
            after: afterWithoutSponsor,
          },
        ],
      };
    },
    expectedCodes: ["conservation-violation"],
  },
  {
    name: "sponsorVaultIntroducedMidTransition",
    build: () => {
      const { raw } = makeFreshBase();
      const { sponsorVault: _absent, ...beforeWithoutSponsor } = raw;
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: beforeWithoutSponsor,
        policy: basePolicy(),
        transitions: [
          {
            kind: "settle",
            slot: 833,
            timestampMs: BASE_MIDNIGHT_MS + 10_000,
            actor: "SponsorInjector",
            after: raw,
          },
        ],
      };
    },
    expectedCodes: ["conservation-violation"],
  },
  {
    name: "sponsorFlowWithoutSponsorVaultBalances",
    build: () => {
      const { raw } = makeFreshBase();
      const { sponsorVault: _absent, ...withoutSponsor } = raw;
      return {
        schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
        initialState: withoutSponsor,
        policy: basePolicy(),
        transitions: [
          {
            kind: "closeAta",
            slot: 834,
            timestampMs: BASE_MIDNIGHT_MS + 10_000,
            actor: "PhantomSponsor",
            sponsorOutflow: "10",
            after: withoutSponsor,
          },
        ],
      };
    },
    expectedCodes: ["conservation-violation"],
  },
];
