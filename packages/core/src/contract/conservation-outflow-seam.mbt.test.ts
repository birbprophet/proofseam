import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkTapeRuns, type Tape } from "../tape-replay.fake.ts";

type Input = C.ConservationOutflowInput;
type State = C.PoolAccountingState;
type Transition = C.ConservationTransition;
type Code = C.ConservationOutflowViolationCode;

const UTC_DAY_MS = 86_400_000;
const BASE_MIDNIGHT_MS = 1_780_272_000_000;
const BIG_BASE = 10_000_000_000_000_000_000n;
const MAX_U128 = (1n << 128n) - 1n;

const maxBig = (a: bigint, b: bigint): bigint => (a >= b ? a : b);

interface SimState {
  readonly vault: bigint;
  readonly trackedVault: bigint;
  readonly hardReserve: bigint;
  readonly owed: bigint;
  readonly fees: bigint;
  readonly peakPayout: bigint;
  readonly cuts: bigint;
  readonly totalStakes: bigint;
  readonly sponsorVault: bigint;
}

const toRawState = (s: SimState): State => ({
  vault: s.vault.toString(),
  trackedVault: s.trackedVault.toString(),
  hardReserve: s.hardReserve.toString(),
  owed: s.owed.toString(),
  fees: s.fees.toString(),
  peakPayout: s.peakPayout.toString(),
  cuts: s.cuts.toString(),
  totalStakes: s.totalStakes.toString(),
  sponsorVault: s.sponsorVault.toString(),
});

const evaluateChecked = (input: Input): C.ConservationOutflowVerdict => {
  const v = C.evaluateConservationOutflow(input);
  const json = S.encodeSync(S.fromJsonString(C.ConservationOutflowInput))(
    input
  );
  assert.deepStrictEqual(C.evaluateConservationOutflowJson(json), v);
  assert.isTrue(
    Result.isSuccess(S.decodeResult(C.ConservationOutflowVerdict)(v))
  );
  assert.strictEqual(v.accepted, v.findings.length === 0);
  return v;
};

const codesOf = (v: C.ConservationOutflowVerdict): ReadonlyArray<Code> =>
  Arr.sort(Arr.dedupe(Arr.map(v.findings, (f) => f.code)), Order.String);

const basePolicy = (
  overrides?: Partial<C.OutflowCapPolicy>
): C.OutflowCapPolicy => ({
  rollingWindowMs: UTC_DAY_MS,
  perWalletSlotOutflowCap: "500000",
  globalSlotOutflowCap: "800000",
  perWalletSlotOpCap: 3,
  globalSlotOpCap: 5,
  perWalletRollingOutflowCap: "1000000",
  globalRollingOutflowCap: "1500000",
  perWalletRollingOpCap: 10,
  globalRollingOpCap: 20,
  perWalletUtcDayOutflowCap: "1000000",
  globalUtcDayOutflowCap: "1500000",
  sponsorPerWalletSlotCap: "10000",
  sponsorGlobalSlotCap: "20000",
  sponsorPerWalletRollingCap: "25000",
  sponsorGlobalRollingCap: "50000",
  ...overrides,
});

const genValidScenario = (t: Tape): Input => {
  const liquidity = BIG_BASE + BigInt(t.int(5_000_000, 20_000_000));
  let st: SimState = {
    vault: liquidity,
    trackedVault: liquidity,
    hardReserve: 0n,
    owed: 0n,
    fees: 0n,
    peakPayout: 0n,
    cuts: 0n,
    totalStakes: 0n,
    sponsorVault: 1_000_000n,
  };
  const initialState = toRawState(st);
  const transitions: Array<Transition> = [];
  let slot = 100_000 + t.int(0, 1000);
  let ts = BASE_MIDNIGHT_MS + t.int(1000, 50_000);
  const steps = t.int(4, 10);
  const actors = ["WalletAlpha", "WalletBeta"] as const;

  for (let i = 0; i < steps; i += 1) {
    slot += t.int(1, 5);
    ts += t.int(1_000, 60_000);
    const actor = Arr.getUnsafe(actors, t.int(0, actors.length - 1));
    const pick = t.int(0, 5);
    if (pick === 0) {
      const donation = BigInt(t.int(1, 500_000));
      st = { ...st, vault: st.vault + donation };
      transitions.push({
        kind: "donateVault",
        slot,
        timestampMs: ts,
        actor: "AttackerDonor",
        inflow: donation.toString(),
        after: toRawState(st),
      });
    } else if (pick === 1 || st.totalStakes === 0n) {
      const stake = BigInt(t.int(10_000, 100_000));
      const payout = BigInt(t.int(5_000, 180_000));
      const cut = BigInt(t.int(100, 5_000));
      const nextPeak = st.peakPayout + payout;
      const nextCuts = st.cuts + cut;
      const nextStakes = st.totalStakes + stake;
      const nextReserve = maxBig(nextPeak + nextCuts, nextStakes);
      st = {
        ...st,
        vault: st.vault + stake,
        trackedVault: st.trackedVault + stake,
        peakPayout: nextPeak,
        cuts: nextCuts,
        totalStakes: nextStakes,
        hardReserve: nextReserve,
      };
      transitions.push({
        kind: "open",
        slot,
        timestampMs: ts,
        actor,
        inflow: stake.toString(),
        after: toRawState(st),
      });
    } else if (pick === 2) {
      const payout = st.peakPayout > 80_000n ? 80_000n : st.peakPayout;
      const fee = st.cuts > 2_000n ? 2_000n : st.cuts;
      const stakeDrop = st.totalStakes > 50_000n ? 50_000n : st.totalStakes;
      const nextPeak = st.peakPayout - payout;
      const nextCuts = st.cuts - fee;
      const nextStakes = st.totalStakes - stakeDrop;
      const nextReserve = maxBig(nextPeak + nextCuts, nextStakes);
      st = {
        ...st,
        peakPayout: nextPeak,
        cuts: nextCuts,
        totalStakes: nextStakes,
        hardReserve: nextReserve,
        owed: st.owed + payout,
        fees: st.fees + fee,
      };
      transitions.push({
        kind: "settle",
        slot,
        timestampMs: ts,
        actor,
        after: toRawState(st),
      });
    } else if (pick === 3 && st.owed > 0n) {
      const claimAmt = st.owed > 40_000n ? 40_000n : st.owed;
      const sponsorCost = 2_000n;
      const sponsorTopUp = t.int(0, 1) === 1 ? BigInt(t.int(1, 5_000)) : 0n;
      st = {
        ...st,
        vault: st.vault - claimAmt,
        trackedVault: st.trackedVault - claimAmt,
        owed: st.owed - claimAmt,
        sponsorVault: st.sponsorVault + sponsorTopUp - sponsorCost,
      };
      transitions.push({
        kind: "claim",
        slot,
        timestampMs: ts,
        actor,
        outflow: claimAmt.toString(),
        expectedOutflow: claimAmt.toString(),
        ...(sponsorTopUp > 0n
          ? { sponsorInflow: sponsorTopUp.toString() }
          : {}),
        sponsorOutflow: sponsorCost.toString(),
        after: toRawState(st),
      });
    } else if (pick === 4) {
      const cashOutAmt = st.totalStakes > 30_000n ? 30_000n : st.totalStakes;
      const nextStakes = st.totalStakes - cashOutAmt;
      const peakDrop = st.peakPayout > cashOutAmt ? cashOutAmt : st.peakPayout;
      const nextPeak = st.peakPayout - peakDrop;
      const nextReserve = maxBig(nextPeak + st.cuts, nextStakes);
      st = {
        ...st,
        vault: st.vault - cashOutAmt,
        trackedVault: st.trackedVault - cashOutAmt,
        totalStakes: nextStakes,
        peakPayout: nextPeak,
        hardReserve: nextReserve,
      };
      transitions.push({
        kind: "cashOut",
        slot,
        timestampMs: ts,
        actor,
        outflow: cashOutAmt.toString(),
        expectedOutflow: cashOutAmt.toString(),
        after: toRawState(st),
      });
    } else {
      const refunded = st.totalStakes;
      st = {
        ...st,
        peakPayout: 0n,
        cuts: 0n,
        totalStakes: 0n,
        hardReserve: 0n,
        owed: st.owed + refunded,
      };
      transitions.push({
        kind: "void",
        slot,
        timestampMs: ts,
        actor,
        after: toRawState(st),
      });
    }
  }

  return {
    schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
    initialState,
    policy: basePolicy(),
    transitions,
  };
};

const makeFreshBase = (): { readonly state: SimState; readonly raw: State } => {
  const state: SimState = {
    vault: BIG_BASE + 5_000_000n,
    trackedVault: BIG_BASE + 5_000_000n,
    hardReserve: 1_000_000n,
    owed: 2_000_000n,
    fees: 100_000n,
    peakPayout: 800_000n,
    cuts: 100_000n,
    totalStakes: 1_000_000n,
    sponsorVault: 100_000n,
  };
  return { state, raw: toRawState(state) };
};

interface AdversarialCase {
  readonly name: string;
  readonly build: (t: Tape) => Input;
  readonly expectedCodes: ReadonlyArray<Code>;
}

const ADVERSARIAL_CASES: ReadonlyArray<AdversarialCase> = [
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

interface PoolSim extends SimState {
  readonly lp: bigint;
  readonly supply: bigint;
  readonly era: number;
  readonly paused: boolean;
  readonly haircut: C.HaircutCurve;
}

const toRawPool = (s: PoolSim): State => ({
  ...toRawState(s),
  lp: s.lp.toString(),
  supply: s.supply.toString(),
  era: s.era,
  paused: s.paused,
  haircut: s.haircut,
});

const poolBase = (overrides?: Partial<PoolSim>): PoolSim => {
  const s: PoolSim = {
    vault: 0n,
    trackedVault: 0n,
    hardReserve: 7_500n,
    owed: 500n,
    fees: 100n,
    peakPayout: 7_000n,
    cuts: 500n,
    totalStakes: 5_000n,
    sponsorVault: 1_000n,
    lp: 2_500n,
    supply: 7_000n,
    era: 1,
    paused: false,
    haircut: { startBps: 5000, maxRateBps: 2000 },
    ...overrides,
  };
  const backing = s.lp + s.hardReserve + s.owed + s.fees;
  return {
    ...s,
    vault: overrides?.vault ?? backing,
    trackedVault: overrides?.trackedVault ?? backing,
  };
};

const NO_BOOK = {
  hardReserve: 0n,
  peakPayout: 0n,
  cuts: 0n,
  totalStakes: 0n,
} as const;

type PoolOp = Omit<Transition, "slot" | "timestampMs" | "actor" | "after">;

const poolInput = (
  initial: State,
  steps: ReadonlyArray<readonly [PoolOp, State]>
): Input => ({
  schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
  initialState: initial,
  policy: basePolicy({
    perWalletSlotOpCap: 50,
    globalSlotOpCap: 50,
    perWalletRollingOpCap: 50,
    globalRollingOpCap: 50,
  }),
  transitions: Arr.map(steps, ([op, after], i) => ({
    ...op,
    slot: 1_000 + i,
    timestampMs: BASE_MIDNIGHT_MS + 1_000 * (i + 1),
    actor: "PoolActor",
    after,
  })),
});

const poolStep = (
  op: PoolOp,
  before: Partial<PoolSim>,
  change: (s: PoolSim) => Partial<PoolSim>
): Input => {
  const prev = poolBase(before);
  return poolInput(toRawPool(prev), [
    [op, toRawPool({ ...prev, ...change(prev) })],
  ]);
};

const pay = (s: PoolSim, amount: bigint) => ({
  vault: s.vault - amount,
  trackedVault: s.trackedVault - amount,
});

const receive = (s: PoolSim, amount: bigint) => pay(s, -amount);

const genPoolScenario = (t: Tape): Input => {
  let st = poolBase({
    ...NO_BOOK,
    lp: 0n,
    supply: 0n,
    owed: 0n,
    fees: 0n,
    era: t.int(0, 3),
  });
  const initial = toRawPool(st);
  const steps: Array<readonly [PoolOp, State]> = [];
  const go = (op: PoolOp, change: Partial<PoolSim>) => {
    st = { ...st, ...change };
    steps.push([op, toRawPool(st)]);
  };
  const deposit = (amount: bigint, declare: boolean) => {
    const minted =
      st.supply === 0n
        ? amount
        : (amount * st.supply) / (st.lp + st.hardReserve);
    go(
      {
        kind: "deposit",
        inflow: amount.toString(),
        ...(declare ? { shares: minted.toString() } : {}),
      },
      {
        ...receive(st, amount),
        lp: st.lp + amount,
        supply: st.supply + minted,
      }
    );
  };
  deposit(BigInt(t.int(20_000, 90_000)), true);
  const stake = BigInt(t.int(1_000, 5_000));
  const reserve = stake + BigInt(t.int(6_000, 15_000));
  go(
    { kind: "open", inflow: stake.toString() },
    {
      ...receive(st, stake),
      lp: st.lp + stake - reserve,
      hardReserve: reserve,
      peakPayout: reserve - 200n,
      cuts: 200n,
      totalStakes: stake,
    }
  );
  go({ kind: "setPaused" }, { paused: true });
  const early = BigInt(t.int(1_000, 5_000));
  const earlyPaid = (early * st.lp) / st.supply;
  go(
    { kind: "exit", shares: early.toString() },
    {
      lp: st.lp - earlyPaid,
      supply: st.supply - early,
      owed: st.owed + earlyPaid,
    }
  );
  go({ kind: "setPaused" }, { paused: false });
  const startBps = t.int(0, 9_999);
  go(
    { kind: "setHaircut" },
    {
      haircut: {
        startBps,
        maxRateBps: t.int(0, Math.min(9_999, 10_000 - startBps)),
      },
    }
  );
  const donated = BigInt(t.int(1, 900));
  go(
    { kind: "donateVault", inflow: donated.toString() },
    { vault: st.vault + donated }
  );
  deposit(BigInt(t.int(1_000, 9_000)), false);
  const base = st.lp + st.hardReserve;
  const used = (st.hardReserve * 10_000n) / base;
  const start = BigInt(st.haircut.startBps);
  const rate =
    used > start
      ? (BigInt(st.haircut.maxRateBps) * (used - start)) / (10_000n - start)
      : 0n;
  const fairBid = BigInt(t.int(100, 60_000));
  const net = fairBid - (fairBid * rate) / 10_000n;
  const available = st.lp + st.hardReserve - 200n;
  const bid = net < available ? net : available;
  const credited = t.int(0, 1) === 1;
  go(
    {
      kind: "cashOut",
      fairBid: fairBid.toString(),
      ...(credited ? {} : { outflow: bid.toString() }),
    },
    {
      ...NO_BOOK,
      ...(credited ? { owed: st.owed + bid } : pay(st, bid)),
      lp: available - bid,
      fees: st.fees + 200n,
    }
  );
  const claimed = st.owed;
  go(
    { kind: "claim", outflow: claimed.toString() },
    { ...pay(st, claimed), owed: 0n }
  );
  if (st.lp > 0n) {
    const lost = st.lp;
    go(
      { kind: "open", inflow: "0" },
      { lp: 0n, hardReserve: lost, peakPayout: lost }
    );
    go(
      { kind: "settle", outflow: lost.toString() },
      { ...pay(st, lost), ...NO_BOOK }
    );
  }
  go({ kind: "restart" }, { supply: 0n, era: st.era + 1 });
  deposit(BigInt(t.int(1, 9_000)), true);
  go(
    { kind: "exit", shares: st.supply.toString() },
    { lp: 0n, supply: 0n, owed: st.owed + st.lp }
  );
  return poolInput(initial, steps);
};

const RESTART_BASE = { ...NO_BOOK, lp: 0n } as const;
const CASH_OUT: PoolOp = { kind: "cashOut", fairBid: "1000", outflow: "900" };
const cashOut =
  (paid: bigint, credited = 0n) =>
  (s: PoolSim) => ({
    ...pay(s, paid),
    ...NO_BOOK,
    lp: s.lp + 7_000n - paid - credited,
    fees: s.fees + 500n,
    owed: s.owed + credited,
  });
const deposited = (amount: bigint, minted: bigint) => (s: PoolSim) => ({
  ...receive(s, amount),
  lp: s.lp + amount,
  supply: s.supply + minted,
});
const exited = (paid: bigint, burned: bigint) => (s: PoolSim) => ({
  lp: s.lp - paid,
  supply: s.supply - burned,
  owed: s.owed + paid,
});
const still = () => ({});

const poolStart = (overrides: Partial<PoolSim>): Input =>
  poolInput(toRawPool(poolBase(overrides)), []);

const withoutFields = (
  op: PoolOp,
  fields: ReadonlyArray<keyof State>,
  side: "both" | "after"
): Input => {
  const strip = (s: State): State => {
    const copy = { ...s };
    for (const field of fields) Reflect.deleteProperty(copy, field);
    return copy;
  };
  const raw = toRawPool(poolBase());
  return poolInput(side === "both" ? strip(raw) : raw, [[op, strip(raw)]]);
};

const POOL_FIELDS = ["lp", "supply", "era", "paused", "haircut"] as const;

const captureOrphanedLp = (): Input => {
  const initial = poolBase({
    ...NO_BOOK,
    lp: 100n,
    supply: 0n,
    owed: 0n,
    fees: 0n,
  });
  const deposit = {
    ...initial,
    ...receive(initial, 1n),
    lp: 101n,
    supply: 1n,
  };
  const exit = { ...deposit, lp: 0n, supply: 0n, owed: 101n };
  const claim = { ...exit, ...pay(exit, 101n), owed: 0n };
  return poolInput(toRawPool(initial), [
    [{ kind: "deposit", inflow: "1", shares: "1" }, toRawPool(deposit)],
    [{ kind: "exit", shares: "1" }, toRawPool(exit)],
    [{ kind: "claim", outflow: "101" }, toRawPool(claim)],
  ]);
};

const blockedUnderSurplus = (op: PoolOp, paused: boolean): Input =>
  poolStep({ ...op, blocked: true }, { paused, vault: 10_700n }, still);

const POOL_ACCEPTED: ReadonlyArray<readonly [string, Input]> = [
  ...Arr.map(
    ["open", "cashOut", "deposit"] as const,
    (kind) =>
      [`pausedBlock:${kind}`, blockedUnderSurplus({ kind }, true)] as const
  ),
  ["exactOfferedBid", poolStep(CASH_OUT, {}, cashOut(900n))],
  [
    "creditedOfferedBid",
    poolStep({ kind: "cashOut", fairBid: "1000" }, {}, cashOut(0n, 900n)),
  ],
  [
    "roundedDownMint",
    poolStep({ kind: "deposit", inflow: "999" }, {}, deposited(999n, 699n)),
  ],
  [
    "roundedDownExit",
    poolStep({ kind: "exit", shares: "999" }, {}, exited(356n, 999n)),
  ],
  [
    "pausedExit",
    poolStep(
      { kind: "exit", shares: "999" },
      { paused: true },
      exited(356n, 999n)
    ),
  ],
  [
    "slopeOneCurve",
    poolStart({ haircut: { startBps: 5000, maxRateBps: 5000 } }),
  ],
];

const POOL_REJECTED: ReadonlyArray<
  readonly [string, Input, ReadonlyArray<string>]
> = [
  [
    "fourthBucketInsolvent",
    poolStart({ vault: 10_599n, trackedVault: 10_599n }),
    ["trackedVault:donation-subsidized-insolvency", "vault:solvency-violation"],
  ],
  [
    "fourthBucketDonationSubsidized",
    poolStart({ trackedVault: 10_599n }),
    ["trackedVault:donation-subsidized-insolvency"],
  ],
  [
    "fourthBucketOverflow",
    poolStart({ lp: MAX_U128, vault: MAX_U128, trackedVault: MAX_U128 }),
    ["lp+hardReserve+owed+fees:integer-overflow"],
  ],
  [
    "steepCurve",
    poolStart({ haircut: { startBps: 9999, maxRateBps: 9999 } }),
    ["haircut:invalid-haircut-curve"],
  ],
  [
    "slopeJustAboveOne",
    poolStart({ haircut: { startBps: 5000, maxRateBps: 5001 } }),
    ["haircut:invalid-haircut-curve"],
  ],
  [
    "startAtCeiling",
    poolStart({ haircut: { startBps: 10_000, maxRateBps: 0 } }),
    ["haircut:invalid-haircut-curve"],
  ],
  [
    "fullRateCurve",
    poolStart({ haircut: { startBps: 0, maxRateBps: 10_000 } }),
    ["haircut:invalid-haircut-curve"],
  ],
  [
    "setSteepHaircut",
    poolStep({ kind: "setHaircut" }, {}, () => ({
      haircut: { startBps: 9999, maxRateBps: 9999 },
    })),
    ["haircut:invalid-haircut-curve"],
  ],
  [
    "overOfferedByOne",
    poolStep({ ...CASH_OUT, outflow: "901" }, {}, cashOut(901n)),
    ["offeredBid:cash-out-over-offered"],
  ],
  [
    "overOfferedThroughOwed",
    poolStep(CASH_OUT, {}, cashOut(900n, 1n)),
    ["offeredBid:cash-out-over-offered"],
  ],
  [
    "bidBeyondAvailableLiquidity",
    poolStep(
      { kind: "cashOut", fairBid: "90000", outflow: "9501" },
      {},
      (s) => ({ ...cashOut(9_501n)(s), lp: 0n })
    ),
    [
      "buckets:pool-conservation-violation",
      "offeredBid:cash-out-over-offered",
      "trackedVault:donation-subsidized-insolvency",
      "vault:solvency-violation",
    ],
  ],
  [
    "zeroBid",
    poolStep({ kind: "cashOut", fairBid: "1000" }, {}, cashOut(0n)),
    ["bid:invalid-pool-transition"],
  ],
  [
    "curveWithoutFairBid",
    poolStep({ kind: "cashOut", outflow: "900" }, {}, cashOut(900n)),
    ["fairBid:invalid-pool-transition"],
  ],
  [
    "cashOutRaisesReserve",
    poolStep(CASH_OUT, {}, (s) => ({
      ...pay(s, 900n),
      hardReserve: s.hardReserve + 1n,
      lp: s.lp - 901n,
    })),
    ["available:invalid-pool-transition"],
  ],
  [
    "cashOutDrainsOwed",
    poolStep(CASH_OUT, {}, (s) => ({
      ...cashOut(900n)(s),
      owed: s.owed - 1n,
      lp: s.lp + 6_101n,
    })),
    ["available:invalid-pool-transition"],
  ],
  [
    "cashOutDrainsFees",
    poolStep(CASH_OUT, {}, (s) => ({
      ...pay(s, 900n),
      fees: s.fees - 1n,
      lp: s.lp - 899n,
    })),
    ["available:invalid-pool-transition"],
  ],
  ...Arr.map(
    [
      ["open", { kind: "open" }, still],
      ["cashOut", CASH_OUT, cashOut(900n)],
      ["deposit", { kind: "deposit", inflow: "1000" }, deposited(1_000n, 700n)],
    ] satisfies ReadonlyArray<
      readonly [string, PoolOp, (s: PoolSim) => Partial<PoolSim>]
    >,
    ([name, op, change]) =>
      [
        `paused:${name}`,
        poolStep(op, { paused: true }, change),
        ["paused:paused-operation"],
      ] as const
  ),
  [
    "overMintedByOne",
    poolStep({ kind: "deposit", inflow: "999" }, {}, deposited(999n, 700n)),
    ["supply:share-conservation-violation"],
  ],
  [
    "overDeclaredMint",
    poolStep(
      { kind: "deposit", inflow: "999", shares: "700" },
      {},
      deposited(999n, 699n)
    ),
    ["shares:share-conservation-violation"],
  ],
  [
    "dustDepositMintsNothing",
    poolStep({ kind: "deposit", inflow: "1" }, {}, deposited(1n, 0n)),
    ["minted:invalid-pool-transition"],
  ],
  [
    "depositIntoEmptyRound",
    poolStep(
      { kind: "deposit", inflow: "50" },
      RESTART_BASE,
      deposited(50n, 0n)
    ),
    ["minted:invalid-pool-transition"],
  ],
  [
    "depositSkimmedToFees",
    poolStep({ kind: "deposit", inflow: "1000" }, {}, (s) => ({
      ...deposited(1_000n, 700n)(s),
      lp: s.lp + 999n,
      fees: s.fees + 1n,
    })),
    ["fees:pool-conservation-violation", "lp:pool-conservation-violation"],
  ],
  [
    "exitOverpaidByOne",
    poolStep({ kind: "exit", shares: "999" }, {}, exited(357n, 999n)),
    ["lp:pool-conservation-violation", "owed:pool-conservation-violation"],
  ],
  [
    "exitWithoutBurn",
    poolStep({ kind: "exit", shares: "999" }, {}, exited(356n, 0n)),
    ["supply:share-conservation-violation"],
  ],
  [
    "exitPaysVaultDirectly",
    poolStep({ kind: "exit", shares: "999", outflow: "356" }, {}, (s) => ({
      ...exited(356n, 999n)(s),
      ...pay(s, 356n),
    })),
    [
      "flow:invalid-pool-transition",
      "trackedVault:donation-subsidized-insolvency",
      "vault:solvency-violation",
    ],
  ],
  [
    "exitBeyondSupply",
    poolStep({ kind: "exit", shares: "7001" }, {}, still),
    ["shares:invalid-pool-transition"],
  ],
  [
    "exitZeroShares",
    poolStep({ kind: "exit", shares: "0" }, {}, still),
    ["shares:invalid-pool-transition"],
  ],
  [
    "exitWithoutShares",
    poolStep({ kind: "exit" }, {}, still),
    ["shares:invalid-pool-transition"],
  ],
  [
    "exitDustPaysNothing",
    poolStep({ kind: "exit", shares: "2" }, {}, exited(0n, 2n)),
    ["exitPaid:invalid-pool-transition"],
  ],
  [
    "exitWholeSupplyUnderReserve",
    poolStep({ kind: "exit", shares: "7000" }, {}, exited(2_500n, 7_000n)),
    ["supply:invalid-pool-transition", "supply:unbacked-supply"],
  ],
  ...Arr.map(
    [
      ["reserved", { lp: 0n }, ["supply:unbacked-supply"]],
      ["liquid", NO_BOOK, ["supply:unbacked-supply"]],
      ["unissued", { ...RESTART_BASE, supply: 0n }, []],
    ] satisfies ReadonlyArray<
      readonly [string, Partial<PoolSim>, ReadonlyArray<string>]
    >,
    ([name, before, extra]) =>
      [
        `restartNonEmptyRound:${name}`,
        poolStep({ kind: "restart" }, before, (s) => ({
          supply: 0n,
          era: s.era + 1,
        })),
        ["emptyRound:invalid-pool-transition", ...extra],
      ] as const
  ),
  ...Arr.map(
    [0, 1, 3],
    (era) =>
      [
        `restartEra:${String(era)}`,
        poolStep({ kind: "restart" }, RESTART_BASE, () => ({
          supply: 0n,
          era,
        })),
        ["era:era-violation"],
      ] as const
  ),
  [
    "restartKeepsStaleShares",
    poolStep({ kind: "restart" }, RESTART_BASE, (s) => ({ era: s.era + 1 })),
    ["supply:share-conservation-violation"],
  ],
  [
    "openMovesGovernance",
    poolStep({ kind: "open" }, {}, () => ({
      supply: 7_001n,
      era: 2,
      paused: true,
      haircut: { startBps: 5000, maxRateBps: 1999 },
    })),
    [
      "era:era-violation",
      "haircut:governance-drift",
      "paused:governance-drift",
      "supply:share-conservation-violation",
    ],
  ],
  [
    "setPausedSmugglesHaircut",
    poolStep({ kind: "setPaused" }, {}, () => ({
      paused: true,
      haircut: { startBps: 0, maxRateBps: 0 },
    })),
    ["haircut:governance-drift"],
  ],
  [
    "setHaircutSmugglesUnpause",
    poolStep({ kind: "setHaircut" }, { paused: true }, () => ({
      paused: false,
      haircut: { startBps: 0, maxRateBps: 0 },
    })),
    ["paused:governance-drift"],
  ],
  [
    "settleMintsOwedFromSlack",
    poolStep(
      { kind: "settle" },
      { vault: 11_000n, trackedVault: 11_000n },
      (s) => ({ owed: s.owed + 1n })
    ),
    ["buckets:pool-conservation-violation"],
  ],
  [
    "openReleasesReserve",
    poolStep({ kind: "open" }, { peakPayout: 6_000n }, (s) => ({
      lp: s.lp + 10n,
      hardReserve: s.hardReserve - 10n,
    })),
    ["hardReserve:pool-conservation-violation"],
  ],
  [
    "openReleasesReserveBehindStake",
    poolStep({ kind: "open", inflow: "50" }, { peakPayout: 6_000n }, (s) => ({
      ...receive(s, 50n),
      lp: s.lp + 51n,
      hardReserve: s.hardReserve - 1n,
    })),
    ["hardReserve:pool-conservation-violation"],
  ],
  [
    "openPaysLpOut",
    poolStep({ kind: "open", outflow: "50" }, {}, (s) => ({
      ...pay(s, 50n),
      lp: s.lp - 50n,
    })),
    ["flow:invalid-pool-transition"],
  ],
  [
    "voidPaysReserveOut",
    poolStep({ kind: "void", outflow: "50" }, {}, (s) => ({
      ...pay(s, 50n),
      hardReserve: s.hardReserve - 50n,
      peakPayout: s.peakPayout - 50n,
    })),
    ["flow:invalid-pool-transition"],
  ],
  ...Arr.flatMap(["settle", "void"] as const, (kind) =>
    Arr.map(
      ["owed", "fees", "lp"] as const,
      (bucket) =>
        [
          `externalInflow:${kind}:${bucket}`,
          poolStep({ kind, inflow: "10" }, {}, (s) => ({
            ...receive(s, 10n),
            [bucket]: s[bucket] + 10n,
          })),
          ["flow:invalid-pool-transition"],
        ] as const
    )
  ),
  [
    "cashOutTakesInflow",
    poolStep({ ...CASH_OUT, inflow: "10" }, {}, (s) => ({
      ...cashOut(900n)(s),
      ...pay(s, 890n),
      lp: s.lp + 6_110n,
    })),
    ["flow:invalid-pool-transition"],
  ],
  [
    "mintPricedOnLpOnly",
    poolStep(
      { kind: "deposit", inflow: "1000" },
      {},
      deposited(1_000n, 2_800n)
    ),
    ["supply:share-conservation-violation"],
  ],
  ...Arr.map(
    [
      ["settle", ["released"]],
      ["void", ["released"]],
      ["open", ["owed"]],
      ["withdrawFee", ["lp", "owed"]],
      ["closeAta", ["lp", "owed"]],
    ] satisfies ReadonlyArray<
      readonly [C.ConservationOpKind, ReadonlyArray<string>]
    >,
    ([kind, accounts]) =>
      [
        `drainsLpToOwed:${kind}`,
        poolStep({ kind }, {}, (s) => ({ lp: 0n, owed: s.owed + s.lp })),
        Arr.map(accounts, (a) => `${a}:pool-conservation-violation`),
      ] as const
  ),
  [
    "claimMovesLpToFees",
    poolStep({ kind: "claim", outflow: "500" }, {}, (s) => ({
      ...pay(s, 500n),
      owed: 0n,
      lp: 0n,
      fees: s.fees + s.lp,
    })),
    ["fees:pool-conservation-violation", "lp:pool-conservation-violation"],
  ],
  [
    "donationReachesLp",
    poolStep({ kind: "donateVault", inflow: "5" }, {}, (s) => ({
      vault: s.vault + 5n,
      lp: s.lp + 1n,
      trackedVault: s.trackedVault,
    })),
    [
      "lp:donated-vault-accounting-drift",
      "trackedVault:donation-subsidized-insolvency",
    ],
  ],
  [
    "blockedOpMovesEra",
    poolStep({ kind: "settle", blocked: true }, {}, () => ({ era: 2 })),
    ["vault:conservation-violation"],
  ],
  [
    "termsOnWrongKind",
    poolStep({ kind: "settle", fairBid: "1" }, {}, still),
    ["terms:invalid-pool-transition"],
  ],
  [
    "sharesOnWrongKind",
    poolStep({ kind: "settle", shares: "1" }, {}, still),
    ["terms:invalid-pool-transition"],
  ],
  [
    "malformedTerms",
    poolStep({ kind: "exit", shares: "1.5" }, {}, still),
    ["shares:invalid-amount"],
  ],
  [
    "negativeLp",
    poolInput({ ...toRawPool(poolBase()), lp: "-1" }, []),
    ["lp:negative-amount"],
  ],
  [
    "exitZeroSupply",
    poolStep(
      { kind: "exit", shares: "1" },
      { ...RESTART_BASE, supply: 0n },
      still
    ),
    ["shares:invalid-pool-transition"],
  ],
  [
    "exitPaysFromVaultSlack",
    poolStep(
      { kind: "exit", shares: "999", outflow: "356" },
      { vault: 11_000n, trackedVault: 11_000n },
      (s) => ({ ...exited(356n, 999n)(s), ...pay(s, 356n) })
    ),
    ["flow:invalid-pool-transition"],
  ],
  [
    "donationMovesLpWithinSlack",
    poolStep(
      { kind: "donateVault", inflow: "5" },
      { vault: 11_000n, trackedVault: 11_000n },
      (s) => ({ vault: s.vault + 5n, lp: s.lp + 1n })
    ),
    ["lp:donated-vault-accounting-drift"],
  ],
  [
    "overOfferedAtFullUtilization",
    poolStep({ ...CASH_OUT, outflow: "801" }, { lp: 0n }, cashOut(801n)),
    ["offeredBid:cash-out-over-offered"],
  ],
  [
    "cashOutOmitsFairBidAndDrainsPool",
    poolStep({ kind: "cashOut" }, {}, (s) => ({
      ...NO_BOOK,
      lp: 0n,
      owed: s.owed + s.lp + s.hardReserve,
    })),
    ["fairBid:invalid-pool-transition"],
  ],
  [
    "zeroSupplyOwnsLp",
    poolStart({ ...NO_BOOK, lp: 100n, supply: 0n }),
    ["supply:unbacked-supply"],
  ],
  [
    "zeroSupplyOwnsReserve",
    poolStart({ lp: 0n, supply: 0n }),
    ["supply:unbacked-supply"],
  ],
  [
    "firstDepositCapturesOrphanedLp",
    captureOrphanedLp(),
    ["supply:unbacked-supply"],
  ],
  [
    "pausedClaimStillLocked",
    blockedUnderSurplus({ kind: "claim" }, true),
    ["vault:donated-vault-lock"],
  ],
  [
    "unpausedOpenClaimsPauseReason",
    blockedUnderSurplus({ kind: "open", blockReason: "paused" }, false),
    ["vault:donated-vault-lock"],
  ],
  ...Arr.map(
    POOL_FIELDS,
    (field) =>
      [
        `missing:${field}`,
        withoutFields({ kind: "settle" }, [field], "both"),
        ["pool:incomplete-pool-state"],
      ] as const
  ),
  ...Arr.map(
    POOL_FIELDS,
    (field) =>
      [
        `dropped:${field}`,
        withoutFields({ kind: "settle" }, [field], "after"),
        ["pool:incomplete-pool-state"],
      ] as const
  ),
  ...Arr.map(
    POOL_FIELDS,
    (field) =>
      [
        `alone:${field}`,
        withoutFields(
          { kind: "settle" },
          Arr.filter(POOL_FIELDS, (other) => other !== field),
          "both"
        ),
        ["pool:incomplete-pool-state"],
      ] as const
  ),
  [
    "poolDroppedMidTrace",
    withoutFields({ kind: "settle" }, POOL_FIELDS, "after"),
    ["pool:incomplete-pool-state"],
  ],
  ...Arr.map(
    [
      { kind: "deposit", inflow: "0" },
      { kind: "exit" },
      { kind: "restart" },
      { kind: "setPaused" },
      { kind: "setHaircut" },
      { kind: "settle", shares: "1" },
      { kind: "cashOut", fairBid: "1" },
      { kind: "restart", blocked: true },
    ] satisfies ReadonlyArray<PoolOp>,
    (op) =>
      [
        `legacyTraceWith:${JSON.stringify(op)}`,
        withoutFields(op, POOL_FIELDS, "both"),
        ["pool:incomplete-pool-state"],
      ] as const
  ),
];

const INEXACT_TOKENS = [
  "5000.0000000000000001",
  "5000.0",
  "5e3",
  "50000e-1",
  "-0",
  "9007199254740993",
] as const;
const INEXACT_KEYS = [
  "startBps",
  "maxRateBps",
  "era",
  String.raw`start\u0042ps`,
  String.raw`\u0065ra`,
] as const;

const INVALID_CURVE_NUMBERS = [
  -1,
  0.5,
  Number.NaN,
  Number.POSITIVE_INFINITY,
  Number.NEGATIVE_INFINITY,
  10_000,
  Number.MAX_SAFE_INTEGER + 1,
] as const;

const NON_OBJECTS: ReadonlyArray<unknown> = [
  null,
  undefined,
  0,
  1n,
  "curve",
  true,
  [],
  {},
];

const unchecked = S.decodeUnknownSync(
  S.declare((_value: unknown): _value is never => true)
);

const MALFORMED_JSON: ReadonlyArray<(raw: string) => string> = [
  () => "",
  () => "[1,2]",
  (s) =>
    Str.replace(
      '"schemaVersion":',
      '"schemaVersion":"bad","schemaVersion":'
    )(s),
  (s) => `${Str.slice(0, -1)(s)},"extra":true}`,
  (s) =>
    Str.replace(
      "conservation-outflow-seam/1",
      "conservation-outflow-seam/2"
    )(s),
];

describe("Conservation, Netted-Reserve & Rolling-Window Outflow Seam MBT", () => {
  it.effect(
    "accepts valid randomized transitions with bigint minor units and unsolicited vault donations",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0286_2001,
          runs: 40,
          gen: genValidScenario,
          prop: (input) =>
            Effect.sync(() => {
              const v1 = evaluateChecked(input);
              assert.isTrue(v1.accepted, JSON.stringify(v1.findings));
              assert.strictEqual(v1.evaluatedOps, input.transitions.length);
              const v2 = evaluateChecked(input);
              assert.strictEqual(v1.verdictDigest, v2.verdictDigest);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "enforces exact half-open rolling-window boundary (W-1 fails, W expires cleanly)",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0286_2002,
          runs: 30,
          gen: (t) => ({
            t0: BASE_MIDNIGHT_MS + t.int(0, UTC_DAY_MS - 1),
            leg: BigInt(t.int(550_000, 750_000)),
          }),
          prop: ({ t0, leg }) =>
            Effect.sync(() => {
              const { state, raw } = makeFreshBase();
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
              const policy = basePolicy({
                perWalletSlotOutflowCap: "900000",
                globalSlotOutflowCap: "1000000",
                perWalletRollingOutflowCap: "1000000",
                globalRollingOutflowCap: "2000000",
                perWalletUtcDayOutflowCap: "1000000",
                globalUtcDayOutflowCap: "2000000",
              });
              const inside = evaluateChecked({
                schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
                initialState: raw,
                policy,
                transitions: [
                  {
                    kind: "claim",
                    slot: 10,
                    timestampMs: t0,
                    actor: "BoundaryWallet",
                    outflow: leg.toString(),
                    after: toRawState(s1),
                  },
                  {
                    kind: "claim",
                    slot: 20,
                    timestampMs: t0 + UTC_DAY_MS - 1,
                    actor: "BoundaryWallet",
                    outflow: leg.toString(),
                    after: toRawState(s2),
                  },
                ],
              });
              assert.isFalse(inside.accepted);
              assert.isTrue(
                codesOf(inside).includes("per-wallet-rolling-outflow-exceeded")
              );
              const expired = evaluateChecked({
                schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
                initialState: raw,
                policy,
                transitions: [
                  {
                    kind: "claim",
                    slot: 10,
                    timestampMs: t0,
                    actor: "BoundaryWallet",
                    outflow: leg.toString(),
                    after: toRawState(s1),
                  },
                  {
                    kind: "claim",
                    slot: 20,
                    timestampMs: t0 + UTC_DAY_MS,
                    actor: "BoundaryWallet",
                    outflow: leg.toString(),
                    after: toRawState(s2),
                  },
                ],
              });
              assert.isTrue(expired.accepted, JSON.stringify(expired.findings));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "refuses rolling windows shorter than 24 hours that would weaken the 24h outflow cap",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0286_2005,
          runs: 24,
          gen: (t) => {
            const mode = t.int(0, 3);
            let shortWindowMs = t.int(1, UTC_DAY_MS - 1);
            if (mode === 0) shortWindowMs = 1;
            else if (mode === 1) shortWindowMs = UTC_DAY_MS - 1;
            else if (mode === 2) shortWindowMs = 1_000;
            return {
              shortWindowMs,
              leg: BigInt(t.int(600_000, 750_000)),
            };
          },
          prop: ({ shortWindowMs, leg }) =>
            Effect.sync(() => {
              const { state, raw } = makeFreshBase();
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
              const shortInput: Input = {
                schemaVersion: C.CONSERVATION_OUTFLOW_SCHEMA_VERSION,
                initialState: raw,
                policy: basePolicy({
                  rollingWindowMs: shortWindowMs,
                  perWalletSlotOutflowCap: "900000",
                  globalSlotOutflowCap: "1000000",
                  perWalletRollingOutflowCap: "1000000",
                  globalRollingOutflowCap: "2000000",
                  perWalletUtcDayOutflowCap: "2000000",
                  globalUtcDayOutflowCap: "2000000",
                }),
                transitions: [
                  {
                    kind: "claim",
                    slot: 900,
                    timestampMs: BASE_MIDNIGHT_MS + 10_000,
                    actor: "WindowShrinkAttacker",
                    outflow: leg.toString(),
                    after: toRawState(s1),
                  },
                  {
                    kind: "claim",
                    slot: 901,
                    timestampMs: BASE_MIDNIGHT_MS + 11_000,
                    actor: "WindowShrinkAttacker",
                    outflow: leg.toString(),
                    after: toRawState(s2),
                  },
                ],
              };
              assert.isTrue(
                Result.isFailure(
                  S.decodeResult(C.OutflowCapPolicy)(shortInput.policy)
                )
              );
              const vDirect = C.evaluateConservationOutflow(shortInput);
              assert.isFalse(vDirect.accepted);
              assert.deepStrictEqual(codesOf(vDirect), ["invalid-input"]);
              assert.isTrue(
                Result.isSuccess(
                  S.decodeResult(C.ConservationOutflowVerdict)(vDirect)
                )
              );
              const vJson = C.evaluateConservationOutflowJson(
                JSON.stringify(shortInput)
              );
              assert.isFalse(vJson.accepted);
              assert.deepStrictEqual(codesOf(vJson), ["invalid-input"]);
              const pinned24h = evaluateChecked({
                ...shortInput,
                policy: {
                  ...shortInput.policy,
                  rollingWindowMs: UTC_DAY_MS,
                },
              });
              assert.isFalse(pinned24h.accepted);
              assert.isTrue(
                codesOf(pinned24h).includes(
                  "per-wallet-rolling-outflow-exceeded"
                )
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "catches every adversarial solvency, dominance, donation-lock, dust, overflow, and cap violation",
    () =>
      checkTapeRuns({
        seed: 0x0286_2003,
        runs: ADVERSARIAL_CASES.length * 2,
        concurrency: 1,
        gen: (t, run) => {
          const c = Arr.getUnsafe(
            ADVERSARIAL_CASES,
            run % ADVERSARIAL_CASES.length
          );
          return { name: c.name, input: c.build(t), expected: c.expectedCodes };
        },
        prop: ({ name, input, expected }) =>
          Effect.sync(() => {
            const v = evaluateChecked(input);
            assert.isFalse(v.accepted, `case ${name} unexpectedly accepted`);
            assert.deepStrictEqual(
              codesOf(v),
              Arr.sort([...expected], Order.String),
              `case ${name}: ${JSON.stringify(v.findings)}`
            );
          }),
      }),
    30_000
  );

  it.effect(
    "accepts LP pool traces that follow the exact mint, exit, haircut, pause, and era model",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0303_2001,
          runs: 40,
          gen: genPoolScenario,
          prop: (input) =>
            Effect.sync(() => {
              const v = evaluateChecked(input);
              assert.isTrue(v.accepted, JSON.stringify(v.findings));
              const bumped = evaluateChecked({
                ...input,
                transitions: [],
                initialState: { ...input.initialState, era: 9 },
              });
              const initial = evaluateChecked({ ...input, transitions: [] });
              assert.notStrictEqual(
                bumped.verdictDigest,
                initial.verdictDigest
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "catches every adversarial LP bucket, share, era, pause, curve, and offered-bid violation",
    () =>
      checkTapeRuns({
        seed: 0x0303_2002,
        runs: POOL_ACCEPTED.length + POOL_REJECTED.length,
        concurrency: 1,
        gen: (_t, run) =>
          Arr.getUnsafe(
            [
              ...Arr.map(
                POOL_ACCEPTED,
                ([name, input]) => [name, input, []] as const
              ),
              ...POOL_REJECTED,
            ],
            run
          ),
        prop: ([name, input, expected]) =>
          Effect.sync(() => {
            const v = evaluateChecked(input);
            assert.deepStrictEqual(
              Arr.sort(
                Arr.dedupe(
                  Arr.map(v.findings, (f) => `${f.account}:${f.code}`)
                ),
                Order.String
              ),
              Arr.sort([...expected], Order.String),
              `case ${name}: ${JSON.stringify(v.findings)}`
            );
          }),
      }),
    30_000
  );

  it.effect(
    "keeps haircut rates bounded, monotone, jump-free, and offered bids within liquidity",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0303_2003,
          runs: 200,
          gen: (t) => {
            const startBps = t.int(0, 9_999);
            const u = t.int(0, 12_000);
            return {
              curve: {
                startBps,
                maxRateBps: t.int(0, Math.min(9_999, 10_000 - startBps)),
              },
              u: BigInt(u),
              v: BigInt(u + t.int(0, 3_000)),
              lp: BigInt(t.int(0, 3)) * BigInt(t.int(0, 1_000_000)),
              reserved: BigInt(t.int(0, 3)) * BigInt(t.int(0, 1_000_000)),
              fairBid: BigInt(t.int(1, 1_000_000)),
              available: BigInt(t.int(1, 1_000_000)),
            };
          },
          prop: ({ curve, u, v, lp, reserved, fairBid, available }) =>
            Effect.sync(() => {
              const max = BigInt(curve.maxRateBps);
              const start = BigInt(curve.startBps);
              const low = C.haircutRateBps({ curve, utilization: u });
              const high = C.haircutRateBps({ curve, utilization: v });
              assert.isTrue(C.isValidHaircutCurve(curve));
              assert.isTrue(low <= high && high <= max);
              assert.isTrue(high <= low + (v - u));
              assert.strictEqual(
                C.haircutRateBps({ curve, utilization: start }),
                0n
              );
              assert.strictEqual(
                C.haircutRateBps({ curve, utilization: 10_000n }),
                max
              );
              assert.strictEqual(
                C.haircutRateBps({ curve, utilization: 10_001n + u }),
                max
              );
              const used = C.utilizationBps({ lp, reserved });
              const base = lp + reserved;
              assert.isTrue(
                base === 0n
                  ? used === 0n
                  : used * base <= reserved * 10_000n &&
                      reserved * 10_000n < (used + 1n) * base
              );
              const cut = C.haircutAmount({ fairBid, rateBps: low });
              assert.isTrue(
                cut * 10_000n <= fairBid * low &&
                  fairBid * low < (cut + 1n) * 10_000n
              );
              const bid = C.offeredBid({ fairBid, rateBps: low, available });
              assert.isTrue(bid > 0n && bid <= available);
              assert.isTrue(bid === available || bid === fairBid - cut);
              assert.isTrue(bid <= fairBid - cut);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "fails closed on every invalid curve number and negative helper amount",
    () =>
      checkTapeRuns({
        seed: 0x0303_2004,
        runs: INVALID_CURVE_NUMBERS.length * 2,
        concurrency: 1,
        gen: (t, run) => {
          const bad = Arr.getUnsafe(
            INVALID_CURVE_NUMBERS,
            run % INVALID_CURVE_NUMBERS.length
          );
          return {
            curve:
              run < INVALID_CURVE_NUMBERS.length
                ? { startBps: bad, maxRateBps: 0 }
                : { startBps: 0, maxRateBps: bad },
            amount: BigInt(t.int(1, 1_000_000)),
          };
        },
        prop: ({ curve, amount }) =>
          Effect.sync(() => {
            assert.isFalse(C.isValidHaircutCurve(curve));
            const rateBps = C.haircutRateBps({ curve, utilization: amount });
            assert.strictEqual(rateBps, 10_000n);
            const offer = (
              fairBid: bigint,
              rate: bigint,
              available: bigint
            ): bigint => C.offeredBid({ fairBid, rateBps: rate, available });
            assert.strictEqual(offer(amount, rateBps, amount), 0n);
            assert.strictEqual(offer(amount, -1n, amount), 0n);
            assert.strictEqual(offer(amount, 10_000n + amount, amount), 0n);
            assert.strictEqual(offer(-amount, 0n, amount), 0n);
            assert.strictEqual(offer(amount, 0n, -amount), 0n);
            assert.strictEqual(
              C.utilizationBps({ lp: -amount, reserved: amount }),
              -1n
            );
            assert.strictEqual(
              C.utilizationBps({ lp: amount, reserved: -1n }),
              -1n
            );
            assert.strictEqual(
              C.haircutRateBps({
                curve: { startBps: 5000, maxRateBps: 2000 },
                utilization: -amount,
              }),
              10_000n
            );
          }),
      }),
    30_000
  );

  it.effect(
    "returns fail-closed helper results without throwing on non-object arguments",
    () =>
      checkTapeRuns({
        seed: 0x0303_2006,
        runs: NON_OBJECTS.length,
        concurrency: 1,
        gen: (t, run) => ({
          bad: Arr.getUnsafe(NON_OBJECTS, run),
          amount: BigInt(t.int(1, 1_000_000)),
        }),
        prop: ({ bad, amount }) =>
          Effect.sync(() => {
            assert.isFalse(C.isValidHaircutCurve(unchecked(bad)));
            assert.strictEqual(C.utilizationBps(unchecked(bad)), -1n);
            assert.strictEqual(C.haircutRateBps(unchecked(bad)), 10_000n);
            assert.strictEqual(C.haircutAmount(unchecked(bad)), 0n);
            assert.strictEqual(C.offeredBid(unchecked(bad)), 0n);
            const rateBps = C.haircutRateBps(
              unchecked({
                curve: bad,
                utilization: 0n,
              })
            );
            assert.strictEqual(rateBps, 10_000n);
            assert.strictEqual(
              C.offeredBid(
                unchecked({
                  fairBid: amount,
                  rateBps,
                  available: amount,
                })
              ),
              0n
            );
            assert.strictEqual(
              C.offeredBid(unchecked({ fairBid: amount, rateBps: 0n })),
              0n
            );
          }),
      }),
    30_000
  );

  it.effect(
    "offers nothing when invalid utilization flows through a valid partial haircut curve",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0303_2007,
          runs: 100,
          gen: (t) => {
            const amount = BigInt(t.int(1, 1_000_000));
            const startBps = t.int(0, 9_999);
            const invalid: ReadonlyArray<unknown> = [
              ...NON_OBJECTS,
              { lp: -amount, reserved: amount },
              { lp: amount, reserved: -amount },
              { lp: -amount, reserved: -amount },
              { lp: Number(amount), reserved: amount },
              { lp: amount },
            ];
            return {
              args: Arr.getUnsafe(invalid, t.int(0, invalid.length - 1)),
              curve: {
                startBps,
                maxRateBps: t.int(0, Math.min(9_999, 10_000 - startBps)),
              },
              amount,
            };
          },
          prop: ({ args, curve, amount }) =>
            Effect.sync(() => {
              assert.isTrue(C.isValidHaircutCurve(curve));
              const offer = (utilization: bigint): bigint =>
                C.offeredBid({
                  fairBid: amount,
                  rateBps: C.haircutRateBps({ curve, utilization }),
                  available: amount,
                });
              assert.strictEqual(offer(C.utilizationBps(unchecked(args))), 0n);
              const full = C.utilizationBps({ lp: 0n, reserved: amount });
              assert.strictEqual(full, 10_000n);
              assert.isTrue(offer(full) > 0n);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "refuses raw JSON pool numbers that are not exact canonical integer tokens",
    () =>
      checkTapeRuns({
        seed: 0x0303_2005,
        runs: INEXACT_TOKENS.length * INEXACT_KEYS.length,
        concurrency: 1,
        gen: (t, run) => ({
          input: genPoolScenario(t),
          token: Arr.getUnsafe(INEXACT_TOKENS, run % INEXACT_TOKENS.length),
          key: Arr.getUnsafe(
            INEXACT_KEYS,
            Math.floor(run / INEXACT_TOKENS.length)
          ),
        }),
        prop: ({ input, token, key }) =>
          Effect.sync(() => {
            const plain = Str.replaceAll(
              String.raw`\u0065`,
              "e"
            )(Str.replaceAll(String.raw`\u0042`, "B")(key));
            const raw = JSON.stringify({
              ...input,
              transitions: [],
              initialState: toRawPool(
                poolBase({ haircut: { startBps: 5000, maxRateBps: 5000 } })
              ),
            });
            const member = new RegExp(`"${plain}":\\d+`, "u");
            assert.match(raw, member);
            assert.isTrue(C.evaluateConservationOutflowJson(raw).accepted);
            const canonical = Str.replace(member, `"${key}" : 1`)(raw);
            assert.isTrue(
              C.evaluateConservationOutflowJson(canonical).accepted
            );
            const v = C.evaluateConservationOutflowJson(
              Str.replace(member, `"${key}" : ${token}`)(raw)
            );
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
          }),
      }),
    30_000
  );

  it.effect(
    "refuses malformed, duplicate-key, and excess-property JSON payloads",
    () =>
      checkTapeRuns({
        seed: 0x0286_2004,
        runs: MALFORMED_JSON.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          input: genValidScenario(t),
          corrupt: Arr.getUnsafe(MALFORMED_JSON, run % MALFORMED_JSON.length),
        }),
        prop: ({ input, corrupt }) =>
          Effect.sync(() => {
            const v = C.evaluateConservationOutflowJson(
              corrupt(JSON.stringify(input))
            );
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
          }),
      }),
    30_000
  );
});
