import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkTapeRuns, type Tape } from "../tape-replay.ts";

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
