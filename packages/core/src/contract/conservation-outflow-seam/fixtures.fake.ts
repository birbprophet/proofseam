import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import type { Tape } from "../../tape-replay.fake.ts";

export type Input = C.ConservationOutflowInput;
export type State = C.PoolAccountingState;
export type Transition = C.ConservationTransition;
type Code = C.ConservationOutflowViolationCode;

export const UTC_DAY_MS = 86_400_000;
export const BASE_MIDNIGHT_MS = 1_780_272_000_000;
const BIG_BASE = 10_000_000_000_000_000_000n;
export const MAX_U128 = (1n << 128n) - 1n;

const maxBig = (a: bigint, b: bigint): bigint => (a >= b ? a : b);

export interface SimState {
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

export const toRawState = (s: SimState): State => ({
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

export const evaluateChecked = (input: Input): C.ConservationOutflowVerdict => {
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

export const codesOf = (v: C.ConservationOutflowVerdict): ReadonlyArray<Code> =>
  Arr.sort(Arr.dedupe(Arr.map(v.findings, (f) => f.code)), Order.String);

export const basePolicy = (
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

export const genValidScenario = (t: Tape): Input => {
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

export const makeFreshBase = (): {
  readonly state: SimState;
  readonly raw: State;
} => {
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

export interface AdversarialCase {
  readonly name: string;
  readonly build: (t: Tape) => Input;
  readonly expectedCodes: ReadonlyArray<Code>;
}

export const conservationOps = { maxBig };
