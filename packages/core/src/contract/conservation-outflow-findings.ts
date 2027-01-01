import * as Arr from "effect/Array";

import {
  type ConservationOpKind,
  type ConservationOutflowFinding,
  type ConservationOutflowVerdict,
  type ConservationOutflowViolationCode,
  coSchemaOps,
  type FindingContext,
  type HaircutCurve,
  type ParsedState,
  type PoolAccountingState,
  type PooledState,
  type PoolField,
  type PoolStep,
  type RecordedOutflowEvent,
  type Refuse,
} from "./conservation-outflow-schema.ts";
import { canonicalJson } from "./receipt.ts";

const {
  MAX_U128,
  POOL_KEYS,
  FIELD_CODES,
  checkedAdd,
  renderCurve,
  renderFields,
  utcDayOf,
  buildVerdict,
} = coSchemaOps;

const pushF = (
  push: (f: ConservationOutflowFinding) => void,
  ctx: FindingContext,
  account: string,
  expected: string,
  actual: string,
  excess: string,
  code: ConservationOutflowViolationCode,
  message: string
): void => push({ ...ctx, account, expected, actual, excess, code, message });

const makeAmountPushers = (
  ctx: FindingContext,
  account: string,
  push: (f: ConservationOutflowFinding) => void
) => ({
  neg: (raw: string, mag: string) =>
    pushF(
      push,
      ctx,
      account,
      ">= 0",
      raw,
      mag,
      "negative-amount",
      `Negative exact integer amount ${raw} for ${account}`
    ),
  bad: (raw: string) =>
    pushF(
      push,
      ctx,
      account,
      "canonical unsigned integer string",
      raw,
      "0",
      "invalid-amount",
      `Malformed exact integer amount ${raw} for ${account}`
    ),
  overLen: (raw: string) =>
    pushF(
      push,
      ctx,
      account,
      `<= ${MAX_U128.toString()}`,
      raw,
      "overflow",
      "integer-overflow",
      `Unsigned integer amount exceeds u128 ceiling for ${account}`
    ),
  overVal: (raw: string, value: bigint) =>
    pushF(
      push,
      ctx,
      account,
      `<= ${MAX_U128.toString()}`,
      raw,
      (value - MAX_U128).toString(),
      "integer-overflow",
      `Unsigned integer amount ${raw} exceeds u128 ceiling for ${account}`
    ),
});

const makeStatePushers = (
  ctx: FindingContext,
  push: (f: ConservationOutflowFinding) => void
) => ({
  solvency: (vault: bigint, req: bigint, buckets: string) =>
    pushF(
      push,
      ctx,
      "vault",
      req.toString(),
      vault.toString(),
      (req - vault).toString(),
      "solvency-violation",
      `Vault balance is below ${buckets}`
    ),
  donationInsolvency: (tracked: bigint, req: bigint, buckets: string) =>
    pushF(
      push,
      ctx,
      "trackedVault",
      req.toString(),
      tracked.toString(),
      (req - tracked).toString(),
      "donation-subsidized-insolvency",
      `Tracked vault balance is below ${buckets} without relying on unsolicited donations`
    ),
  vaultShortfall: (vault: bigint, tracked: bigint) =>
    pushF(
      push,
      ctx,
      "vault",
      tracked.toString(),
      vault.toString(),
      (tracked - vault).toString(),
      "vault-shortfall",
      "Actual vault balance fell below tracked ledger vault balance"
    ),
  reserveDom: (hr: bigint, req: bigint) =>
    pushF(
      push,
      ctx,
      "hardReserve",
      req.toString(),
      hr.toString(),
      (req - hr).toString(),
      "reserve-dominance-violation",
      "hardReserve fell below max(peakPayout + cuts, totalStakes) void-vs-settlement dominance bound"
    ),
  unbackedSupply: (assets: bigint) =>
    pushF(
      push,
      ctx,
      "supply",
      "> 0 while lp + hardReserve > 0",
      "0",
      assets.toString(),
      "unbacked-supply",
      "Pool holds LP or reserve assets that no share owns"
    ),
  badHaircut: (haircut: HaircutCurve) =>
    pushF(
      push,
      ctx,
      "haircut",
      "startBps < 10000, maxRateBps < 10000, maxRateBps <= 10000 - startBps",
      renderCurve(haircut),
      "0",
      "invalid-haircut-curve",
      "Haircut curve is out of range or steeper than slope one"
    ),
});

const poolRefuseHelpers = (refuse: Refuse) => ({
  zeroMint: () =>
    refuse(
      "minted",
      "> 0",
      "0",
      "invalid-pool-transition",
      "Deposit must mint a positive share amount"
    ),
  badDepositShares: (minted: bigint, shares: bigint) =>
    refuse(
      "shares",
      minted.toString(),
      shares.toString(),
      "share-conservation-violation",
      "Declared deposit shares differ from the exact rounded-down mint"
    ),
  badExitShares: (supply: bigint, shares: bigint | undefined) =>
    refuse(
      "shares",
      `1..${supply.toString()}`,
      shares === undefined ? "<absent>" : shares.toString(),
      "invalid-pool-transition",
      "Exit shares must be declared, positive and covered by supply"
    ),
  burnAllExit: (supply: bigint, shares: bigint) =>
    refuse(
      "supply",
      `< ${supply.toString()}`,
      shares.toString(),
      "invalid-pool-transition",
      "Exit cannot burn the whole supply while reserves are outstanding"
    ),
  zeroExit: () =>
    refuse(
      "exitPaid",
      "> 0",
      "0",
      "invalid-pool-transition",
      "Exit must pay a positive amount"
    ),
  badRestart: (lp: bigint, hr: bigint, supply: bigint) =>
    refuse(
      "emptyRound",
      "lp = 0, hardReserve = 0, supply > 0",
      canonicalJson([lp.toString(), hr.toString(), supply.toString()]),
      "invalid-pool-transition",
      "Restart requires an empty round"
    ),
  noFairBid: () =>
    refuse(
      "fairBid",
      "fairBid present",
      "<absent>",
      "invalid-pool-transition",
      "Pool cash-out must declare its fair bid"
    ),
  badBuckets: (
    freed: bigint,
    charged: bigint,
    credited: bigint,
    available: bigint
  ) =>
    refuse(
      "available",
      "freed reserve, charged fees, credited cash and available all >= 0",
      canonicalJson([
        freed.toString(),
        charged.toString(),
        credited.toString(),
        available.toString(),
      ]),
      "invalid-pool-transition",
      "Cash-out moved a pool bucket in the wrong direction"
    ),
  zeroBid: () =>
    refuse(
      "bid",
      "> 0",
      "0",
      "invalid-pool-transition",
      "Cash-out must pay a positive bid"
    ),
  overBid: (offered: bigint, paid: bigint) =>
    refuse(
      "offeredBid",
      `<= ${offered.toString()}`,
      paid.toString(),
      "cash-out-over-offered",
      "Cash-out paid or credited more than the haircut offered bid",
      paid - offered
    ),
  bucketFlow: (credit: bigint, debit: bigint) =>
    refuse(
      "buckets",
      credit.toString(),
      debit.toString(),
      "pool-conservation-violation",
      "Pool buckets did not move by exactly inflow minus outflow",
      credit > debit ? credit - debit : debit - credit
    ),
  paused: (kind: ConservationOpKind) =>
    refuse(
      "paused",
      "false",
      "true",
      "paused-operation",
      `Operation ${kind} executed while the pool was paused`
    ),
  badTerms: (kind: ConservationOpKind) =>
    refuse(
      "terms",
      "shares only on deposit or exit, fairBid only on cashOut",
      kind,
      "invalid-pool-transition",
      "Transition declared terms its kind does not check"
    ),
  badFlow: (kind: ConservationOpKind, inflow: bigint, outflow: bigint) =>
    refuse(
      "flow",
      "inflow only on open, deposit or donateVault; outflow only on settle, cashOut, claim or withdrawFee",
      canonicalJson([inflow.toString(), outflow.toString()]),
      "invalid-pool-transition",
      `Operation ${kind} declared a vault flow it cannot make`
    ),
  badReleased: (
    kind: ConservationOpKind,
    lp: bigint,
    owed: bigint,
    fees: bigint
  ) =>
    refuse(
      "released",
      "lp, owed and fees never fall",
      canonicalJson([lp.toString(), owed.toString(), fees.toString()]),
      "pool-conservation-violation",
      `Operation ${kind} must be funded only by released reserve`
    ),
  badOpenHr: (prevHr: bigint, afterHr: bigint) =>
    refuse(
      "hardReserve",
      `>= ${prevHr.toString()}`,
      afterHr.toString(),
      "pool-conservation-violation",
      "Opening a position cannot release reserve",
      prevHr - afterHr
    ),
});

const collectTraceStates = (
  initialState: PoolAccountingState,
  transitions: ReadonlyArray<{
    readonly slot: number;
    readonly timestampMs: number;
    readonly actor: string;
    readonly after: PoolAccountingState;
  }>
) => [
  {
    ctx: { opIndex: -1, slot: 0, timestampMs: 0, actor: "<initial>" },
    state: initialState,
  },
  ...Arr.map(transitions, (op, opIndex) => ({
    ctx: {
      opIndex,
      slot: op.slot,
      timestampMs: op.timestampMs,
      actor: op.actor,
    },
    state: op.after,
  })),
];

const pushIncompletePool = (
  ctx: FindingContext,
  state: PoolAccountingState,
  missingCount: number,
  push: (f: ConservationOutflowFinding) => void
) =>
  pushF(
    push,
    ctx,
    "pool",
    canonicalJson(POOL_KEYS),
    canonicalJson(Arr.filter(POOL_KEYS, (key) => state[key] !== undefined)),
    String(missingCount),
    "incomplete-pool-state",
    "Pool accounting requires every LP field on every state of the trace"
  );

const makeLoopPushers = (
  ctx: FindingContext,
  push: (f: ConservationOutflowFinding) => void
) => ({
  donatedLock: (
    account: string,
    kind: ConservationOpKind,
    blockReason: string | undefined,
    surplus: bigint
  ) =>
    pushF(
      push,
      ctx,
      account,
      "unblocked operation despite vault donation surplus",
      blockReason ?? "blocked",
      surplus.toString(),
      "donated-vault-lock",
      `Protocol locked ${kind} while solvent under external vault donation surplus`
    ),
  blockedMutated: (
    account: string,
    inflow: bigint,
    outflow: bigint,
    sponsorInflow: bigint,
    sponsorOutflow: bigint
  ) =>
    pushF(
      push,
      ctx,
      account,
      "unchanged state and zero flows on blocked op",
      `inflow=${inflow.toString()},outflow=${outflow.toString()},sponsorInflow=${sponsorInflow.toString()},sponsorOutflow=${sponsorOutflow.toString()}`,
      (inflow + outflow + sponsorInflow + sponsorOutflow).toString(),
      "conservation-violation",
      "Blocked operation mutated balances or reported non-zero flows"
    ),
  donateSponsorDrift: (
    prevSv: bigint | undefined,
    afterSv: bigint | undefined
  ) => {
    let diff = 0n;
    if (prevSv !== undefined && afterSv !== undefined)
      diff = afterSv > prevSv ? afterSv - prevSv : prevSv - afterSv;
    pushF(
      push,
      ctx,
      "sponsorVault",
      prevSv === undefined ? "<absent>" : prevSv.toString(),
      afterSv === undefined ? "<absent>" : afterSv.toString(),
      diff.toString(),
      "donated-vault-accounting-drift",
      "External vault donation mutated or dropped sponsorVault accounting"
    );
  },
  vaultExceeds: (vaultPlusIn: bigint, outflow: bigint) =>
    pushF(
      push,
      ctx,
      "vault",
      `<= ${vaultPlusIn.toString()}`,
      outflow.toString(),
      (outflow - vaultPlusIn).toString(),
      "conservation-violation",
      "Outflow exceeds available vault balance"
    ),
  vaultLoss: (expectedVault: bigint, afterVault: bigint) =>
    pushF(
      push,
      ctx,
      "vault",
      expectedVault.toString(),
      afterVault.toString(),
      (expectedVault - afterVault).toString(),
      "rounding-dust-leak",
      "Unaccounted vault balance loss or rounding dust leak"
    ),
  vaultSurplus: (expectedVault: bigint, afterVault: bigint) =>
    pushF(
      push,
      ctx,
      "vault",
      expectedVault.toString(),
      afterVault.toString(),
      (afterVault - expectedVault).toString(),
      "conservation-violation",
      "Unaccounted vault surplus outside explicit donateVault transition"
    ),
  sponsorPresence: (prevSv: bigint | undefined, afterSv: bigint | undefined) =>
    pushF(
      push,
      ctx,
      "sponsorVault",
      prevSv === undefined ? "<absent>" : prevSv.toString(),
      afterSv === undefined ? "<absent>" : afterSv.toString(),
      "0",
      "conservation-violation",
      "Transition changed optional sponsorVault presence between before and after states"
    ),
  sponsorMissing: (sponsorInflow: bigint, sponsorOutflow: bigint) =>
    pushF(
      push,
      ctx,
      "sponsorVault",
      "sponsorVault present on before and after states",
      `sponsorInflow=${sponsorInflow.toString()},sponsorOutflow=${sponsorOutflow.toString()}`,
      (sponsorInflow + sponsorOutflow).toString(),
      "conservation-violation",
      "Declared sponsor flow requires sponsorVault balance on both before and after states"
    ),
  sponsorUnderflow: (sponsorPlusIn: bigint, sponsorOutflow: bigint) =>
    pushF(
      push,
      ctx,
      "sponsorVault",
      `<= ${sponsorPlusIn.toString()}`,
      sponsorOutflow.toString(),
      (sponsorOutflow - sponsorPlusIn).toString(),
      "sponsor-vault-underflow",
      "Sponsor outflow exceeds sponsorVault balance"
    ),
  sponsorLoss: (expectedSponsor: bigint, afterSponsor: bigint) =>
    pushF(
      push,
      ctx,
      "sponsorVault",
      expectedSponsor.toString(),
      afterSponsor.toString(),
      (expectedSponsor - afterSponsor).toString(),
      "rounding-dust-leak",
      "Unaccounted sponsorVault loss beyond declared sponsorOutflow"
    ),
  sponsorGain: (expectedSponsor: bigint, afterSponsor: bigint) =>
    pushF(
      push,
      ctx,
      "sponsorVault",
      expectedSponsor.toString(),
      afterSponsor.toString(),
      (afterSponsor - expectedSponsor).toString(),
      "conservation-violation",
      "Unaccounted sponsorVault increase beyond declared sponsorInflow"
    ),
});

const makeOutflowEvent = (
  opIndex: number,
  op: {
    readonly slot: number;
    readonly timestampMs: number;
    readonly actor: string;
  },
  outflow: bigint,
  sponsorOutflow: bigint
): RecordedOutflowEvent => ({
  opIndex,
  slot: op.slot,
  timestampMs: op.timestampMs,
  utcDay: utcDayOf(op.timestampMs),
  actor: op.actor,
  outflow,
  sponsorOutflow,
});

const pushWalletMidnight = (
  ctx: FindingContext,
  account: string,
  cap: bigint,
  actual: bigint,
  excess: string,
  push: (f: ConservationOutflowFinding) => void
) =>
  pushF(
    push,
    ctx,
    account,
    cap.toString(),
    actual.toString(),
    excess,
    "utc-midnight-straddle-outflow-exceeded",
    `Wallet ${ctx.actor} triggered UTC-midnight rolling-window double-spend`
  );

const nonPoolStatesEqual = (a: ParsedState, b: ParsedState): boolean =>
  a.vault === b.vault &&
  a.trackedVault === b.trackedVault &&
  a.hardReserve === b.hardReserve &&
  a.owed === b.owed &&
  a.fees === b.fees &&
  a.peakPayout === b.peakPayout &&
  a.cuts === b.cuts &&
  a.totalStakes === b.totalStakes &&
  a.sponsorVault === b.sponsorVault;

const INIT_CTX: FindingContext = {
  opIndex: -1,
  slot: 0,
  timestampMs: 0,
  actor: "<initial>",
};

const makeRefuse =
  (
    ctx: FindingContext,
    push: (f: ConservationOutflowFinding) => void
  ): Refuse =>
  (account, expected, actual, code, message, excess = 0n) =>
    push({
      ...ctx,
      account,
      expected,
      actual,
      excess: excess.toString(),
      code,
      message,
    });

const computeLiabilities = (
  state: ParsedState,
  ctx: FindingContext,
  push: (f: ConservationOutflowFinding) => void
): bigint | undefined => {
  const hrPlusOwed = checkedAdd(
    state.hardReserve,
    state.owed,
    ctx,
    "hardReserve+owed",
    push
  );
  return hrPlusOwed === undefined
    ? undefined
    : checkedAdd(hrPlusOwed, state.fees, ctx, "hardReserve+owed+fees", push);
};

const checkExpectedFields = (
  kind: ConservationOpKind,
  fields: ReadonlyArray<PoolField>,
  expected: PooledState,
  after: PooledState,
  refuse: Refuse
): void => {
  const want = renderFields(expected);
  const got = renderFields(after);
  for (const field of fields)
    if (want[field] !== got[field])
      refuse(
        field,
        want[field],
        got[field],
        kind === "donateVault"
          ? "donated-vault-accounting-drift"
          : FIELD_CODES[field],
        `Operation ${kind} left ${field} off its exact expected value`
      );
};

const dispatchPoolState = (
  step: PoolStep,
  refuse: Refuse,
  onDeposit: (s: PoolStep, r: Refuse) => PooledState,
  onExit: (s: PoolStep, r: Refuse) => PooledState | undefined,
  onRestart: (s: PoolStep, r: Refuse) => PooledState
): PooledState | undefined => {
  const { kind, prev, after } = step;
  if (kind === "deposit") return onDeposit(step, refuse);
  if (kind === "exit") return onExit(step, refuse);
  if (kind === "restart") return onRestart(step, refuse);
  if (kind === "setPaused")
    return { ...prev, pool: { ...prev.pool, paused: after.pool.paused } };
  return kind === "setHaircut"
    ? { ...prev, pool: { ...prev.pool, haircut: after.pool.haircut } }
    : prev;
};

const refusedVerdict = (
  findings: ReadonlyArray<ConservationOutflowFinding>
): ConservationOutflowVerdict =>
  buildVerdict({
    evaluatedOps: 0,
    finalState: null,
    totalDonated: 0n,
    totalOutflow: 0n,
    totalSponsorOutflow: 0n,
    findings,
  });

const isOutflowOp = (
  kind: ConservationOpKind,
  outflow: bigint,
  sponsorOutflow: bigint
): boolean =>
  outflow > 0n ||
  sponsorOutflow > 0n ||
  kind === "cashOut" ||
  kind === "claim" ||
  kind === "closeAta";

export const coFindingOps = {
  INIT_CTX,
  makeRefuse,
  computeLiabilities,
  checkExpectedFields,
  dispatchPoolState,
  refusedVerdict,
  isOutflowOp,
  makeAmountPushers,
  makeStatePushers,
  poolRefuseHelpers,
  collectTraceStates,
  pushIncompletePool,
  makeLoopPushers,
  makeOutflowEvent,
  pushWalletMidnight,
  nonPoolStatesEqual,
};
