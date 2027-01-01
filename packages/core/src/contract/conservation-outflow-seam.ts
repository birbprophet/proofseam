import * as Arr from "effect/Array";
import * as Predicate from "effect/Predicate";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { coCapsOps } from "./conservation-outflow-caps.ts";
import { coEvalOps } from "./conservation-outflow-eval.ts";
import { coFindingOps } from "./conservation-outflow-findings.ts";
import {
  type ConservationOpKind,
  type ConservationOutflowFinding,
  type ConservationOutflowVerdict,
  coSchemaOps,
  type FindingContext,
  type HaircutCurve,
  type ParsedPolicy,
  type ParsedState,
  type PoolAccountingState,
  type PooledState,
  type PoolField,
  type PoolStep,
  type RecordedOutflowEvent,
  type Refuse,
} from "./conservation-outflow-schema.ts";
import { parseStrictJson } from "./strict-json.ts";
import { strict } from "./text.ts";

export {
  CONSERVATION_OUTFLOW_SCHEMA_VERSION,
  ConservationOpKind,
  ConservationOutflowFinding,
  ConservationOutflowVerdict,
  ConservationOutflowViolationCode,
  ConservationTransition,
  HaircutCurve,
  PoolAccountingState,
} from "./conservation-outflow-schema.ts";

const sc = coSchemaOps;
const ev = coEvalOps;
const cp = coCapsOps;
const fn = coFindingOps;
const {
  MIN_ROLLING_WINDOW_MS,
  MAX_U128,
  BPS,
  UINT_RE,
  NEG_INT_RE,
  POOL_KEYS,
  LP_FRAME_FIELDS,
  LP_KINDS,
  checkedAdd,
  isPooled,
  poolsEqual,
  bucketTotal,
  isPauseGated,
  buildVerdict,
  refuseInput,
} = sc;

const INVALID_UTILIZATION = -1n;

const RollingWindowMs = S.Int.check(
  S.isGreaterThanOrEqualTo(MIN_ROLLING_WINDOW_MS)
);

export const { OutflowCapPolicy, ConservationOutflowInput } =
  sc.makePolicySchemas(RollingWindowMs);
export type OutflowCapPolicy = typeof OutflowCapPolicy.Type;
export type ConservationOutflowInput = typeof ConservationOutflowInput.Type;

const areAmounts = (...values: ReadonlyArray<unknown>): boolean =>
  Arr.every(values, (value) => typeof value === "bigint" && value >= 0n);

export const isValidHaircutCurve = (curve: HaircutCurve): boolean => {
  if (!Predicate.isObject(curve)) return false;
  const { startBps, maxRateBps } = curve;
  return (
    Number.isSafeInteger(startBps) &&
    Number.isSafeInteger(maxRateBps) &&
    startBps >= 0 &&
    maxRateBps >= 0 &&
    startBps < 10_000 &&
    maxRateBps < 10_000 &&
    maxRateBps <= 10_000 - startBps
  );
};

export const utilizationBps = (args: {
  readonly lp: bigint;
  readonly reserved: bigint;
}): bigint => {
  if (!Predicate.isObject(args)) return INVALID_UTILIZATION;
  const { lp, reserved } = args;
  if (!areAmounts(lp, reserved)) return INVALID_UTILIZATION;
  return lp + reserved === 0n ? 0n : (reserved * BPS) / (lp + reserved);
};

export const haircutRateBps = (args: {
  readonly curve: HaircutCurve;
  readonly utilization: bigint;
}): bigint => {
  if (!Predicate.isObject(args)) return BPS;
  const { curve, utilization } = args;
  if (!isValidHaircutCurve(curve) || !areAmounts(utilization)) return BPS;
  const startBps = BigInt(curve.startBps);
  const clamped = utilization < BPS ? utilization : BPS;
  return clamped <= startBps
    ? 0n
    : (BigInt(curve.maxRateBps) * (clamped - startBps)) / (BPS - startBps);
};

export const haircutAmount = (args: {
  readonly fairBid: bigint;
  readonly rateBps: bigint;
}): bigint => {
  if (!Predicate.isObject(args)) return 0n;
  const { fairBid, rateBps } = args;
  if (!areAmounts(fairBid)) return 0n;
  return !areAmounts(rateBps) || rateBps > BPS
    ? fairBid
    : (fairBid * rateBps) / BPS;
};

export const offeredBid = (args: {
  readonly fairBid: bigint;
  readonly rateBps: bigint;
  readonly available: bigint;
}): bigint => {
  if (!Predicate.isObject(args)) return 0n;
  const { fairBid, rateBps, available } = args;
  if (!areAmounts(fairBid, available)) return 0n;
  const afterHaircut = fairBid - haircutAmount({ fairBid, rateBps });
  return afterHaircut < available ? afterHaircut : available;
};

const parseUintAmount = (
  raw: string,
  ctx: FindingContext,
  account: string,
  push: (f: ConservationOutflowFinding) => void
): bigint | undefined => {
  const ap = fn.makeAmountPushers(ctx, account, push);
  if (NEG_INT_RE.test(raw)) {
    ap.neg(raw, Str.slice(1)(raw));
    return undefined;
  }
  if (!UINT_RE.test(raw)) {
    ap.bad(raw);
    return undefined;
  }
  if (raw.length > 39) {
    ap.overLen(raw);
    return undefined;
  }
  const value = BigInt(raw);
  if (value > MAX_U128) {
    ap.overVal(raw, value);
    return undefined;
  }
  return value;
};

const checkStateInvariants = (
  state: ParsedState,
  ctx: FindingContext,
  push: (f: ConservationOutflowFinding) => void
) => {
  const sp = fn.makeStatePushers(ctx, push);
  const liabilities = fn.computeLiabilities(state, ctx, push);
  const requiredBacking =
    liabilities === undefined || state.pool === undefined
      ? liabilities
      : checkedAdd(
          liabilities,
          state.pool.lp,
          ctx,
          "lp+hardReserve+owed+fees",
          push
        );
  const buckets =
    state.pool === undefined
      ? "hardReserve + owed + fees"
      : "lp + hardReserve + owed + fees";
  if (requiredBacking !== undefined) {
    if (state.vault < requiredBacking)
      sp.solvency(state.vault, requiredBacking, buckets);
    if (state.trackedVault < requiredBacking)
      sp.donationInsolvency(state.trackedVault, requiredBacking, buckets);
  }
  if (state.vault < state.trackedVault)
    sp.vaultShortfall(state.vault, state.trackedVault);
  const settlementNeed = checkedAdd(
    state.peakPayout,
    state.cuts,
    ctx,
    "peakPayout+cuts",
    push
  );
  if (settlementNeed !== undefined) {
    const requiredHardReserve =
      settlementNeed >= state.totalStakes ? settlementNeed : state.totalStakes;
    if (state.hardReserve < requiredHardReserve)
      sp.reserveDom(state.hardReserve, requiredHardReserve);
  }
  if (state.pool === undefined) return;
  const { lp, supply, haircut } = state.pool;
  if (supply === 0n && lp + state.hardReserve > 0n)
    sp.unbackedSupply(lp + state.hardReserve);
  if (!isValidHaircutCurve(haircut)) sp.badHaircut(haircut);
};

const statesEqual = (a: ParsedState, b: ParsedState): boolean =>
  a.vault === b.vault &&
  a.trackedVault === b.trackedVault &&
  fn.nonPoolStatesEqual(a, b) &&
  poolsEqual(a, b);

const expectDeposit = (
  { inflow, shares, prev }: PoolStep,
  refuse: Refuse
): PooledState => {
  const pr = fn.poolRefuseHelpers(refuse);
  const { lp, supply } = prev.pool;
  const base = lp + prev.hardReserve;
  let minted = 0n;
  if (supply === 0n) minted = inflow;
  else if (base > 0n) minted = (inflow * supply) / base;
  if (minted === 0n) pr.zeroMint();
  if (shares !== undefined && shares !== minted)
    pr.badDepositShares(minted, shares);
  return {
    ...prev,
    pool: { ...prev.pool, lp: lp + inflow, supply: supply + minted },
  };
};

const expectExit = (
  { shares, prev }: PoolStep,
  refuse: Refuse
): PooledState | undefined => {
  const pr = fn.poolRefuseHelpers(refuse);
  const { lp, supply } = prev.pool;
  if (shares === undefined || shares === 0n || shares > supply) {
    pr.badExitShares(supply, shares);
    return undefined;
  }
  if (prev.hardReserve > 0n && shares === supply)
    pr.burnAllExit(supply, shares);
  const paid = (shares * lp) / supply;
  if (paid === 0n) pr.zeroExit();
  return {
    ...prev,
    owed: prev.owed + paid,
    pool: { ...prev.pool, lp: lp - paid, supply: supply - shares },
  };
};

const expectRestart = ({ prev }: PoolStep, refuse: Refuse): PooledState => {
  const pr = fn.poolRefuseHelpers(refuse);
  const { lp, supply, era } = prev.pool;
  if (!(lp === 0n && prev.hardReserve === 0n && supply > 0n))
    pr.badRestart(lp, prev.hardReserve, supply);
  return { ...prev, pool: { ...prev.pool, supply: 0n, era: era + 1 } };
};

const checkOfferedBid = (
  { outflow, fairBid, prev, after }: PoolStep,
  refuse: Refuse
) => {
  const pr = fn.poolRefuseHelpers(refuse);
  if (fairBid === undefined) {
    pr.noFairBid();
    return;
  }
  const { lp, haircut } = prev.pool;
  const freed = prev.hardReserve - after.hardReserve;
  const charged = after.fees - prev.fees;
  const credited = after.owed - prev.owed;
  const available = lp + freed - charged;
  if (freed < 0n || charged < 0n || credited < 0n || available < 0n) {
    pr.badBuckets(freed, charged, credited, available);
    return;
  }
  const utilization = utilizationBps({ lp, reserved: prev.hardReserve });
  const rateBps = haircutRateBps({ curve: haircut, utilization });
  const offered = offeredBid({ fairBid, rateBps, available });
  const paid = outflow + credited;
  if (paid === 0n) pr.zeroBid();
  if (paid > offered) pr.overBid(offered, paid);
};

const checkBucketFlow = (
  { inflow, outflow, prev, after }: PoolStep,
  refuse: Refuse
) => {
  const credit = bucketTotal(prev) + inflow;
  const debit = bucketTotal(after) + outflow;
  if (credit !== debit) fn.poolRefuseHelpers(refuse).bucketFlow(credit, debit);
};

const expectPoolState = (
  step: PoolStep,
  refuse: Refuse
): PooledState | undefined =>
  fn.dispatchPoolState(step, refuse, expectDeposit, expectExit, expectRestart);

const INFLOW_KINDS: ReadonlyArray<ConservationOpKind> = [
  "open",
  "deposit",
  "donateVault",
];
const OUTFLOW_KINDS: ReadonlyArray<ConservationOpKind> = [
  "settle",
  "cashOut",
  "claim",
  "withdrawFee",
];
const FROZEN_FIELDS: Readonly<
  Partial<Record<ConservationOpKind, ReadonlyArray<PoolField>>>
> = {
  open: ["owed", "fees"],
  claim: ["lp", "hardReserve", "fees"],
  withdrawFee: ["lp", "hardReserve", "owed"],
  closeAta: ["lp", "hardReserve", "owed", "fees"],
  donateVault: ["lp"],
};

const checkPoolMode = (
  input: ConservationOutflowInput,
  push: (f: ConservationOutflowFinding) => void
) => {
  const states = fn.collectTraceStates(input.initialState, input.transitions);
  const pooled =
    Arr.some(states, ({ state }) =>
      Arr.some(POOL_KEYS, (key) => state[key] !== undefined)
    ) ||
    Arr.some(input.transitions, (op) => LP_KINDS.includes(op.kind)) ||
    Arr.some(
      input.transitions,
      (op) => op.shares !== undefined || op.fairBid !== undefined
    );
  if (!pooled) return;
  for (const { ctx, state } of states) {
    const missing = Arr.filter(POOL_KEYS, (key) => state[key] === undefined);
    if (missing.length > 0)
      fn.pushIncompletePool(ctx, state, missing.length, push);
  }
};

const checkPoolStep = (
  step: PoolStep,
  ctx: FindingContext,
  push: (f: ConservationOutflowFinding) => void
) => {
  const { kind, inflow, outflow, shares, fairBid, prev, after } = step;
  const refuse = fn.makeRefuse(ctx, push);
  const pr = fn.poolRefuseHelpers(refuse);
  const isLpKind = LP_KINDS.includes(kind);
  if (isPauseGated(kind, prev)) pr.paused(kind);
  if (
    (shares !== undefined && kind !== "deposit" && kind !== "exit") ||
    (fairBid !== undefined && kind !== "cashOut")
  )
    pr.badTerms(kind);
  if (
    (inflow > 0n && !INFLOW_KINDS.includes(kind)) ||
    (outflow > 0n && !OUTFLOW_KINDS.includes(kind))
  )
    pr.badFlow(kind, inflow, outflow);
  if (kind === "cashOut") checkOfferedBid(step, refuse);
  if (kind !== "donateVault" && !isLpKind) checkBucketFlow(step, refuse);
  if (
    (kind === "settle" || kind === "void") &&
    (after.pool.lp < prev.pool.lp ||
      after.owed < prev.owed ||
      after.fees < prev.fees)
  )
    pr.badReleased(kind, after.pool.lp, after.owed, after.fees);
  if (kind === "open" && after.hardReserve < prev.hardReserve)
    pr.badOpenHr(prev.hardReserve, after.hardReserve);
  const expected = expectPoolState(step, refuse);
  if (expected === undefined) return;
  const fields: ReadonlyArray<PoolField> = isLpKind
    ? [...POOL_KEYS, ...sc.BUCKET_FIELDS]
    : [...LP_FRAME_FIELDS, ...(FROZEN_FIELDS[kind] ?? [])];
  fn.checkExpectedFields(kind, fields, expected, after, refuse);
};

const checkOutflowCaps = (
  event: RecordedOutflowEvent,
  history: ReadonlyArray<RecordedOutflowEvent>,
  policy: ParsedPolicy,
  account: string,
  push: (f: ConservationOutflowFinding) => void
) => {
  const ctx: FindingContext = {
    opIndex: event.opIndex,
    slot: event.slot,
    timestampMs: event.timestampMs,
    actor: event.actor,
  };
  const { slotGlobal, slotWallet } = cp.checkSlotCaps(
    event,
    history,
    policy,
    ctx,
    account,
    push
  );
  const windowGlobal = Arr.filter(
    history,
    (e) =>
      e.timestampMs <= event.timestampMs &&
      event.timestampMs - e.timestampMs < policy.rollingWindowMs
  );
  const onWalletRollingExceed = (
    walletSpansMidnight: boolean,
    dayWalletOutflow: bigint,
    rollingWalletOutflow: bigint,
    excess: string
  ) => {
    if (
      walletSpansMidnight &&
      dayWalletOutflow <= policy.perWalletRollingOutflowCap
    )
      fn.pushWalletMidnight(
        ctx,
        account,
        policy.perWalletRollingOutflowCap,
        rollingWalletOutflow,
        excess,
        push
      );
  };
  cp.checkRollingAndSponsorCaps({
    event,
    history,
    windowGlobal,
    slotGlobal,
    slotWallet,
    policy,
    ctx,
    account,
    push,
    onWalletRollingExceed,
  });
};

export const evaluateConservationOutflow = (
  raw: ConservationOutflowInput
): ConservationOutflowVerdict => {
  const decoded = S.decodeResult(ConservationOutflowInput)(raw, strict);
  if (Result.isFailure(decoded)) return refuseInput(decoded.failure.message);
  const input = decoded.success;
  const findings: Array<ConservationOutflowFinding> = [];
  const push = (f: ConservationOutflowFinding) => {
    findings.push(f);
  };
  checkPoolMode(input, push);
  if (findings.length > 0) return fn.refusedVerdict(findings);
  const policy = ev.parsePolicy(input.policy, push, parseUintAmount);
  const initialParsed = ev.parseState(
    input.initialState,
    fn.INIT_CTX,
    push,
    parseUintAmount
  );
  if (initialParsed !== undefined)
    checkStateInvariants(initialParsed, fn.INIT_CTX, push);
  if (policy === undefined || initialParsed === undefined)
    return fn.refusedVerdict(findings);

  let prev = initialParsed;
  let finalRaw: PoolAccountingState = input.initialState;
  let prevSlot: number | undefined;
  let prevTimestampMs: number | undefined;
  let totalDonated = 0n;
  let totalOutflow = 0n;
  let totalSponsorOutflow = 0n;
  const history: Array<RecordedOutflowEvent> = [];

  for (const [opIndex, op] of input.transitions.entries()) {
    const ctx: FindingContext = {
      opIndex,
      slot: op.slot,
      timestampMs: op.timestampMs,
      actor: op.actor,
    };
    const lp = fn.makeLoopPushers(ctx, push);
    const account = op.account ?? "vault";
    ev.checkMonotonic(op, prevSlot, prevTimestampMs, ctx, push);
    prevSlot = op.slot;
    prevTimestampMs = op.timestampMs;

    const fields = ev.parseTransitionFields(op, ctx, push, parseUintAmount);
    if (fields === undefined) continue;
    const {
      inflow,
      outflow,
      sponsorInflow,
      sponsorOutflow,
      expectedOutflow,
      shares,
      fairBid,
      after,
    } = fields;

    checkStateInvariants(after, ctx, push);
    const donatedSurplusBefore =
      prev.vault >= prev.trackedVault ? prev.vault - prev.trackedVault : 0n;
    const prevRequired = bucketTotal(prev);

    if (op.blocked === true) {
      if (
        donatedSurplusBefore > 0n &&
        prev.trackedVault >= prevRequired &&
        op.kind !== "donateVault" &&
        !isPauseGated(op.kind, prev)
      )
        lp.donatedLock(account, op.kind, op.blockReason, donatedSurplusBefore);
      if (
        inflow > 0n ||
        outflow > 0n ||
        sponsorInflow > 0n ||
        sponsorOutflow > 0n ||
        !statesEqual(prev, after)
      )
        lp.blockedMutated(
          account,
          inflow,
          outflow,
          sponsorInflow,
          sponsorOutflow
        );
      prev = after;
      finalRaw = op.after;
      continue;
    }

    if (isPooled(prev) && isPooled(after))
      checkPoolStep(
        { kind: op.kind, inflow, outflow, shares, fairBid, prev, after },
        ctx,
        push
      );

    if (op.kind === "donateVault") {
      ev.checkDonateVaultCore({
        prev,
        after,
        inflow,
        outflow,
        sponsorInflow,
        sponsorOutflow,
        ctx,
        push,
      });
      if (after.sponsorVault !== prev.sponsorVault) {
        lp.donateSponsorDrift(prev.sponsorVault, after.sponsorVault);
      }
      totalDonated += inflow;
    } else {
      const vaultPlusIn = checkedAdd(prev.vault, inflow, ctx, "vault", push);
      if (vaultPlusIn !== undefined) {
        if (vaultPlusIn < outflow) lp.vaultExceeds(vaultPlusIn, outflow);
        else {
          const expectedVault = vaultPlusIn - outflow;
          if (after.vault < expectedVault)
            lp.vaultLoss(expectedVault, after.vault);
          else if (after.vault > expectedVault)
            lp.vaultSurplus(expectedVault, after.vault);
        }
      }
      ev.checkTrackedAndKindConservation({
        op,
        prev,
        after,
        inflow,
        outflow,
        expectedOutflow,
        account,
        ctx,
        push,
      });
      if (
        (prev.sponsorVault === undefined) !==
        (after.sponsorVault === undefined)
      )
        lp.sponsorPresence(prev.sponsorVault, after.sponsorVault);
      else if (prev.sponsorVault === undefined) {
        if (sponsorInflow > 0n || sponsorOutflow > 0n)
          lp.sponsorMissing(sponsorInflow, sponsorOutflow);
      } else if (after.sponsorVault !== undefined) {
        const sponsorPlusIn = checkedAdd(
          prev.sponsorVault,
          sponsorInflow,
          ctx,
          "sponsorVault",
          push
        );
        if (sponsorPlusIn !== undefined) {
          if (sponsorOutflow > sponsorPlusIn)
            lp.sponsorUnderflow(sponsorPlusIn, sponsorOutflow);
          else {
            const expectedSponsor = sponsorPlusIn - sponsorOutflow;
            if (after.sponsorVault < expectedSponsor)
              lp.sponsorLoss(expectedSponsor, after.sponsorVault);
            else if (after.sponsorVault > expectedSponsor)
              lp.sponsorGain(expectedSponsor, after.sponsorVault);
          }
        }
      }
      totalOutflow += outflow;
      totalSponsorOutflow += sponsorOutflow;
      if (fn.isOutflowOp(op.kind, outflow, sponsorOutflow)) {
        const event = fn.makeOutflowEvent(opIndex, op, outflow, sponsorOutflow);
        history.push(event);
        checkOutflowCaps(event, history, policy, account, push);
      }
    }
    prev = after;
    finalRaw = op.after;
  }

  return buildVerdict({
    evaluatedOps: input.transitions.length,
    finalState: finalRaw,
    totalDonated,
    totalOutflow,
    totalSponsorOutflow,
    findings,
  });
};

const inexactInteger = (raw: string): string | undefined => {
  for (const [, name = "", token] of Str.matchAll(
    sc.JSON_STRING_OR_NUMBER_MEMBER_RE
  )(raw)) {
    if (token === undefined || UINT_RE.test(token)) continue;
    const key = parseStrictJson(name);
    if (Result.isFailure(key) || sc.EXACT_JSON_KEYS.includes(key.success))
      return token;
  }
  return undefined;
};

export const evaluateConservationOutflowJson = (
  raw: string
): ConservationOutflowVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return refuseInput(parsed.failure.message);
  const inexact = inexactInteger(raw);
  if (inexact !== undefined)
    return refuseInput(
      `Number ${inexact} is not a canonical integer for an exact pool field`
    );
  const decoded = S.decodeUnknownResult(ConservationOutflowInput)(
    parsed.success,
    strict
  );
  return Result.isFailure(decoded)
    ? refuseInput(
        `Invalid conservation-outflow seam input: ${decoded.failure.message}`
      )
    : evaluateConservationOutflow(decoded.success);
};
