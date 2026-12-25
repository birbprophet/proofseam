import * as Arr from "effect/Array";
import * as Predicate from "effect/Predicate";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  WellFormedString as NE,
  Pos,
  strict,
  WellFormedText as Txt,
} from "./text.ts";

export const CONSERVATION_OUTFLOW_SCHEMA_VERSION =
  "conservation-outflow-seam/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B } = S;

const UTC_DAY_MS = 86_400_000;
const MIN_ROLLING_WINDOW_MS = UTC_DAY_MS;
const MAX_U128 = (1n << 128n) - 1n;
const BPS = 10_000n;
const INVALID_UTILIZATION = -1n;
const UINT_RE = /^(?:0|[1-9]\d*)$/u;
const NEG_INT_RE = /^-[1-9]\d*$/u;
const JSON_STRING_OR_NUMBER_MEMBER_RE =
  /("[^"\\]*(?:\\.[^"\\]*)*")(?:\s*:\s*(-?\d[\d.eE+-]*))?/gu;
const EXACT_JSON_KEYS: ReadonlyArray<unknown> = [
  "startBps",
  "maxRateBps",
  "era",
];

const RollingWindowMs = S.Int.check(
  S.isGreaterThanOrEqualTo(MIN_ROLLING_WINDOW_MS)
);

export const HaircutCurve = St({
  startBps: Nat,
  maxRateBps: Nat,
});
export type HaircutCurve = typeof HaircutCurve.Type;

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

export const PoolAccountingState = St({
  vault: NE,
  trackedVault: NE,
  hardReserve: NE,
  owed: NE,
  fees: NE,
  peakPayout: NE,
  cuts: NE,
  totalStakes: NE,
  sponsorVault: Opt(NE),
  lp: Opt(NE),
  supply: Opt(NE),
  era: Opt(Nat),
  paused: Opt(B),
  haircut: Opt(HaircutCurve),
});
export type PoolAccountingState = typeof PoolAccountingState.Type;

export const ConservationOpKind = Lit([
  "open",
  "settle",
  "void",
  "cashOut",
  "claim",
  "closeAta",
  "donateVault",
  "withdrawFee",
  "deposit",
  "exit",
  "restart",
  "setPaused",
  "setHaircut",
]);
export type ConservationOpKind = typeof ConservationOpKind.Type;

export const ConservationTransition = St({
  kind: ConservationOpKind,
  slot: Nat,
  timestampMs: Nat,
  actor: NE,
  account: Opt(NE),
  inflow: Opt(NE),
  outflow: Opt(NE),
  sponsorInflow: Opt(NE),
  sponsorOutflow: Opt(NE),
  expectedOutflow: Opt(NE),
  shares: Opt(NE),
  fairBid: Opt(NE),
  blocked: Opt(B),
  blockReason: Opt(NE),
  after: PoolAccountingState,
});
export type ConservationTransition = typeof ConservationTransition.Type;

export const OutflowCapPolicy = St({
  rollingWindowMs: RollingWindowMs,
  perWalletSlotOutflowCap: NE,
  globalSlotOutflowCap: NE,
  perWalletSlotOpCap: Pos,
  globalSlotOpCap: Pos,
  perWalletRollingOutflowCap: NE,
  globalRollingOutflowCap: NE,
  perWalletRollingOpCap: Pos,
  globalRollingOpCap: Pos,
  perWalletUtcDayOutflowCap: Opt(NE),
  globalUtcDayOutflowCap: Opt(NE),
  sponsorPerWalletSlotCap: Opt(NE),
  sponsorGlobalSlotCap: Opt(NE),
  sponsorPerWalletRollingCap: Opt(NE),
  sponsorGlobalRollingCap: Opt(NE),
});
export type OutflowCapPolicy = typeof OutflowCapPolicy.Type;

export const ConservationOutflowInput = St({
  schemaVersion: L(CONSERVATION_OUTFLOW_SCHEMA_VERSION),
  initialState: PoolAccountingState,
  policy: OutflowCapPolicy,
  transitions: A(ConservationTransition),
});
export type ConservationOutflowInput = typeof ConservationOutflowInput.Type;

export const ConservationOutflowViolationCode = Lit([
  "invalid-input",
  "negative-amount",
  "integer-overflow",
  "invalid-amount",
  "non-monotonic-slot",
  "non-monotonic-timestamp",
  "solvency-violation",
  "donation-subsidized-insolvency",
  "vault-shortfall",
  "reserve-dominance-violation",
  "conservation-violation",
  "rounding-dust-leak",
  "donated-vault-accounting-drift",
  "donated-vault-lock",
  "sponsor-vault-underflow",
  "per-wallet-slot-outflow-exceeded",
  "global-slot-outflow-exceeded",
  "per-wallet-slot-op-cap-exceeded",
  "global-slot-op-cap-exceeded",
  "per-wallet-rolling-outflow-exceeded",
  "global-rolling-outflow-exceeded",
  "per-wallet-rolling-op-cap-exceeded",
  "global-rolling-op-cap-exceeded",
  "utc-midnight-straddle-outflow-exceeded",
  "per-wallet-utc-day-outflow-exceeded",
  "global-utc-day-outflow-exceeded",
  "sponsor-outflow-cap-exceeded",
  "incomplete-pool-state",
  "unbacked-supply",
  "invalid-pool-transition",
  "pool-conservation-violation",
  "share-conservation-violation",
  "era-violation",
  "governance-drift",
  "paused-operation",
  "invalid-haircut-curve",
  "cash-out-over-offered",
]);
export type ConservationOutflowViolationCode =
  typeof ConservationOutflowViolationCode.Type;

export const ConservationOutflowFinding = St({
  opIndex: S.Int.check(S.isGreaterThanOrEqualTo(-1)),
  slot: Nat,
  timestampMs: Nat,
  actor: NE,
  account: NE,
  expected: Txt,
  actual: Txt,
  excess: Txt,
  code: ConservationOutflowViolationCode,
  message: NE,
});
export type ConservationOutflowFinding = typeof ConservationOutflowFinding.Type;

export const ConservationOutflowVerdict = St({
  schemaVersion: L(CONSERVATION_OUTFLOW_SCHEMA_VERSION),
  accepted: B,
  evaluatedOps: Nat,
  finalState: S.NullOr(PoolAccountingState),
  totalDonated: NE,
  totalOutflow: NE,
  totalSponsorOutflow: NE,
  findings: A(ConservationOutflowFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.findings.length === 0)
      ? undefined
      : "accepted iff zero findings"
  )
);
export type ConservationOutflowVerdict = typeof ConservationOutflowVerdict.Type;

interface ParsedPool {
  readonly lp: bigint;
  readonly supply: bigint;
  readonly era: number;
  readonly paused: boolean;
  readonly haircut: HaircutCurve;
}

interface ParsedState {
  readonly vault: bigint;
  readonly trackedVault: bigint;
  readonly hardReserve: bigint;
  readonly owed: bigint;
  readonly fees: bigint;
  readonly peakPayout: bigint;
  readonly cuts: bigint;
  readonly totalStakes: bigint;
  readonly sponsorVault: bigint | undefined;
  readonly pool: ParsedPool | undefined;
}

interface ParsedPolicy {
  readonly rollingWindowMs: number;
  readonly perWalletSlotOutflowCap: bigint;
  readonly globalSlotOutflowCap: bigint;
  readonly perWalletSlotOpCap: number;
  readonly globalSlotOpCap: number;
  readonly perWalletRollingOutflowCap: bigint;
  readonly globalRollingOutflowCap: bigint;
  readonly perWalletRollingOpCap: number;
  readonly globalRollingOpCap: number;
  readonly perWalletUtcDayOutflowCap: bigint | undefined;
  readonly globalUtcDayOutflowCap: bigint | undefined;
  readonly sponsorPerWalletSlotCap: bigint | undefined;
  readonly sponsorGlobalSlotCap: bigint | undefined;
  readonly sponsorPerWalletRollingCap: bigint | undefined;
  readonly sponsorGlobalRollingCap: bigint | undefined;
}

interface RecordedOutflowEvent {
  readonly opIndex: number;
  readonly slot: number;
  readonly timestampMs: number;
  readonly utcDay: number;
  readonly actor: string;
  readonly outflow: bigint;
  readonly sponsorOutflow: bigint;
}

interface FindingContext {
  readonly opIndex: number;
  readonly slot: number;
  readonly timestampMs: number;
  readonly actor: string;
}

const utcDayOf = (timestampMs: number): number =>
  Math.floor(timestampMs / UTC_DAY_MS);

const parseUintAmount = (
  raw: string,
  ctx: FindingContext,
  account: string,
  push: (f: ConservationOutflowFinding) => void
): bigint | undefined => {
  if (NEG_INT_RE.test(raw)) {
    const magnitude = Str.slice(1)(raw);
    push({
      ...ctx,
      account,
      expected: ">= 0",
      actual: raw,
      excess: magnitude,
      code: "negative-amount",
      message: `Negative exact integer amount ${raw} for ${account}`,
    });
    return undefined;
  }
  if (!UINT_RE.test(raw)) {
    push({
      ...ctx,
      account,
      expected: "canonical unsigned integer string",
      actual: raw,
      excess: "0",
      code: "invalid-amount",
      message: `Malformed exact integer amount ${raw} for ${account}`,
    });
    return undefined;
  }
  if (raw.length > 39) {
    push({
      ...ctx,
      account,
      expected: `<= ${MAX_U128.toString()}`,
      actual: raw,
      excess: "overflow",
      code: "integer-overflow",
      message: `Unsigned integer amount exceeds u128 ceiling for ${account}`,
    });
    return undefined;
  }
  const value = BigInt(raw);
  if (value > MAX_U128) {
    push({
      ...ctx,
      account,
      expected: `<= ${MAX_U128.toString()}`,
      actual: raw,
      excess: (value - MAX_U128).toString(),
      code: "integer-overflow",
      message: `Unsigned integer amount ${raw} exceeds u128 ceiling for ${account}`,
    });
    return undefined;
  }
  return value;
};

const checkedAdd = (
  a: bigint,
  b: bigint,
  ctx: FindingContext,
  account: string,
  push: (f: ConservationOutflowFinding) => void
): bigint | undefined => {
  const sum = a + b;
  if (sum > MAX_U128) {
    push({
      ...ctx,
      account,
      expected: `<= ${MAX_U128.toString()}`,
      actual: sum.toString(),
      excess: (sum - MAX_U128).toString(),
      code: "integer-overflow",
      message: `Exact integer addition overflowed u128 on ${account}`,
    });
    return undefined;
  }
  return sum;
};

const POOL_KEYS = ["lp", "supply", "era", "paused", "haircut"] as const;

const rawPoolOf = (state: PoolAccountingState) => {
  const { lp, supply, era, paused, haircut } = state;
  return lp === undefined ||
    supply === undefined ||
    era === undefined ||
    paused === undefined ||
    haircut === undefined
    ? undefined
    : { lp, supply, era, paused, haircut };
};

const parseState = (
  state: PoolAccountingState,
  ctx: FindingContext,
  push: (f: ConservationOutflowFinding) => void
): ParsedState | undefined => {
  const vault = parseUintAmount(state.vault, ctx, "vault", push);
  const trackedVault = parseUintAmount(
    state.trackedVault,
    ctx,
    "trackedVault",
    push
  );
  const hardReserve = parseUintAmount(
    state.hardReserve,
    ctx,
    "hardReserve",
    push
  );
  const owed = parseUintAmount(state.owed, ctx, "owed", push);
  const fees = parseUintAmount(state.fees, ctx, "fees", push);
  const peakPayout = parseUintAmount(state.peakPayout, ctx, "peakPayout", push);
  const cuts = parseUintAmount(state.cuts, ctx, "cuts", push);
  const totalStakes = parseUintAmount(
    state.totalStakes,
    ctx,
    "totalStakes",
    push
  );
  const sponsorVault =
    state.sponsorVault === undefined
      ? undefined
      : parseUintAmount(state.sponsorVault, ctx, "sponsorVault", push);
  const rawPool = rawPoolOf(state);
  const lp =
    rawPool === undefined ? 0n : parseUintAmount(rawPool.lp, ctx, "lp", push);
  const supply =
    rawPool === undefined
      ? 0n
      : parseUintAmount(rawPool.supply, ctx, "supply", push);
  if (
    vault === undefined ||
    trackedVault === undefined ||
    hardReserve === undefined ||
    owed === undefined ||
    fees === undefined ||
    peakPayout === undefined ||
    cuts === undefined ||
    totalStakes === undefined ||
    (state.sponsorVault !== undefined && sponsorVault === undefined) ||
    lp === undefined ||
    supply === undefined
  )
    return undefined;
  return {
    vault,
    trackedVault,
    hardReserve,
    owed,
    fees,
    peakPayout,
    cuts,
    totalStakes,
    sponsorVault,
    pool: rawPool === undefined ? undefined : { ...rawPool, lp, supply },
  };
};

const parsePolicy = (
  policy: OutflowCapPolicy,
  push: (f: ConservationOutflowFinding) => void
): ParsedPolicy | undefined => {
  const ctx: FindingContext = {
    opIndex: -1,
    slot: 0,
    timestampMs: 0,
    actor: "<policy>",
  };
  const perWalletSlotOutflowCap = parseUintAmount(
    policy.perWalletSlotOutflowCap,
    ctx,
    "policy.perWalletSlotOutflowCap",
    push
  );
  const globalSlotOutflowCap = parseUintAmount(
    policy.globalSlotOutflowCap,
    ctx,
    "policy.globalSlotOutflowCap",
    push
  );
  const perWalletRollingOutflowCap = parseUintAmount(
    policy.perWalletRollingOutflowCap,
    ctx,
    "policy.perWalletRollingOutflowCap",
    push
  );
  const globalRollingOutflowCap = parseUintAmount(
    policy.globalRollingOutflowCap,
    ctx,
    "policy.globalRollingOutflowCap",
    push
  );
  const perWalletUtcDayOutflowCap =
    policy.perWalletUtcDayOutflowCap === undefined
      ? undefined
      : parseUintAmount(
          policy.perWalletUtcDayOutflowCap,
          ctx,
          "policy.perWalletUtcDayOutflowCap",
          push
        );
  const globalUtcDayOutflowCap =
    policy.globalUtcDayOutflowCap === undefined
      ? undefined
      : parseUintAmount(
          policy.globalUtcDayOutflowCap,
          ctx,
          "policy.globalUtcDayOutflowCap",
          push
        );
  const sponsorPerWalletSlotCap =
    policy.sponsorPerWalletSlotCap === undefined
      ? undefined
      : parseUintAmount(
          policy.sponsorPerWalletSlotCap,
          ctx,
          "policy.sponsorPerWalletSlotCap",
          push
        );
  const sponsorGlobalSlotCap =
    policy.sponsorGlobalSlotCap === undefined
      ? undefined
      : parseUintAmount(
          policy.sponsorGlobalSlotCap,
          ctx,
          "policy.sponsorGlobalSlotCap",
          push
        );
  const sponsorPerWalletRollingCap =
    policy.sponsorPerWalletRollingCap === undefined
      ? undefined
      : parseUintAmount(
          policy.sponsorPerWalletRollingCap,
          ctx,
          "policy.sponsorPerWalletRollingCap",
          push
        );
  const sponsorGlobalRollingCap =
    policy.sponsorGlobalRollingCap === undefined
      ? undefined
      : parseUintAmount(
          policy.sponsorGlobalRollingCap,
          ctx,
          "policy.sponsorGlobalRollingCap",
          push
        );
  if (
    perWalletSlotOutflowCap === undefined ||
    globalSlotOutflowCap === undefined ||
    perWalletRollingOutflowCap === undefined ||
    globalRollingOutflowCap === undefined ||
    (policy.perWalletUtcDayOutflowCap !== undefined &&
      perWalletUtcDayOutflowCap === undefined) ||
    (policy.globalUtcDayOutflowCap !== undefined &&
      globalUtcDayOutflowCap === undefined) ||
    (policy.sponsorPerWalletSlotCap !== undefined &&
      sponsorPerWalletSlotCap === undefined) ||
    (policy.sponsorGlobalSlotCap !== undefined &&
      sponsorGlobalSlotCap === undefined) ||
    (policy.sponsorPerWalletRollingCap !== undefined &&
      sponsorPerWalletRollingCap === undefined) ||
    (policy.sponsorGlobalRollingCap !== undefined &&
      sponsorGlobalRollingCap === undefined)
  )
    return undefined;
  return {
    rollingWindowMs: policy.rollingWindowMs,
    perWalletSlotOutflowCap,
    globalSlotOutflowCap,
    perWalletSlotOpCap: policy.perWalletSlotOpCap,
    globalSlotOpCap: policy.globalSlotOpCap,
    perWalletRollingOutflowCap,
    globalRollingOutflowCap,
    perWalletRollingOpCap: policy.perWalletRollingOpCap,
    globalRollingOpCap: policy.globalRollingOpCap,
    perWalletUtcDayOutflowCap,
    globalUtcDayOutflowCap,
    sponsorPerWalletSlotCap,
    sponsorGlobalSlotCap,
    sponsorPerWalletRollingCap,
    sponsorGlobalRollingCap,
  };
};

type PooledState = ParsedState & { readonly pool: ParsedPool };

const isPooled = (state: ParsedState): state is PooledState =>
  state.pool !== undefined;

const BUCKET_FIELDS = [
  "hardReserve",
  "owed",
  "fees",
  "peakPayout",
  "cuts",
  "totalStakes",
] as const;
const LP_FRAME_FIELDS = ["supply", "era", "paused", "haircut"] as const;
type PoolField = (typeof POOL_KEYS)[number] | (typeof BUCKET_FIELDS)[number];

const FIELD_CODES: Readonly<
  Record<PoolField, ConservationOutflowViolationCode>
> = {
  lp: "pool-conservation-violation",
  hardReserve: "pool-conservation-violation",
  owed: "pool-conservation-violation",
  fees: "pool-conservation-violation",
  peakPayout: "pool-conservation-violation",
  cuts: "pool-conservation-violation",
  totalStakes: "pool-conservation-violation",
  supply: "share-conservation-violation",
  era: "era-violation",
  paused: "governance-drift",
  haircut: "governance-drift",
};

const renderCurve = (curve: HaircutCurve): string =>
  canonicalJson([curve.startBps, curve.maxRateBps]);

const renderFields = (
  state: PooledState
): Readonly<Record<PoolField, string>> => ({
  lp: state.pool.lp.toString(),
  supply: state.pool.supply.toString(),
  era: String(state.pool.era),
  paused: String(state.pool.paused),
  haircut: renderCurve(state.pool.haircut),
  hardReserve: state.hardReserve.toString(),
  owed: state.owed.toString(),
  fees: state.fees.toString(),
  peakPayout: state.peakPayout.toString(),
  cuts: state.cuts.toString(),
  totalStakes: state.totalStakes.toString(),
});

const poolsEqual = (a: ParsedState, b: ParsedState): boolean => {
  if (!isPooled(a) || !isPooled(b)) return a.pool === b.pool;
  const left = renderFields(a);
  const right = renderFields(b);
  return Arr.every(POOL_KEYS, (key) => left[key] === right[key]);
};

const checkStateInvariants = (
  state: ParsedState,
  ctx: FindingContext,
  push: (f: ConservationOutflowFinding) => void
) => {
  const hrPlusOwed = checkedAdd(
    state.hardReserve,
    state.owed,
    ctx,
    "hardReserve+owed",
    push
  );
  const liabilities =
    hrPlusOwed === undefined
      ? undefined
      : checkedAdd(hrPlusOwed, state.fees, ctx, "hardReserve+owed+fees", push);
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
      push({
        ...ctx,
        account: "vault",
        expected: requiredBacking.toString(),
        actual: state.vault.toString(),
        excess: (requiredBacking - state.vault).toString(),
        code: "solvency-violation",
        message: `Vault balance is below ${buckets}`,
      });
    if (state.trackedVault < requiredBacking)
      push({
        ...ctx,
        account: "trackedVault",
        expected: requiredBacking.toString(),
        actual: state.trackedVault.toString(),
        excess: (requiredBacking - state.trackedVault).toString(),
        code: "donation-subsidized-insolvency",
        message: `Tracked vault balance is below ${buckets} without relying on unsolicited donations`,
      });
  }
  if (state.vault < state.trackedVault)
    push({
      ...ctx,
      account: "vault",
      expected: state.trackedVault.toString(),
      actual: state.vault.toString(),
      excess: (state.trackedVault - state.vault).toString(),
      code: "vault-shortfall",
      message: "Actual vault balance fell below tracked ledger vault balance",
    });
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
      push({
        ...ctx,
        account: "hardReserve",
        expected: requiredHardReserve.toString(),
        actual: state.hardReserve.toString(),
        excess: (requiredHardReserve - state.hardReserve).toString(),
        code: "reserve-dominance-violation",
        message:
          "hardReserve fell below max(peakPayout + cuts, totalStakes) void-vs-settlement dominance bound",
      });
  }
  if (state.pool === undefined) return;
  const { lp, supply, haircut } = state.pool;
  if (supply === 0n && lp + state.hardReserve > 0n)
    push({
      ...ctx,
      account: "supply",
      expected: "> 0 while lp + hardReserve > 0",
      actual: "0",
      excess: (lp + state.hardReserve).toString(),
      code: "unbacked-supply",
      message: "Pool holds LP or reserve assets that no share owns",
    });
  if (!isValidHaircutCurve(haircut))
    push({
      ...ctx,
      account: "haircut",
      expected:
        "startBps < 10000, maxRateBps < 10000, maxRateBps <= 10000 - startBps",
      actual: renderCurve(haircut),
      excess: "0",
      code: "invalid-haircut-curve",
      message: "Haircut curve is out of range or steeper than slope one",
    });
};

const sumBigInt = (xs: ReadonlyArray<bigint>): bigint =>
  Arr.reduce(xs, 0n, (acc, x) => acc + x);

const findingKey = (f: ConservationOutflowFinding): string =>
  canonicalJson([
    f.opIndex,
    f.slot,
    f.timestampMs,
    f.actor,
    f.account,
    f.code,
    f.expected,
    f.actual,
    f.excess,
    f.message,
  ]);

const canonicalState = (s: PoolAccountingState | null): S.Json => {
  if (s === null) return null;
  const pool = rawPoolOf(s);
  return [
    s.vault,
    s.trackedVault,
    s.hardReserve,
    s.owed,
    s.fees,
    s.peakPayout,
    s.cuts,
    s.totalStakes,
    s.sponsorVault ?? null,
    ...(pool === undefined
      ? []
      : [
          [
            pool.lp,
            pool.supply,
            pool.era,
            pool.paused,
            [pool.haircut.startBps, pool.haircut.maxRateBps],
          ],
        ]),
  ];
};

const buildVerdict = (input: {
  readonly evaluatedOps: number;
  readonly finalState: PoolAccountingState | null;
  readonly totalDonated: bigint;
  readonly totalOutflow: bigint;
  readonly totalSponsorOutflow: bigint;
  readonly findings: ReadonlyArray<ConservationOutflowFinding>;
}): ConservationOutflowVerdict => {
  const sortedFindings = kit.sortBy(input.findings, findingKey);
  const findings: Array<ConservationOutflowFinding> = [];
  let prevKey: string | undefined;
  for (const f of sortedFindings) {
    const k = findingKey(f);
    if (k !== prevKey) {
      findings.push(f);
      prevKey = k;
    }
  }
  const accepted = findings.length === 0;
  const totalDonated = input.totalDonated.toString();
  const totalOutflow = input.totalOutflow.toString();
  const totalSponsorOutflow = input.totalSponsorOutflow.toString();
  return {
    schemaVersion: CONSERVATION_OUTFLOW_SCHEMA_VERSION,
    accepted,
    evaluatedOps: input.evaluatedOps,
    finalState: input.finalState,
    totalDonated,
    totalOutflow,
    totalSponsorOutflow,
    findings,
    verdictDigest: digestOf("conservation-outflow-verdict/1", [
      CONSERVATION_OUTFLOW_SCHEMA_VERSION,
      accepted,
      input.evaluatedOps,
      canonicalState(input.finalState),
      totalDonated,
      totalOutflow,
      totalSponsorOutflow,
      Arr.map(findings, (f) => [
        f.opIndex,
        f.slot,
        f.timestampMs,
        f.actor,
        f.account,
        f.expected,
        f.actual,
        f.excess,
        f.code,
        f.message,
      ]),
    ]),
  };
};

const refuseInput = (message: string): ConservationOutflowVerdict =>
  buildVerdict({
    evaluatedOps: 0,
    finalState: null,
    totalDonated: 0n,
    totalOutflow: 0n,
    totalSponsorOutflow: 0n,
    findings: [
      {
        opIndex: -1,
        slot: 0,
        timestampMs: 0,
        actor: "<input>",
        account: "<input>",
        expected: "valid conservation-outflow-seam/1 payload",
        actual: "malformed",
        excess: "0",
        code: "invalid-input",
        message,
      },
    ],
  });

const statesEqual = (a: ParsedState, b: ParsedState): boolean =>
  a.vault === b.vault &&
  a.trackedVault === b.trackedVault &&
  a.hardReserve === b.hardReserve &&
  a.owed === b.owed &&
  a.fees === b.fees &&
  a.peakPayout === b.peakPayout &&
  a.cuts === b.cuts &&
  a.totalStakes === b.totalStakes &&
  a.sponsorVault === b.sponsorVault &&
  poolsEqual(a, b);

interface PoolStep {
  readonly kind: ConservationOpKind;
  readonly inflow: bigint;
  readonly outflow: bigint;
  readonly shares: bigint | undefined;
  readonly fairBid: bigint | undefined;
  readonly prev: PooledState;
  readonly after: PooledState;
}

type Refuse = (
  account: string,
  expected: string,
  actual: string,
  code: ConservationOutflowViolationCode,
  message: string,
  excess?: bigint
) => void;

const expectDeposit = (
  { inflow, shares, prev }: PoolStep,
  refuse: Refuse
): PooledState => {
  const { lp, supply } = prev.pool;
  const base = lp + prev.hardReserve;
  let minted = 0n;
  if (supply === 0n) minted = inflow;
  else if (base > 0n) minted = (inflow * supply) / base;
  if (minted === 0n)
    refuse(
      "minted",
      "> 0",
      "0",
      "invalid-pool-transition",
      "Deposit must mint a positive share amount"
    );
  if (shares !== undefined && shares !== minted)
    refuse(
      "shares",
      minted.toString(),
      shares.toString(),
      "share-conservation-violation",
      "Declared deposit shares differ from the exact rounded-down mint"
    );
  return {
    ...prev,
    pool: { ...prev.pool, lp: lp + inflow, supply: supply + minted },
  };
};

const expectExit = (
  { shares, prev }: PoolStep,
  refuse: Refuse
): PooledState | undefined => {
  const { lp, supply } = prev.pool;
  if (shares === undefined || shares === 0n || shares > supply) {
    refuse(
      "shares",
      `1..${supply.toString()}`,
      shares === undefined ? "<absent>" : shares.toString(),
      "invalid-pool-transition",
      "Exit shares must be declared, positive and covered by supply"
    );
    return undefined;
  }
  if (prev.hardReserve > 0n && shares === supply)
    refuse(
      "supply",
      `< ${supply.toString()}`,
      shares.toString(),
      "invalid-pool-transition",
      "Exit cannot burn the whole supply while reserves are outstanding"
    );
  const paid = (shares * lp) / supply;
  if (paid === 0n)
    refuse(
      "exitPaid",
      "> 0",
      "0",
      "invalid-pool-transition",
      "Exit must pay a positive amount"
    );
  return {
    ...prev,
    owed: prev.owed + paid,
    pool: { ...prev.pool, lp: lp - paid, supply: supply - shares },
  };
};

const expectRestart = ({ prev }: PoolStep, refuse: Refuse): PooledState => {
  const { lp, supply, era } = prev.pool;
  if (!(lp === 0n && prev.hardReserve === 0n && supply > 0n))
    refuse(
      "emptyRound",
      "lp = 0, hardReserve = 0, supply > 0",
      canonicalJson([
        lp.toString(),
        prev.hardReserve.toString(),
        supply.toString(),
      ]),
      "invalid-pool-transition",
      "Restart requires an empty round"
    );
  return { ...prev, pool: { ...prev.pool, supply: 0n, era: era + 1 } };
};

const checkOfferedBid = (
  { outflow, fairBid, prev, after }: PoolStep,
  refuse: Refuse
) => {
  if (fairBid === undefined) {
    refuse(
      "fairBid",
      "fairBid present",
      "<absent>",
      "invalid-pool-transition",
      "Pool cash-out must declare its fair bid"
    );
    return;
  }
  const { lp, haircut } = prev.pool;
  const freed = prev.hardReserve - after.hardReserve;
  const charged = after.fees - prev.fees;
  const credited = after.owed - prev.owed;
  const available = lp + freed - charged;
  if (freed < 0n || charged < 0n || credited < 0n || available < 0n) {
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
    );
    return;
  }
  const utilization = utilizationBps({ lp, reserved: prev.hardReserve });
  const rateBps = haircutRateBps({ curve: haircut, utilization });
  const offered = offeredBid({ fairBid, rateBps, available });
  const paid = outflow + credited;
  if (paid === 0n)
    refuse(
      "bid",
      "> 0",
      "0",
      "invalid-pool-transition",
      "Cash-out must pay a positive bid"
    );
  if (paid > offered)
    refuse(
      "offeredBid",
      `<= ${offered.toString()}`,
      paid.toString(),
      "cash-out-over-offered",
      "Cash-out paid or credited more than the haircut offered bid",
      paid - offered
    );
};

const bucketTotal = (state: ParsedState): bigint =>
  (state.pool?.lp ?? 0n) + state.hardReserve + state.owed + state.fees;

const checkBucketFlow = (
  { inflow, outflow, prev, after }: PoolStep,
  refuse: Refuse
) => {
  const credit = bucketTotal(prev) + inflow;
  const debit = bucketTotal(after) + outflow;
  if (credit !== debit)
    refuse(
      "buckets",
      credit.toString(),
      debit.toString(),
      "pool-conservation-violation",
      "Pool buckets did not move by exactly inflow minus outflow",
      credit > debit ? credit - debit : debit - credit
    );
};

const expectPoolState = (
  step: PoolStep,
  refuse: Refuse
): PooledState | undefined => {
  const { kind, prev, after } = step;
  if (kind === "deposit") return expectDeposit(step, refuse);
  if (kind === "exit") return expectExit(step, refuse);
  if (kind === "restart") return expectRestart(step, refuse);
  if (kind === "setPaused")
    return { ...prev, pool: { ...prev.pool, paused: after.pool.paused } };
  return kind === "setHaircut"
    ? { ...prev, pool: { ...prev.pool, haircut: after.pool.haircut } }
    : prev;
};

const LP_KINDS: ReadonlyArray<ConservationOpKind> = [
  "deposit",
  "exit",
  "restart",
  "setPaused",
  "setHaircut",
];
const PAUSABLE_KINDS: ReadonlyArray<ConservationOpKind> = [
  "open",
  "cashOut",
  "deposit",
];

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

const isPauseGated = (kind: ConservationOpKind, prev: ParsedState): boolean =>
  prev.pool?.paused === true && PAUSABLE_KINDS.includes(kind);

const checkPoolMode = (
  input: ConservationOutflowInput,
  push: (f: ConservationOutflowFinding) => void
) => {
  const states = [
    {
      ctx: { opIndex: -1, slot: 0, timestampMs: 0, actor: "<initial>" },
      state: input.initialState,
    },
    ...Arr.map(input.transitions, (op, opIndex) => ({
      ctx: {
        opIndex,
        slot: op.slot,
        timestampMs: op.timestampMs,
        actor: op.actor,
      },
      state: op.after,
    })),
  ];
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
      push({
        ...ctx,
        account: "pool",
        expected: canonicalJson(POOL_KEYS),
        actual: canonicalJson(
          Arr.filter(POOL_KEYS, (key) => state[key] !== undefined)
        ),
        excess: String(missing.length),
        code: "incomplete-pool-state",
        message:
          "Pool accounting requires every LP field on every state of the trace",
      });
  }
};

const checkPoolStep = (
  step: PoolStep,
  ctx: FindingContext,
  push: (f: ConservationOutflowFinding) => void
) => {
  const { kind, inflow, outflow, shares, fairBid, prev, after } = step;
  const refuse: Refuse = (
    account,
    expected,
    actual,
    code,
    message,
    excess = 0n
  ) => {
    push({
      ...ctx,
      account,
      expected,
      actual,
      excess: excess.toString(),
      code,
      message,
    });
  };
  const isLpKind = LP_KINDS.includes(kind);
  if (isPauseGated(kind, prev))
    refuse(
      "paused",
      "false",
      "true",
      "paused-operation",
      `Operation ${kind} executed while the pool was paused`
    );
  if (
    (shares !== undefined && kind !== "deposit" && kind !== "exit") ||
    (fairBid !== undefined && kind !== "cashOut")
  )
    refuse(
      "terms",
      "shares only on deposit or exit, fairBid only on cashOut",
      kind,
      "invalid-pool-transition",
      "Transition declared terms its kind does not check"
    );
  if (
    (inflow > 0n && !INFLOW_KINDS.includes(kind)) ||
    (outflow > 0n && !OUTFLOW_KINDS.includes(kind))
  )
    refuse(
      "flow",
      "inflow only on open, deposit or donateVault; outflow only on settle, cashOut, claim or withdrawFee",
      canonicalJson([inflow.toString(), outflow.toString()]),
      "invalid-pool-transition",
      `Operation ${kind} declared a vault flow it cannot make`
    );
  if (kind === "cashOut") checkOfferedBid(step, refuse);
  if (kind !== "donateVault" && !isLpKind) checkBucketFlow(step, refuse);
  if (
    (kind === "settle" || kind === "void") &&
    (after.pool.lp < prev.pool.lp ||
      after.owed < prev.owed ||
      after.fees < prev.fees)
  )
    refuse(
      "released",
      "lp, owed and fees never fall",
      canonicalJson([
        after.pool.lp.toString(),
        after.owed.toString(),
        after.fees.toString(),
      ]),
      "pool-conservation-violation",
      `Operation ${kind} must be funded only by released reserve`
    );
  if (kind === "open" && after.hardReserve < prev.hardReserve)
    refuse(
      "hardReserve",
      `>= ${prev.hardReserve.toString()}`,
      after.hardReserve.toString(),
      "pool-conservation-violation",
      "Opening a position cannot release reserve",
      prev.hardReserve - after.hardReserve
    );
  const expected = expectPoolState(step, refuse);
  if (expected === undefined) return;
  const fields: ReadonlyArray<PoolField> = isLpKind
    ? [...POOL_KEYS, ...BUCKET_FIELDS]
    : [...LP_FRAME_FIELDS, ...(FROZEN_FIELDS[kind] ?? [])];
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
  const slotGlobal = Arr.filter(history, (e) => e.slot === event.slot);
  const slotWallet = Arr.filter(slotGlobal, (e) => e.actor === event.actor);
  const slotWalletOutflow = sumBigInt(Arr.map(slotWallet, (e) => e.outflow));
  const slotGlobalOutflow = sumBigInt(Arr.map(slotGlobal, (e) => e.outflow));
  if (slotWalletOutflow > policy.perWalletSlotOutflowCap)
    push({
      ...ctx,
      account,
      expected: policy.perWalletSlotOutflowCap.toString(),
      actual: slotWalletOutflow.toString(),
      excess: (slotWalletOutflow - policy.perWalletSlotOutflowCap).toString(),
      code: "per-wallet-slot-outflow-exceeded",
      message: `Wallet ${event.actor} exceeded single-slot outflow cap at slot ${String(event.slot)}`,
    });
  if (slotGlobalOutflow > policy.globalSlotOutflowCap)
    push({
      ...ctx,
      account,
      expected: policy.globalSlotOutflowCap.toString(),
      actual: slotGlobalOutflow.toString(),
      excess: (slotGlobalOutflow - policy.globalSlotOutflowCap).toString(),
      code: "global-slot-outflow-exceeded",
      message: `Global single-slot outflow cap exceeded at slot ${String(event.slot)}`,
    });
  if (slotWallet.length > policy.perWalletSlotOpCap)
    push({
      ...ctx,
      account,
      expected: String(policy.perWalletSlotOpCap),
      actual: String(slotWallet.length),
      excess: String(slotWallet.length - policy.perWalletSlotOpCap),
      code: "per-wallet-slot-op-cap-exceeded",
      message: `Wallet ${event.actor} exceeded single-slot outflow op cap at slot ${String(event.slot)}`,
    });
  if (slotGlobal.length > policy.globalSlotOpCap)
    push({
      ...ctx,
      account,
      expected: String(policy.globalSlotOpCap),
      actual: String(slotGlobal.length),
      excess: String(slotGlobal.length - policy.globalSlotOpCap),
      code: "global-slot-op-cap-exceeded",
      message: `Global single-slot outflow op cap exceeded at slot ${String(event.slot)}`,
    });

  const windowGlobal = Arr.filter(
    history,
    (e) =>
      e.timestampMs <= event.timestampMs &&
      event.timestampMs - e.timestampMs < policy.rollingWindowMs
  );
  const windowWallet = Arr.filter(windowGlobal, (e) => e.actor === event.actor);
  const dayGlobal = Arr.filter(history, (e) => e.utcDay === event.utcDay);
  const dayWallet = Arr.filter(dayGlobal, (e) => e.actor === event.actor);

  const rollingWalletOutflow = sumBigInt(
    Arr.map(windowWallet, (e) => e.outflow)
  );
  const rollingGlobalOutflow = sumBigInt(
    Arr.map(windowGlobal, (e) => e.outflow)
  );
  const dayWalletOutflow = sumBigInt(Arr.map(dayWallet, (e) => e.outflow));
  const dayGlobalOutflow = sumBigInt(Arr.map(dayGlobal, (e) => e.outflow));
  const walletSpansMidnight = Arr.some(
    windowWallet,
    (e) => e.utcDay < event.utcDay
  );
  const globalSpansMidnight = Arr.some(
    windowGlobal,
    (e) => e.utcDay < event.utcDay
  );

  if (rollingWalletOutflow > policy.perWalletRollingOutflowCap) {
    const excess = (
      rollingWalletOutflow - policy.perWalletRollingOutflowCap
    ).toString();
    push({
      ...ctx,
      account,
      expected: policy.perWalletRollingOutflowCap.toString(),
      actual: rollingWalletOutflow.toString(),
      excess,
      code: "per-wallet-rolling-outflow-exceeded",
      message: `Wallet ${event.actor} exceeded rolling-window outflow cap`,
    });
    if (
      walletSpansMidnight &&
      dayWalletOutflow <= policy.perWalletRollingOutflowCap
    )
      push({
        ...ctx,
        account,
        expected: policy.perWalletRollingOutflowCap.toString(),
        actual: rollingWalletOutflow.toString(),
        excess,
        code: "utc-midnight-straddle-outflow-exceeded",
        message: `Wallet ${event.actor} triggered UTC-midnight rolling-window double-spend`,
      });
  }
  if (rollingGlobalOutflow > policy.globalRollingOutflowCap) {
    const excess = (
      rollingGlobalOutflow - policy.globalRollingOutflowCap
    ).toString();
    push({
      ...ctx,
      account,
      expected: policy.globalRollingOutflowCap.toString(),
      actual: rollingGlobalOutflow.toString(),
      excess,
      code: "global-rolling-outflow-exceeded",
      message: "Global rolling-window outflow cap exceeded",
    });
    if (
      globalSpansMidnight &&
      dayGlobalOutflow <= policy.globalRollingOutflowCap
    )
      push({
        ...ctx,
        account,
        expected: policy.globalRollingOutflowCap.toString(),
        actual: rollingGlobalOutflow.toString(),
        excess,
        code: "utc-midnight-straddle-outflow-exceeded",
        message:
          "Global outflow triggered UTC-midnight rolling-window double-spend",
      });
  }
  if (windowWallet.length > policy.perWalletRollingOpCap)
    push({
      ...ctx,
      account,
      expected: String(policy.perWalletRollingOpCap),
      actual: String(windowWallet.length),
      excess: String(windowWallet.length - policy.perWalletRollingOpCap),
      code: "per-wallet-rolling-op-cap-exceeded",
      message: `Wallet ${event.actor} exceeded rolling-window outflow op cap`,
    });
  if (windowGlobal.length > policy.globalRollingOpCap)
    push({
      ...ctx,
      account,
      expected: String(policy.globalRollingOpCap),
      actual: String(windowGlobal.length),
      excess: String(windowGlobal.length - policy.globalRollingOpCap),
      code: "global-rolling-op-cap-exceeded",
      message: "Global rolling-window outflow op cap exceeded",
    });

  if (
    policy.perWalletUtcDayOutflowCap !== undefined &&
    dayWalletOutflow > policy.perWalletUtcDayOutflowCap
  )
    push({
      ...ctx,
      account,
      expected: policy.perWalletUtcDayOutflowCap.toString(),
      actual: dayWalletOutflow.toString(),
      excess: (dayWalletOutflow - policy.perWalletUtcDayOutflowCap).toString(),
      code: "per-wallet-utc-day-outflow-exceeded",
      message: `Wallet ${event.actor} exceeded UTC-day outflow cap`,
    });
  if (
    policy.globalUtcDayOutflowCap !== undefined &&
    dayGlobalOutflow > policy.globalUtcDayOutflowCap
  )
    push({
      ...ctx,
      account,
      expected: policy.globalUtcDayOutflowCap.toString(),
      actual: dayGlobalOutflow.toString(),
      excess: (dayGlobalOutflow - policy.globalUtcDayOutflowCap).toString(),
      code: "global-utc-day-outflow-exceeded",
      message: "Global UTC-day outflow cap exceeded",
    });

  const slotWalletSponsor = sumBigInt(
    Arr.map(slotWallet, (e) => e.sponsorOutflow)
  );
  const slotGlobalSponsor = sumBigInt(
    Arr.map(slotGlobal, (e) => e.sponsorOutflow)
  );
  const rollingWalletSponsor = sumBigInt(
    Arr.map(windowWallet, (e) => e.sponsorOutflow)
  );
  const rollingGlobalSponsor = sumBigInt(
    Arr.map(windowGlobal, (e) => e.sponsorOutflow)
  );
  const dayWalletSponsor = sumBigInt(
    Arr.map(dayWallet, (e) => e.sponsorOutflow)
  );
  const dayGlobalSponsor = sumBigInt(
    Arr.map(dayGlobal, (e) => e.sponsorOutflow)
  );

  if (
    policy.sponsorPerWalletSlotCap !== undefined &&
    slotWalletSponsor > policy.sponsorPerWalletSlotCap
  )
    push({
      ...ctx,
      account: "sponsorVault",
      expected: policy.sponsorPerWalletSlotCap.toString(),
      actual: slotWalletSponsor.toString(),
      excess: (slotWalletSponsor - policy.sponsorPerWalletSlotCap).toString(),
      code: "sponsor-outflow-cap-exceeded",
      message: `Wallet ${event.actor} exceeded per-slot sponsor outflow cap`,
    });
  if (
    policy.sponsorGlobalSlotCap !== undefined &&
    slotGlobalSponsor > policy.sponsorGlobalSlotCap
  )
    push({
      ...ctx,
      account: "sponsorVault",
      expected: policy.sponsorGlobalSlotCap.toString(),
      actual: slotGlobalSponsor.toString(),
      excess: (slotGlobalSponsor - policy.sponsorGlobalSlotCap).toString(),
      code: "sponsor-outflow-cap-exceeded",
      message: "Global per-slot sponsor outflow cap exceeded",
    });
  if (
    policy.sponsorPerWalletRollingCap !== undefined &&
    rollingWalletSponsor > policy.sponsorPerWalletRollingCap
  ) {
    const excess = (
      rollingWalletSponsor - policy.sponsorPerWalletRollingCap
    ).toString();
    push({
      ...ctx,
      account: "sponsorVault",
      expected: policy.sponsorPerWalletRollingCap.toString(),
      actual: rollingWalletSponsor.toString(),
      excess,
      code: "sponsor-outflow-cap-exceeded",
      message: `Wallet ${event.actor} exceeded rolling-window sponsor outflow cap`,
    });
    if (
      walletSpansMidnight &&
      dayWalletSponsor <= policy.sponsorPerWalletRollingCap
    )
      push({
        ...ctx,
        account: "sponsorVault",
        expected: policy.sponsorPerWalletRollingCap.toString(),
        actual: rollingWalletSponsor.toString(),
        excess,
        code: "utc-midnight-straddle-outflow-exceeded",
        message: `Wallet ${event.actor} triggered UTC-midnight rolling-window sponsor drain`,
      });
  }
  if (
    policy.sponsorGlobalRollingCap !== undefined &&
    rollingGlobalSponsor > policy.sponsorGlobalRollingCap
  ) {
    const excess = (
      rollingGlobalSponsor - policy.sponsorGlobalRollingCap
    ).toString();
    push({
      ...ctx,
      account: "sponsorVault",
      expected: policy.sponsorGlobalRollingCap.toString(),
      actual: rollingGlobalSponsor.toString(),
      excess,
      code: "sponsor-outflow-cap-exceeded",
      message: "Global rolling-window sponsor outflow cap exceeded",
    });
    if (
      globalSpansMidnight &&
      dayGlobalSponsor <= policy.sponsorGlobalRollingCap
    )
      push({
        ...ctx,
        account: "sponsorVault",
        expected: policy.sponsorGlobalRollingCap.toString(),
        actual: rollingGlobalSponsor.toString(),
        excess,
        code: "utc-midnight-straddle-outflow-exceeded",
        message:
          "Global sponsor outflow triggered UTC-midnight rolling-window drain",
      });
  }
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
  const refused = () =>
    buildVerdict({
      evaluatedOps: 0,
      finalState: null,
      totalDonated: 0n,
      totalOutflow: 0n,
      totalSponsorOutflow: 0n,
      findings,
    });
  checkPoolMode(input, push);
  if (findings.length > 0) return refused();
  const policy = parsePolicy(input.policy, push);
  const initCtx: FindingContext = {
    opIndex: -1,
    slot: 0,
    timestampMs: 0,
    actor: "<initial>",
  };
  const initialParsed = parseState(input.initialState, initCtx, push);
  if (initialParsed !== undefined)
    checkStateInvariants(initialParsed, initCtx, push);
  if (policy === undefined || initialParsed === undefined) return refused();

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
    const account = op.account ?? "vault";
    if (prevSlot !== undefined && op.slot < prevSlot)
      push({
        ...ctx,
        account: "slot",
        expected: `>= ${String(prevSlot)}`,
        actual: String(op.slot),
        excess: String(prevSlot - op.slot),
        code: "non-monotonic-slot",
        message: `Transition slot ${String(op.slot)} regressed below prior slot ${String(prevSlot)}`,
      });
    if (prevTimestampMs !== undefined && op.timestampMs < prevTimestampMs)
      push({
        ...ctx,
        account: "timestampMs",
        expected: `>= ${String(prevTimestampMs)}`,
        actual: String(op.timestampMs),
        excess: String(prevTimestampMs - op.timestampMs),
        code: "non-monotonic-timestamp",
        message: `Transition timestamp ${String(op.timestampMs)} regressed below prior timestamp ${String(prevTimestampMs)}`,
      });
    prevSlot = op.slot;
    prevTimestampMs = op.timestampMs;

    const inflow = parseUintAmount(op.inflow ?? "0", ctx, "inflow", push);
    const outflow = parseUintAmount(op.outflow ?? "0", ctx, "outflow", push);
    const sponsorInflow = parseUintAmount(
      op.sponsorInflow ?? "0",
      ctx,
      "sponsorInflow",
      push
    );
    const sponsorOutflow = parseUintAmount(
      op.sponsorOutflow ?? "0",
      ctx,
      "sponsorOutflow",
      push
    );
    const expectedOutflow =
      op.expectedOutflow === undefined
        ? undefined
        : parseUintAmount(op.expectedOutflow, ctx, "expectedOutflow", push);
    const shares =
      op.shares === undefined
        ? undefined
        : parseUintAmount(op.shares, ctx, "shares", push);
    const fairBid =
      op.fairBid === undefined
        ? undefined
        : parseUintAmount(op.fairBid, ctx, "fairBid", push);
    const after = parseState(op.after, ctx, push);
    if (
      inflow === undefined ||
      outflow === undefined ||
      sponsorInflow === undefined ||
      sponsorOutflow === undefined ||
      (op.expectedOutflow !== undefined && expectedOutflow === undefined) ||
      (op.shares !== undefined && shares === undefined) ||
      (op.fairBid !== undefined && fairBid === undefined) ||
      after === undefined
    )
      continue;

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
        push({
          ...ctx,
          account,
          expected: "unblocked operation despite vault donation surplus",
          actual: op.blockReason ?? "blocked",
          excess: donatedSurplusBefore.toString(),
          code: "donated-vault-lock",
          message: `Protocol locked ${op.kind} while solvent under external vault donation surplus`,
        });
      if (
        inflow > 0n ||
        outflow > 0n ||
        sponsorInflow > 0n ||
        sponsorOutflow > 0n ||
        !statesEqual(prev, after)
      )
        push({
          ...ctx,
          account,
          expected: "unchanged state and zero flows on blocked op",
          actual: `inflow=${inflow.toString()},outflow=${outflow.toString()},sponsorInflow=${sponsorInflow.toString()},sponsorOutflow=${sponsorOutflow.toString()}`,
          excess: (
            inflow +
            outflow +
            sponsorInflow +
            sponsorOutflow
          ).toString(),
          code: "conservation-violation",
          message:
            "Blocked operation mutated balances or reported non-zero flows",
        });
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
      if (inflow === 0n)
        push({
          ...ctx,
          account: "vault",
          expected: "> 0",
          actual: "0",
          excess: "0",
          code: "invalid-amount",
          message: "External vault donation must have positive inflow",
        });
      if (outflow > 0n || sponsorInflow > 0n || sponsorOutflow > 0n)
        push({
          ...ctx,
          account: "vault",
          expected: "0",
          actual: (outflow + sponsorInflow + sponsorOutflow).toString(),
          excess: (outflow + sponsorInflow + sponsorOutflow).toString(),
          code: "donated-vault-accounting-drift",
          message:
            "External vault donation must not emit vault or sponsor flows",
        });
      const expectedVault = checkedAdd(prev.vault, inflow, ctx, "vault", push);
      if (expectedVault !== undefined && after.vault !== expectedVault)
        push({
          ...ctx,
          account: "vault",
          expected: expectedVault.toString(),
          actual: after.vault.toString(),
          excess: (after.vault > expectedVault
            ? after.vault - expectedVault
            : expectedVault - after.vault
          ).toString(),
          code: "conservation-violation",
          message:
            "Vault balance after donation did not match prev.vault + inflow",
        });
      if (
        after.trackedVault !== prev.trackedVault ||
        after.hardReserve !== prev.hardReserve ||
        after.owed !== prev.owed ||
        after.fees !== prev.fees ||
        after.peakPayout !== prev.peakPayout ||
        after.cuts !== prev.cuts ||
        after.totalStakes !== prev.totalStakes
      )
        push({
          ...ctx,
          account: "trackedVault",
          expected: canonicalJson([
            prev.trackedVault.toString(),
            prev.hardReserve.toString(),
            prev.owed.toString(),
            prev.fees.toString(),
            prev.peakPayout.toString(),
            prev.cuts.toString(),
            prev.totalStakes.toString(),
          ]),
          actual: canonicalJson([
            after.trackedVault.toString(),
            after.hardReserve.toString(),
            after.owed.toString(),
            after.fees.toString(),
            after.peakPayout.toString(),
            after.cuts.toString(),
            after.totalStakes.toString(),
          ]),
          excess: "0",
          code: "donated-vault-accounting-drift",
          message:
            "External vault donation corrupted tracked vault or reserve accounting",
        });
      if (after.sponsorVault !== prev.sponsorVault) {
        let sponsorDiff = 0n;
        if (prev.sponsorVault !== undefined && after.sponsorVault !== undefined)
          sponsorDiff =
            after.sponsorVault > prev.sponsorVault
              ? after.sponsorVault - prev.sponsorVault
              : prev.sponsorVault - after.sponsorVault;
        push({
          ...ctx,
          account: "sponsorVault",
          expected:
            prev.sponsorVault === undefined
              ? "<absent>"
              : prev.sponsorVault.toString(),
          actual:
            after.sponsorVault === undefined
              ? "<absent>"
              : after.sponsorVault.toString(),
          excess: sponsorDiff.toString(),
          code: "donated-vault-accounting-drift",
          message:
            "External vault donation mutated or dropped sponsorVault accounting",
        });
      }
      totalDonated += inflow;
    } else {
      const vaultPlusIn = checkedAdd(prev.vault, inflow, ctx, "vault", push);
      const trackedPlusIn = checkedAdd(
        prev.trackedVault,
        inflow,
        ctx,
        "trackedVault",
        push
      );
      if (vaultPlusIn !== undefined) {
        if (vaultPlusIn < outflow)
          push({
            ...ctx,
            account: "vault",
            expected: `<= ${vaultPlusIn.toString()}`,
            actual: outflow.toString(),
            excess: (outflow - vaultPlusIn).toString(),
            code: "conservation-violation",
            message: "Outflow exceeds available vault balance",
          });
        else {
          const expectedVault = vaultPlusIn - outflow;
          if (after.vault < expectedVault)
            push({
              ...ctx,
              account: "vault",
              expected: expectedVault.toString(),
              actual: after.vault.toString(),
              excess: (expectedVault - after.vault).toString(),
              code: "rounding-dust-leak",
              message: "Unaccounted vault balance loss or rounding dust leak",
            });
          else if (after.vault > expectedVault)
            push({
              ...ctx,
              account: "vault",
              expected: expectedVault.toString(),
              actual: after.vault.toString(),
              excess: (after.vault - expectedVault).toString(),
              code: "conservation-violation",
              message:
                "Unaccounted vault surplus outside explicit donateVault transition",
            });
        }
      }
      if (trackedPlusIn !== undefined) {
        if (trackedPlusIn < outflow)
          push({
            ...ctx,
            account: "trackedVault",
            expected: `<= ${trackedPlusIn.toString()}`,
            actual: outflow.toString(),
            excess: (outflow - trackedPlusIn).toString(),
            code: "conservation-violation",
            message: "Outflow exceeds tracked vault balance",
          });
        else {
          const expectedTracked = trackedPlusIn - outflow;
          if (after.trackedVault < expectedTracked)
            push({
              ...ctx,
              account: "trackedVault",
              expected: expectedTracked.toString(),
              actual: after.trackedVault.toString(),
              excess: (expectedTracked - after.trackedVault).toString(),
              code: "rounding-dust-leak",
              message:
                "Unaccounted tracked vault balance loss or rounding dust leak",
            });
          else if (after.trackedVault > expectedTracked)
            push({
              ...ctx,
              account: "trackedVault",
              expected: expectedTracked.toString(),
              actual: after.trackedVault.toString(),
              excess: (after.trackedVault - expectedTracked).toString(),
              code: "conservation-violation",
              message:
                "Tracked vault balance inflated above exact conservation",
            });
        }
      }
      if (expectedOutflow !== undefined && outflow > expectedOutflow)
        push({
          ...ctx,
          account,
          expected: expectedOutflow.toString(),
          actual: outflow.toString(),
          excess: (outflow - expectedOutflow).toString(),
          code: "rounding-dust-leak",
          message: "Actual outflow exceeded exact integer expectedOutflow",
        });
      if (op.kind === "claim") {
        if (outflow > prev.owed)
          push({
            ...ctx,
            account: "owed",
            expected: `<= ${prev.owed.toString()}`,
            actual: outflow.toString(),
            excess: (outflow - prev.owed).toString(),
            code: "conservation-violation",
            message: "Claim outflow exceeds owed liability balance",
          });
        else if (after.owed !== prev.owed - outflow)
          push({
            ...ctx,
            account: "owed",
            expected: (prev.owed - outflow).toString(),
            actual: after.owed.toString(),
            excess: (after.owed > prev.owed - outflow
              ? after.owed - (prev.owed - outflow)
              : prev.owed - outflow - after.owed
            ).toString(),
            code: "conservation-violation",
            message: "Claim did not decrement owed liability by exact outflow",
          });
      }
      if (op.kind === "withdrawFee") {
        if (outflow > prev.fees)
          push({
            ...ctx,
            account: "fees",
            expected: `<= ${prev.fees.toString()}`,
            actual: outflow.toString(),
            excess: (outflow - prev.fees).toString(),
            code: "conservation-violation",
            message: "Fee withdrawal outflow exceeds accrued fees balance",
          });
        else if (after.fees !== prev.fees - outflow)
          push({
            ...ctx,
            account: "fees",
            expected: (prev.fees - outflow).toString(),
            actual: after.fees.toString(),
            excess: (after.fees > prev.fees - outflow
              ? after.fees - (prev.fees - outflow)
              : prev.fees - outflow - after.fees
            ).toString(),
            code: "conservation-violation",
            message:
              "Fee withdrawal did not decrement accrued fees by exact outflow",
          });
      }
      if (
        (prev.sponsorVault === undefined) !==
        (after.sponsorVault === undefined)
      )
        push({
          ...ctx,
          account: "sponsorVault",
          expected:
            prev.sponsorVault === undefined
              ? "<absent>"
              : prev.sponsorVault.toString(),
          actual:
            after.sponsorVault === undefined
              ? "<absent>"
              : after.sponsorVault.toString(),
          excess: "0",
          code: "conservation-violation",
          message:
            "Transition changed optional sponsorVault presence between before and after states",
        });
      else if (prev.sponsorVault === undefined) {
        if (sponsorInflow > 0n || sponsorOutflow > 0n)
          push({
            ...ctx,
            account: "sponsorVault",
            expected: "sponsorVault present on before and after states",
            actual: `sponsorInflow=${sponsorInflow.toString()},sponsorOutflow=${sponsorOutflow.toString()}`,
            excess: (sponsorInflow + sponsorOutflow).toString(),
            code: "conservation-violation",
            message:
              "Declared sponsor flow requires sponsorVault balance on both before and after states",
          });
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
            push({
              ...ctx,
              account: "sponsorVault",
              expected: `<= ${sponsorPlusIn.toString()}`,
              actual: sponsorOutflow.toString(),
              excess: (sponsorOutflow - sponsorPlusIn).toString(),
              code: "sponsor-vault-underflow",
              message: "Sponsor outflow exceeds sponsorVault balance",
            });
          else {
            const expectedSponsor = sponsorPlusIn - sponsorOutflow;
            if (after.sponsorVault < expectedSponsor)
              push({
                ...ctx,
                account: "sponsorVault",
                expected: expectedSponsor.toString(),
                actual: after.sponsorVault.toString(),
                excess: (expectedSponsor - after.sponsorVault).toString(),
                code: "rounding-dust-leak",
                message:
                  "Unaccounted sponsorVault loss beyond declared sponsorOutflow",
              });
            else if (after.sponsorVault > expectedSponsor)
              push({
                ...ctx,
                account: "sponsorVault",
                expected: expectedSponsor.toString(),
                actual: after.sponsorVault.toString(),
                excess: (after.sponsorVault - expectedSponsor).toString(),
                code: "conservation-violation",
                message:
                  "Unaccounted sponsorVault increase beyond declared sponsorInflow",
              });
          }
        }
      }
      totalOutflow += outflow;
      totalSponsorOutflow += sponsorOutflow;
      const countsAsOutflowOp =
        outflow > 0n ||
        sponsorOutflow > 0n ||
        op.kind === "cashOut" ||
        op.kind === "claim" ||
        op.kind === "closeAta";
      if (countsAsOutflowOp) {
        const event: RecordedOutflowEvent = {
          opIndex,
          slot: op.slot,
          timestampMs: op.timestampMs,
          utcDay: utcDayOf(op.timestampMs),
          actor: op.actor,
          outflow,
          sponsorOutflow,
        };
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
    JSON_STRING_OR_NUMBER_MEMBER_RE
  )(raw)) {
    if (token === undefined || UINT_RE.test(token)) continue;
    const key = parseStrictJson(name);
    if (Result.isFailure(key) || EXACT_JSON_KEYS.includes(key.success))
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
