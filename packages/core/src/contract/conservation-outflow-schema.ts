import * as Arr from "effect/Array";
import * as S from "effect/Schema";

import { canonicalJson } from "./receipt.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  WellFormedString as NE,
  Pos,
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
const UINT_RE = /^(?:0|[1-9]\d*)$/u;
const NEG_INT_RE = /^-[1-9]\d*$/u;
const JSON_STRING_OR_NUMBER_MEMBER_RE =
  /("[^"\\]*(?:\\.[^"\\]*)*")(?:\s*:\s*(-?\d[\d.eE+-]*))?/gu;
const EXACT_JSON_KEYS: ReadonlyArray<unknown> = [
  "startBps",
  "maxRateBps",
  "era",
];

export const HaircutCurve = St({
  startBps: Nat,
  maxRateBps: Nat,
});
export type HaircutCurve = typeof HaircutCurve.Type;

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

const makePolicySchemas = <RW extends S.Top>(RollingWindowMs: RW) => {
  const OutflowCapPolicy = St({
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
  const ConservationOutflowInput = St({
    schemaVersion: L(CONSERVATION_OUTFLOW_SCHEMA_VERSION),
    initialState: PoolAccountingState,
    policy: OutflowCapPolicy,
    transitions: A(ConservationTransition),
  });
  return { OutflowCapPolicy, ConservationOutflowInput };
};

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

export interface ParsedState {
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

export type PooledState = ParsedState & { readonly pool: ParsedPool };

export interface ParsedPolicy {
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

export interface RecordedOutflowEvent {
  readonly opIndex: number;
  readonly slot: number;
  readonly timestampMs: number;
  readonly utcDay: number;
  readonly actor: string;
  readonly outflow: bigint;
  readonly sponsorOutflow: bigint;
}

export interface FindingContext {
  readonly opIndex: number;
  readonly slot: number;
  readonly timestampMs: number;
  readonly actor: string;
}

export interface PoolStep {
  readonly kind: ConservationOpKind;
  readonly inflow: bigint;
  readonly outflow: bigint;
  readonly shares: bigint | undefined;
  readonly fairBid: bigint | undefined;
  readonly prev: PooledState;
  readonly after: PooledState;
}

export type Refuse = (
  account: string,
  expected: string,
  actual: string,
  code: ConservationOutflowViolationCode,
  message: string,
  excess?: bigint
) => void;

const POOL_KEYS = ["lp", "supply", "era", "paused", "haircut"] as const;
const BUCKET_FIELDS = [
  "hardReserve",
  "owed",
  "fees",
  "peakPayout",
  "cuts",
  "totalStakes",
] as const;
const LP_FRAME_FIELDS = ["supply", "era", "paused", "haircut"] as const;
export type PoolField =
  | (typeof POOL_KEYS)[number]
  | (typeof BUCKET_FIELDS)[number];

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

const utcDayOf = (timestampMs: number): number =>
  Math.floor(timestampMs / UTC_DAY_MS);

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

const isPooled = (state: ParsedState): state is PooledState =>
  state.pool !== undefined;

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

const sumBigInt = (xs: ReadonlyArray<bigint>): bigint =>
  Arr.reduce(xs, 0n, (acc, x) => acc + x);

const bucketTotal = (state: ParsedState): bigint =>
  (state.pool?.lp ?? 0n) + state.hardReserve + state.owed + state.fees;

const isPauseGated = (kind: ConservationOpKind, prev: ParsedState): boolean =>
  prev.pool?.paused === true && PAUSABLE_KINDS.includes(kind);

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

export const coSchemaOps = {
  MIN_ROLLING_WINDOW_MS,
  MAX_U128,
  BPS,
  UINT_RE,
  NEG_INT_RE,
  JSON_STRING_OR_NUMBER_MEMBER_RE,
  EXACT_JSON_KEYS,
  POOL_KEYS,
  BUCKET_FIELDS,
  LP_FRAME_FIELDS,
  FIELD_CODES,
  LP_KINDS,
  makePolicySchemas,
  utcDayOf,
  checkedAdd,
  rawPoolOf,
  isPooled,
  renderCurve,
  renderFields,
  poolsEqual,
  sumBigInt,
  bucketTotal,
  isPauseGated,
  buildVerdict,
  refuseInput,
};
