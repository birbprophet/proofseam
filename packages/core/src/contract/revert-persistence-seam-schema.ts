import * as S from "effect/Schema";

import { NonBlankWellFormedString as NB } from "./seam-value.ts";
import {
  decodeStrict,
  Sha256Digest as H,
  Nat,
  WellFormedText as Txt,
} from "./text.ts";

export const REVERT_PERSISTENCE_SCHEMA_VERSION =
  "revert-persistence-seam/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B } = S;

export const MAX_DRAWDOWN_BPS = 10_000;
export const MAX_U128 = (1n << 128n) - 1n;
export const UINT_RE = /^(?:0|[1-9]\d*)$/u;
export const NEG_INT_RE = /^-[1-9]\d*$/u;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "value cannot be -0")
);

export const RevertPersistenceActionKind = Lit([
  "fillOrder",
  "openPosition",
  "closePosition",
  "settle",
  "withdraw",
  "markToMarket",
  "riskCheck",
  "tripBreaker",
  "resetBreaker",
]);
export type RevertPersistenceActionKind =
  typeof RevertPersistenceActionKind.Type;

export const MANDATORY_GUARDED_ACTIONS: ReadonlyArray<RevertPersistenceActionKind> =
  ["fillOrder", "openPosition", "withdraw"];

export const RevertPersistenceTxOutcome = Lit([
  "committed",
  "committed-trip",
  "reverted",
]);
export type RevertPersistenceTxOutcome = typeof RevertPersistenceTxOutcome.Type;

export const ThresholdComparison = Lit(["gte", "gt"]);
export type ThresholdComparison = typeof ThresholdComparison.Type;

export const CircuitBreakerThresholdRule = St({
  metric: NB,
  maxValue: NB,
  comparison: Opt(ThresholdComparison),
});
export type CircuitBreakerThresholdRule =
  typeof CircuitBreakerThresholdRule.Type;

export const CircuitBreakerPolicy = St({
  maxDrawdownBps: S.Int.check(
    S.isBetween({ minimum: 1, maximum: MAX_DRAWDOWN_BPS })
  ),
  breachComparison: Opt(ThresholdComparison),
  guardedActions: Opt(S.NonEmptyArray(RevertPersistenceActionKind)),
  additionalThresholds: Opt(A(CircuitBreakerThresholdRule)),
  allowAuthorizedReset: Opt(B),
  resetAuthorities: Opt(A(NB)),
  resetCooldownSlots: Opt(StrictNat),
  resetCooldownMs: Opt(StrictNat),
  allowPeakRebaseOnReset: Opt(B),
});
export type CircuitBreakerPolicy = typeof CircuitBreakerPolicy.Type;

export const CircuitBreakerState = St({
  halted: B,
  tripCount: StrictNat,
  peakEquity: NB,
  currentEquity: NB,
  trippedAtSlot: Opt(StrictNat),
  trippedAtTimestampMs: Opt(StrictNat),
  tripReason: Opt(NB),
  metrics: Opt(S.Record(NB, NB)),
});
export type CircuitBreakerState = typeof CircuitBreakerState.Type;

export const RevertPersistenceStep = St({
  txId: NB,
  slot: StrictNat,
  timestampMs: StrictNat,
  actor: NB,
  kind: RevertPersistenceActionKind,
  txOutcome: RevertPersistenceTxOutcome,
  actionExecuted: B,
  attemptedTrip: B,
  breachObserved: B,
  evaluatedEquity: Opt(NB),
  evaluatedMetrics: Opt(S.Record(NB, NB)),
  rebasePeakEquity: Opt(B),
  preState: CircuitBreakerState,
  postState: CircuitBreakerState,
});
export type RevertPersistenceStep = typeof RevertPersistenceStep.Type;

export const RevertPersistenceSeamInput = St({
  schemaVersion: L(REVERT_PERSISTENCE_SCHEMA_VERSION),
  seamId: NB,
  policy: CircuitBreakerPolicy,
  initialState: CircuitBreakerState,
  steps: A(RevertPersistenceStep),
});
export type RevertPersistenceSeamInput = typeof RevertPersistenceSeamInput.Type;

export const decodeRevertPersistenceSeamInput = decodeStrict(
  RevertPersistenceSeamInput
);

export const RevertPersistenceViolationCode = Lit([
  "invalid-input",
  "invalid-policy",
  "empty-trace",
  "duplicate-tx-id",
  "duplicate-threshold-metric",
  "negative-amount",
  "invalid-amount",
  "integer-overflow",
  "missing-required-field",
  "missing-trip-metadata",
  "spurious-trip-metadata",
  "missing-required-metric",
  "missing-evaluation-evidence",
  "non-monotonic-slot",
  "non-monotonic-timestamp",
  "state-continuity-violation",
  "peak-equity-regression",
  "initial-state-unhalted-breach",
  "reverted-state-mutation",
  "reverted-action-executed",
  "trip-rolled-back-on-revert",
  "breach-unpersisted",
  "action-executed-on-breach",
  "trip-executed-guarded-action",
  "unclassified-trip-outcome",
  "trip-counter-regression",
  "trip-metadata-mismatch",
  "action-allowed-while-halted",
  "subsequent-action-past-breach",
  "silent-breaker-clear",
  "unauthorized-breaker-reset",
  "invalid-breaker-reset",
  "premature-breaker-reset",
  "reset-while-breached",
]);
export type RevertPersistenceViolationCode =
  typeof RevertPersistenceViolationCode.Type;

export const RevertPersistenceFinding = St({
  stepIndex: S.Int.check(S.isGreaterThanOrEqualTo(-1)),
  slot: StrictNat,
  timestampMs: StrictNat,
  txId: NB,
  action: NB,
  txOutcome: NB,
  field: NB,
  expected: Txt,
  actual: Txt,
  code: RevertPersistenceViolationCode,
  message: NB,
});
export type RevertPersistenceFinding = typeof RevertPersistenceFinding.Type;

export const RevertPersistenceVerdict = St({
  schemaVersion: L(REVERT_PERSISTENCE_SCHEMA_VERSION),
  seamId: NB,
  accepted: B,
  evaluatedSteps: StrictNat,
  breachCount: StrictNat,
  persistedTripCount: StrictNat,
  rolledBackTripCount: StrictNat,
  finalHalted: B,
  finalState: S.NullOr(CircuitBreakerState),
  findings: A(RevertPersistenceFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.findings.length === 0)
      ? undefined
      : "accepted iff zero findings"
  )
);
export type RevertPersistenceVerdict = typeof RevertPersistenceVerdict.Type;

export interface StepContext {
  readonly stepIndex: number;
  readonly slot: number;
  readonly timestampMs: number;
  readonly txId: string;
  readonly action: string;
  readonly txOutcome: string;
}

export interface ParsedThresholdRule {
  readonly metric: string;
  readonly maxValue: bigint;
  readonly comparison: ThresholdComparison;
}

export interface ParsedPolicy {
  readonly maxDrawdownBps: number;
  readonly breachComparison: ThresholdComparison;
  readonly guardedActions: ReadonlySet<RevertPersistenceActionKind>;
  readonly additionalThresholds: ReadonlyArray<ParsedThresholdRule>;
  readonly allowAuthorizedReset: boolean;
  readonly resetAuthorities: ReadonlySet<string>;
  readonly resetCooldownSlots: number;
  readonly resetCooldownMs: number;
  readonly allowPeakRebaseOnReset: boolean;
}

export interface ParsedState {
  readonly halted: boolean;
  readonly tripCount: number;
  readonly peakEquity: bigint;
  readonly currentEquity: bigint;
  readonly trippedAtSlot: number | undefined;
  readonly trippedAtTimestampMs: number | undefined;
  readonly tripReason: string | undefined;
  readonly metrics: ReadonlyMap<string, bigint>;
}

export const INPUT_CTX: StepContext = {
  stepIndex: -1,
  slot: 0,
  timestampMs: 0,
  txId: "<input>",
  action: "<input>",
  txOutcome: "<none>",
};
