import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { canonicalJson } from "./receipt.ts";
import {
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  NonBlankWellFormedString as NB,
  ownKeysSorted,
} from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  decodeStrict,
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  strict,
  WellFormedText as Txt,
} from "./text.ts";

export const REVERT_PERSISTENCE_SCHEMA_VERSION =
  "revert-persistence-seam/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B } = S;

const MAX_DRAWDOWN_BPS = 10_000;
const MAX_U128 = (1n << 128n) - 1n;
const UINT_RE = /^(?:0|[1-9]\d*)$/u;
const NEG_INT_RE = /^-[1-9]\d*$/u;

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

interface StepContext {
  readonly stepIndex: number;
  readonly slot: number;
  readonly timestampMs: number;
  readonly txId: string;
  readonly action: string;
  readonly txOutcome: string;
}

interface ParsedThresholdRule {
  readonly metric: string;
  readonly maxValue: bigint;
  readonly comparison: ThresholdComparison;
}

interface ParsedPolicy {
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

interface ParsedState {
  readonly halted: boolean;
  readonly tripCount: number;
  readonly peakEquity: bigint;
  readonly currentEquity: bigint;
  readonly trippedAtSlot: number | undefined;
  readonly trippedAtTimestampMs: number | undefined;
  readonly tripReason: string | undefined;
  readonly metrics: ReadonlyMap<string, bigint>;
}

const INPUT_CTX: StepContext = {
  stepIndex: -1,
  slot: 0,
  timestampMs: 0,
  txId: "<input>",
  action: "<input>",
  txOutcome: "<none>",
};

const REQUIRED_ROOT_KEYS = [
  "schemaVersion",
  "seamId",
  "policy",
  "initialState",
  "steps",
] as const;

const REQUIRED_STATE_KEYS = [
  "halted",
  "tripCount",
  "peakEquity",
  "currentEquity",
] as const;

const REQUIRED_STEP_KEYS = [
  "txId",
  "slot",
  "timestampMs",
  "actor",
  "kind",
  "txOutcome",
  "actionExecuted",
  "attemptedTrip",
  "breachObserved",
  "preState",
  "postState",
] as const;

const findingSortKey = (f: RevertPersistenceFinding): string =>
  canonicalJson([
    f.stepIndex,
    f.slot,
    f.timestampMs,
    f.code,
    f.field,
    f.txId,
    f.message,
  ]);

const buildVerdict = (input: {
  readonly seamId: string;
  readonly evaluatedSteps: number;
  readonly breachCount: number;
  readonly persistedTripCount: number;
  readonly rolledBackTripCount: number;
  readonly finalHalted: boolean;
  readonly finalState: CircuitBreakerState | null;
  readonly findings: ReadonlyArray<RevertPersistenceFinding>;
}): RevertPersistenceVerdict => {
  const seamId = isNonBlankWellFormed(input.seamId) ? input.seamId : "<input>";
  const findings = kit.sortBy(input.findings, findingSortKey);
  const accepted = findings.length === 0;
  const evaluatedSteps = isSafeNat(input.evaluatedSteps)
    ? input.evaluatedSteps
    : 0;
  const breachCount = isSafeNat(input.breachCount) ? input.breachCount : 0;
  const persistedTripCount = isSafeNat(input.persistedTripCount)
    ? input.persistedTripCount
    : 0;
  const rolledBackTripCount = isSafeNat(input.rolledBackTripCount)
    ? input.rolledBackTripCount
    : 0;
  const verdictDigest = digestOf(REVERT_PERSISTENCE_SCHEMA_VERSION, [
    seamId,
    accepted,
    evaluatedSteps,
    breachCount,
    persistedTripCount,
    rolledBackTripCount,
    input.finalHalted,
    canonicalJson(input.finalState),
    canonicalJson(findings),
  ]);
  return {
    schemaVersion: REVERT_PERSISTENCE_SCHEMA_VERSION,
    seamId,
    accepted,
    evaluatedSteps,
    breachCount,
    persistedTripCount,
    rolledBackTripCount,
    finalHalted: input.finalHalted,
    finalState: input.finalState,
    findings,
    verdictDigest,
  };
};

const refuseInput = (
  seamId: string,
  findings: ReadonlyArray<RevertPersistenceFinding>
): RevertPersistenceVerdict =>
  buildVerdict({
    seamId,
    evaluatedSteps: 0,
    breachCount: 0,
    persistedTripCount: 0,
    rolledBackTripCount: 0,
    finalHalted: false,
    finalState: null,
    findings,
  });

const parseUint128 = (
  raw: string,
  ctx: StepContext,
  field: string,
  push: (f: RevertPersistenceFinding) => void
): bigint | undefined => {
  if (NEG_INT_RE.test(raw)) {
    push({
      ...ctx,
      field,
      expected: ">= 0",
      actual: raw,
      code: "negative-amount",
      message: `Negative exact integer amount ${raw} for ${field}`,
    });
    return undefined;
  }
  if (!UINT_RE.test(raw)) {
    push({
      ...ctx,
      field,
      expected: "canonical unsigned integer string",
      actual: raw,
      code: "invalid-amount",
      message: `Malformed exact integer amount ${raw} for ${field}`,
    });
    return undefined;
  }
  if (raw.length > 39) {
    push({
      ...ctx,
      field,
      expected: `<= ${MAX_U128.toString()}`,
      actual: raw,
      code: "integer-overflow",
      message: `Exact integer overflow for ${field}`,
    });
    return undefined;
  }
  const value = BigInt(raw);
  if (value > MAX_U128) {
    push({
      ...ctx,
      field,
      expected: `<= ${MAX_U128.toString()}`,
      actual: raw,
      code: "integer-overflow",
      message: `Exact integer exceeds u128 bound for ${field}`,
    });
    return undefined;
  }
  return value;
};

const checkMissingRequiredFields = (
  raw: unknown
): {
  readonly seamId: string;
  readonly findings: ReadonlyArray<RevertPersistenceFinding>;
} => {
  if (!isPlainRecord(raw)) return { seamId: "<input>", findings: [] };
  const seamId =
    Rec.has(raw, "seamId") && isNonBlankWellFormed(raw["seamId"])
      ? raw["seamId"]
      : "<input>";
  const findings: Array<RevertPersistenceFinding> = [];
  for (const key of REQUIRED_ROOT_KEYS) {
    if (!Rec.has(raw, key) || raw[key] === undefined)
      findings.push({
        ...INPUT_CTX,
        field: key,
        expected: "present",
        actual: "<missing>",
        code: "missing-required-field",
        message: `Missing required root field ${key}`,
      });
  }
  if (Rec.has(raw, "policy") && isPlainRecord(raw["policy"])) {
    const rawPolicy = raw["policy"];
    if (
      !Rec.has(rawPolicy, "maxDrawdownBps") ||
      rawPolicy["maxDrawdownBps"] === undefined
    )
      findings.push({
        ...INPUT_CTX,
        field: "policy.maxDrawdownBps",
        expected: "integer in [1, 10000]",
        actual: "<missing>",
        code: "missing-required-field",
        message: "Missing required policy field policy.maxDrawdownBps",
      });
  }
  if (Rec.has(raw, "initialState") && isPlainRecord(raw["initialState"])) {
    const init = raw["initialState"];
    for (const key of REQUIRED_STATE_KEYS) {
      if (!Rec.has(init, key) || init[key] === undefined)
        findings.push({
          ...INPUT_CTX,
          field: `initialState.${key}`,
          expected: "present",
          actual: "<missing>",
          code: "missing-required-field",
          message: `Missing required state field initialState.${key}`,
        });
    }
  }
  if (Rec.has(raw, "steps") && Arr.isArray(raw["steps"])) {
    for (let i = 0; i < raw["steps"].length; i += 1) {
      const stepRaw: unknown = raw["steps"][i];
      if (!isPlainRecord(stepRaw)) continue;
      const stepTxId =
        Rec.has(stepRaw, "txId") && isNonBlankWellFormed(stepRaw["txId"])
          ? stepRaw["txId"]
          : `step[${String(i)}]`;
      const stepSlot =
        Rec.has(stepRaw, "slot") && isSafeNat(stepRaw["slot"])
          ? stepRaw["slot"]
          : 0;
      const stepTs =
        Rec.has(stepRaw, "timestampMs") && isSafeNat(stepRaw["timestampMs"])
          ? stepRaw["timestampMs"]
          : 0;
      const stepAction =
        Rec.has(stepRaw, "kind") && isNonBlankWellFormed(stepRaw["kind"])
          ? stepRaw["kind"]
          : "<missing>";
      const stepOutcome =
        Rec.has(stepRaw, "txOutcome") &&
        isNonBlankWellFormed(stepRaw["txOutcome"])
          ? stepRaw["txOutcome"]
          : "<missing>";
      const ctx: StepContext = {
        stepIndex: i,
        slot: stepSlot,
        timestampMs: stepTs,
        txId: stepTxId,
        action: stepAction,
        txOutcome: stepOutcome,
      };
      for (const key of REQUIRED_STEP_KEYS) {
        if (!Rec.has(stepRaw, key) || stepRaw[key] === undefined)
          findings.push({
            ...ctx,
            field: `steps[${String(i)}].${key}`,
            expected: "present",
            actual: "<missing>",
            code: "missing-required-field",
            message: `Missing required step field ${key} at step ${String(i)}`,
          });
      }
      for (const stateKey of ["preState", "postState"] as const) {
        if (Rec.has(stepRaw, stateKey) && isPlainRecord(stepRaw[stateKey])) {
          const st = stepRaw[stateKey];
          for (const key of REQUIRED_STATE_KEYS) {
            if (!Rec.has(st, key) || st[key] === undefined)
              findings.push({
                ...ctx,
                field: `steps[${String(i)}].${stateKey}.${key}`,
                expected: "present",
                actual: "<missing>",
                code: "missing-required-field",
                message: `Missing required state field ${stateKey}.${key} at step ${String(i)}`,
              });
          }
        }
      }
    }
  }
  return { seamId, findings };
};

const parsePolicy = (
  raw: CircuitBreakerPolicy,
  push: (f: RevertPersistenceFinding) => void
): ParsedPolicy => {
  const breachComparison: ThresholdComparison = raw.breachComparison ?? "gte";
  const guardedList = raw.guardedActions ?? MANDATORY_GUARDED_ACTIONS;
  const declaredGuardedActions = new Set<RevertPersistenceActionKind>();
  for (const action of guardedList) {
    if (action === "tripBreaker" || action === "resetBreaker") {
      push({
        ...INPUT_CTX,
        field: "policy.guardedActions",
        expected: "operational actions excluding tripBreaker and resetBreaker",
        actual: action,
        code: "invalid-policy",
        message: `Control action ${action} cannot appear in policy.guardedActions`,
      });
      continue;
    }
    if (declaredGuardedActions.has(action)) {
      push({
        ...INPUT_CTX,
        field: "policy.guardedActions",
        expected: "unique guarded actions",
        actual: action,
        code: "invalid-policy",
        message: `Duplicate guarded action ${action} in policy.guardedActions`,
      });
      continue;
    }
    declaredGuardedActions.add(action);
  }
  for (const action of MANDATORY_GUARDED_ACTIONS) {
    if (!declaredGuardedActions.has(action))
      push({
        ...INPUT_CTX,
        field: "policy.guardedActions",
        expected: `mandatory guarded action ${action}`,
        actual: "<missing>",
        code: "invalid-policy",
        message: `Mandatory guarded action ${action} cannot be dropped by policy.guardedActions`,
      });
  }
  const guardedActions = new Set<RevertPersistenceActionKind>([
    ...MANDATORY_GUARDED_ACTIONS,
    ...declaredGuardedActions,
  ]);
  const additionalThresholds: Array<ParsedThresholdRule> = [];
  const seenMetrics = new Set<string>();
  for (const rule of raw.additionalThresholds ?? []) {
    if (seenMetrics.has(rule.metric)) {
      push({
        ...INPUT_CTX,
        field: `policy.additionalThresholds.${rule.metric}`,
        expected: "unique metric rule",
        actual: rule.metric,
        code: "duplicate-threshold-metric",
        message: `Duplicate additional threshold metric ${rule.metric}`,
      });
      continue;
    }
    seenMetrics.add(rule.metric);
    const maxVal = parseUint128(
      rule.maxValue,
      INPUT_CTX,
      `policy.additionalThresholds.${rule.metric}.maxValue`,
      push
    );
    if (maxVal !== undefined)
      additionalThresholds.push({
        metric: rule.metric,
        maxValue: maxVal,
        comparison: rule.comparison ?? breachComparison,
      });
  }
  const allowAuthorizedReset = raw.allowAuthorizedReset ?? false;
  const resetAuthorities = new Set<string>();
  for (const authority of raw.resetAuthorities ?? []) {
    if (resetAuthorities.has(authority)) {
      push({
        ...INPUT_CTX,
        field: "policy.resetAuthorities",
        expected: "unique reset authority identities",
        actual: authority,
        code: "invalid-policy",
        message: `Duplicate reset authority ${authority} in policy.resetAuthorities`,
      });
      continue;
    }
    resetAuthorities.add(authority);
  }
  if (allowAuthorizedReset && resetAuthorities.size === 0)
    push({
      ...INPUT_CTX,
      field: "policy.resetAuthorities",
      expected: "non-empty resetAuthorities when allowAuthorizedReset is true",
      actual: "[]",
      code: "invalid-policy",
      message:
        "allowAuthorizedReset requires at least one declared reset authority",
    });
  return {
    maxDrawdownBps: raw.maxDrawdownBps,
    breachComparison,
    guardedActions,
    additionalThresholds,
    allowAuthorizedReset,
    resetAuthorities,
    resetCooldownSlots: raw.resetCooldownSlots ?? 0,
    resetCooldownMs: raw.resetCooldownMs ?? 0,
    allowPeakRebaseOnReset: raw.allowPeakRebaseOnReset ?? false,
  };
};

const parseMetricsMap = (
  raw: Record<string, string> | undefined,
  ctx: StepContext,
  prefix: string,
  push: (f: RevertPersistenceFinding) => void
): ReadonlyMap<string, bigint> => {
  const out = new Map<string, bigint>();
  if (raw === undefined) return out;
  for (const key of ownKeysSorted(raw)) {
    const valStr = raw[key];
    if (valStr === undefined) continue;
    const parsed = parseUint128(valStr, ctx, `${prefix}.${key}`, push);
    if (parsed !== undefined) out.set(key, parsed);
  }
  return out;
};

const parseState = (
  raw: CircuitBreakerState,
  ctx: StepContext,
  prefix: string,
  push: (f: RevertPersistenceFinding) => void
): ParsedState | undefined => {
  const peakEquity = parseUint128(
    raw.peakEquity,
    ctx,
    `${prefix}.peakEquity`,
    push
  );
  const currentEquity = parseUint128(
    raw.currentEquity,
    ctx,
    `${prefix}.currentEquity`,
    push
  );
  const metrics = parseMetricsMap(raw.metrics, ctx, `${prefix}.metrics`, push);

  if (raw.halted) {
    if (raw.tripCount < 1)
      push({
        ...ctx,
        field: `${prefix}.tripCount`,
        expected: ">= 1",
        actual: String(raw.tripCount),
        code: "missing-trip-metadata",
        message: `Halted state ${prefix} must have tripCount >= 1`,
      });
    if (raw.trippedAtSlot === undefined)
      push({
        ...ctx,
        field: `${prefix}.trippedAtSlot`,
        expected: "present when halted is true",
        actual: "<missing>",
        code: "missing-trip-metadata",
        message: `Halted state ${prefix} is missing trippedAtSlot`,
      });
    if (raw.trippedAtTimestampMs === undefined)
      push({
        ...ctx,
        field: `${prefix}.trippedAtTimestampMs`,
        expected: "present when halted is true",
        actual: "<missing>",
        code: "missing-trip-metadata",
        message: `Halted state ${prefix} is missing trippedAtTimestampMs`,
      });
    if (raw.tripReason === undefined)
      push({
        ...ctx,
        field: `${prefix}.tripReason`,
        expected: "present when halted is true",
        actual: "<missing>",
        code: "missing-trip-metadata",
        message: `Halted state ${prefix} is missing tripReason`,
      });
  } else if (
    raw.trippedAtSlot !== undefined ||
    raw.trippedAtTimestampMs !== undefined ||
    raw.tripReason !== undefined
  ) {
    push({
      ...ctx,
      field: `${prefix}.tripReason`,
      expected: "trippedAtSlot, trippedAtTimestampMs, and tripReason omitted",
      actual: canonicalJson({
        trippedAtSlot: raw.trippedAtSlot ?? null,
        trippedAtTimestampMs: raw.trippedAtTimestampMs ?? null,
        tripReason: raw.tripReason ?? null,
      }),
      code: "spurious-trip-metadata",
      message: `Unhalted state ${prefix} must not carry active trip metadata`,
    });
  }

  if (peakEquity === undefined || currentEquity === undefined) return undefined;

  if (peakEquity < currentEquity)
    push({
      ...ctx,
      field: `${prefix}.peakEquity`,
      expected: `>= ${currentEquity.toString()}`,
      actual: peakEquity.toString(),
      code: "peak-equity-regression",
      message: `High-water mark ${prefix}.peakEquity is below currentEquity`,
    });

  return {
    halted: raw.halted,
    tripCount: raw.tripCount,
    peakEquity,
    currentEquity,
    trippedAtSlot: raw.trippedAtSlot,
    trippedAtTimestampMs: raw.trippedAtTimestampMs,
    tripReason: raw.tripReason,
    metrics,
  };
};

const isDrawdownBreached = (
  peakEquity: bigint,
  currentEquity: bigint,
  maxDrawdownBps: number,
  comparison: ThresholdComparison
): boolean => {
  if (peakEquity === 0n || currentEquity >= peakEquity) return false;
  const loss = peakEquity - currentEquity;
  const lhs = loss * BigInt(MAX_DRAWDOWN_BPS);
  const rhs = BigInt(maxDrawdownBps) * peakEquity;
  return comparison === "gt" ? lhs > rhs : lhs >= rhs;
};

const isRuleBreached = (value: bigint, rule: ParsedThresholdRule): boolean =>
  rule.comparison === "gt" ? value > rule.maxValue : value >= rule.maxValue;

const checkThresholdMetrics = (
  metrics: ReadonlyMap<string, bigint>,
  policy: ParsedPolicy,
  ctx: StepContext,
  prefix: string,
  requireAllDeclared: boolean,
  push: (f: RevertPersistenceFinding) => void
): boolean => {
  let breached = false;
  for (const rule of policy.additionalThresholds) {
    const val = metrics.get(rule.metric);
    if (val === undefined) {
      if (requireAllDeclared)
        push({
          ...ctx,
          field: `${prefix}.${rule.metric}`,
          expected: `declared metric ${rule.metric}`,
          actual: "<missing>",
          code: "missing-required-metric",
          message: `Missing required threshold metric ${rule.metric} in ${prefix}`,
        });
      continue;
    }
    if (isRuleBreached(val, rule)) breached = true;
  }
  return breached;
};

const stateCanonical = (state: ParsedState): string => {
  const metricEntries: Array<readonly [string, string]> = [];
  for (const key of Arr.sort(Array.from(state.metrics.keys()), Order.String)) {
    const v = state.metrics.get(key);
    if (v !== undefined) metricEntries.push([key, v.toString()]);
  }
  return canonicalJson({
    halted: state.halted,
    tripCount: state.tripCount,
    peakEquity: state.peakEquity.toString(),
    currentEquity: state.currentEquity.toString(),
    trippedAtSlot: state.trippedAtSlot ?? null,
    trippedAtTimestampMs: state.trippedAtTimestampMs ?? null,
    tripReason: state.tripReason ?? null,
    metrics: metricEntries,
  });
};

const statesEqual = (left: ParsedState, right: ParsedState): boolean =>
  stateCanonical(left) === stateCanonical(right);

const evaluateDecoded = (
  input: RevertPersistenceSeamInput
): RevertPersistenceVerdict => {
  const findings: Array<RevertPersistenceFinding> = [];
  const push = (f: RevertPersistenceFinding): void => {
    findings.push(f);
  };

  const policy = parsePolicy(input.policy, push);
  const initial = parseState(
    input.initialState,
    INPUT_CTX,
    "initialState",
    push
  );

  if (input.steps.length === 0)
    push({
      ...INPUT_CTX,
      field: "steps",
      expected: "at least 1 execution step",
      actual: "0",
      code: "empty-trace",
      message: "Revert-persistence trace must contain at least one step",
    });

  if (initial === undefined)
    return buildVerdict({
      seamId: input.seamId,
      evaluatedSteps: 0,
      breachCount: 0,
      persistedTripCount: 0,
      rolledBackTripCount: 0,
      finalHalted: input.initialState.halted,
      finalState: input.initialState,
      findings,
    });

  const initMetricsBreached = checkThresholdMetrics(
    initial.metrics,
    policy,
    INPUT_CTX,
    "initialState.metrics",
    true,
    push
  );
  const initDrawdownBreached = isDrawdownBreached(
    initial.peakEquity,
    initial.currentEquity,
    policy.maxDrawdownBps,
    policy.breachComparison
  );
  let latchedBreach = initial.halted;
  if (!initial.halted && (initDrawdownBreached || initMetricsBreached)) {
    latchedBreach = true;
    push({
      ...INPUT_CTX,
      field: "initialState.halted",
      expected: "true",
      actual: "false",
      code: "initial-state-unhalted-breach",
      message:
        "Initial state already breaches circuit-breaker threshold with halted=false",
    });
  }

  let prevState = initial;
  let prevSlot = initial.trippedAtSlot ?? 0;
  let prevTimestampMs = initial.trippedAtTimestampMs ?? 0;
  let hasPrevStep = false;
  let breachCount = 0;
  let persistedTripCount = 0;
  let rolledBackTripCount = 0;
  let finalRaw: CircuitBreakerState = input.initialState;
  let finalHalted = initial.halted;
  const seenTxIds = new Set<string>();

  for (let stepIndex = 0; stepIndex < input.steps.length; stepIndex += 1) {
    const step = input.steps[stepIndex];
    if (step === undefined) continue;
    const ctx: StepContext = {
      stepIndex,
      slot: step.slot,
      timestampMs: step.timestampMs,
      txId: step.txId,
      action: step.kind,
      txOutcome: step.txOutcome,
    };

    if (seenTxIds.has(step.txId))
      push({
        ...ctx,
        field: "txId",
        expected: "unique transaction identifier",
        actual: step.txId,
        code: "duplicate-tx-id",
        message: `Duplicate transaction id ${step.txId} at step ${String(stepIndex)}`,
      });
    else seenTxIds.add(step.txId);

    if (hasPrevStep) {
      if (step.slot < prevSlot)
        push({
          ...ctx,
          field: "slot",
          expected: `>= ${String(prevSlot)}`,
          actual: String(step.slot),
          code: "non-monotonic-slot",
          message: `Slot regressed from ${String(prevSlot)} to ${String(step.slot)}`,
        });
      if (step.timestampMs < prevTimestampMs)
        push({
          ...ctx,
          field: "timestampMs",
          expected: `>= ${String(prevTimestampMs)}`,
          actual: String(step.timestampMs),
          code: "non-monotonic-timestamp",
          message: `Timestamp regressed from ${String(prevTimestampMs)} to ${String(step.timestampMs)}`,
        });
    } else {
      if (
        initial.trippedAtSlot !== undefined &&
        step.slot < initial.trippedAtSlot
      )
        push({
          ...ctx,
          field: "slot",
          expected: `>= ${String(initial.trippedAtSlot)}`,
          actual: String(step.slot),
          code: "non-monotonic-slot",
          message: `First step slot ${String(step.slot)} precedes initial trippedAtSlot ${String(initial.trippedAtSlot)}`,
        });
      if (
        initial.trippedAtTimestampMs !== undefined &&
        step.timestampMs < initial.trippedAtTimestampMs
      )
        push({
          ...ctx,
          field: "timestampMs",
          expected: `>= ${String(initial.trippedAtTimestampMs)}`,
          actual: String(step.timestampMs),
          code: "non-monotonic-timestamp",
          message: `First step timestampMs ${String(step.timestampMs)} precedes initial trippedAtTimestampMs ${String(initial.trippedAtTimestampMs)}`,
        });
    }
    prevSlot = step.slot;
    prevTimestampMs = step.timestampMs;
    hasPrevStep = true;

    const pre = parseState(step.preState, ctx, "preState", push);
    const post = parseState(step.postState, ctx, "postState", push);
    const evaluatedEquity =
      step.evaluatedEquity === undefined
        ? undefined
        : parseUint128(step.evaluatedEquity, ctx, "evaluatedEquity", push);
    const evaluatedMetrics = parseMetricsMap(
      step.evaluatedMetrics,
      ctx,
      "evaluatedMetrics",
      push
    );

    if (pre === undefined || post === undefined) {
      finalRaw = step.postState;
      finalHalted = step.postState.halted;
      continue;
    }

    if (!statesEqual(prevState, pre))
      push({
        ...ctx,
        field: "preState",
        expected: stateCanonical(prevState),
        actual: stateCanonical(pre),
        code: "state-continuity-violation",
        message: `Step ${String(stepIndex)} preState does not match prior persisted state`,
      });

    const evidenceRequired =
      step.kind !== "tripBreaker" &&
      !(pre.halted && step.txOutcome === "reverted");
    if (evidenceRequired && step.evaluatedEquity === undefined)
      push({
        ...ctx,
        field: "evaluatedEquity",
        expected: "evaluated equity evidence",
        actual: "<missing>",
        code: "missing-evaluation-evidence",
        message: `Risk-evaluating ${step.kind} step omitted evaluatedEquity, so its breach outcome cannot be checked`,
      });

    const preMetricsBreached = checkThresholdMetrics(
      pre.metrics,
      policy,
      ctx,
      "preState.metrics",
      true,
      push
    );
    const postMetricsBreached = checkThresholdMetrics(
      post.metrics,
      policy,
      ctx,
      "postState.metrics",
      true,
      push
    );
    const evalMetricsBreached = checkThresholdMetrics(
      evaluatedMetrics,
      policy,
      ctx,
      "evaluatedMetrics",
      evidenceRequired,
      push
    );

    const isAuthorizedPeakRebase =
      step.kind === "resetBreaker" &&
      step.txOutcome === "committed" &&
      policy.allowAuthorizedReset &&
      policy.resetAuthorities.has(step.actor) &&
      policy.allowPeakRebaseOnReset &&
      step.rebasePeakEquity === true;
    const effectivePeak =
      isAuthorizedPeakRebase || post.peakEquity > pre.peakEquity
        ? post.peakEquity
        : pre.peakEquity;
    const preDrawdownBreached = isDrawdownBreached(
      pre.peakEquity,
      pre.currentEquity,
      policy.maxDrawdownBps,
      policy.breachComparison
    );
    const postDrawdownBreached = isDrawdownBreached(
      post.peakEquity,
      post.currentEquity,
      policy.maxDrawdownBps,
      policy.breachComparison
    );
    const evalDrawdownBreached =
      evaluatedEquity !== undefined &&
      isDrawdownBreached(
        effectivePeak,
        evaluatedEquity,
        policy.maxDrawdownBps,
        policy.breachComparison
      );

    const stepBreached =
      step.breachObserved ||
      preDrawdownBreached ||
      postDrawdownBreached ||
      evalDrawdownBreached ||
      preMetricsBreached ||
      postMetricsBreached ||
      evalMetricsBreached;

    if (stepBreached) breachCount += 1;

    const isGuarded = policy.guardedActions.has(step.kind);
    const wasLatchedBeforeStep = latchedBreach;

    if (post.peakEquity < pre.peakEquity) {
      if (!isAuthorizedPeakRebase)
        push({
          ...ctx,
          field: "postState.peakEquity",
          expected: `>= ${pre.peakEquity.toString()}`,
          actual: post.peakEquity.toString(),
          code: "peak-equity-regression",
          message: `High-water mark peakEquity decreased from ${pre.peakEquity.toString()} to ${post.peakEquity.toString()}`,
        });
    }

    if (post.tripCount < pre.tripCount)
      push({
        ...ctx,
        field: "postState.tripCount",
        expected: `>= ${String(pre.tripCount)}`,
        actual: String(post.tripCount),
        code: "trip-counter-regression",
        message: `Circuit-breaker tripCount regressed from ${String(pre.tripCount)} to ${String(post.tripCount)}`,
      });

    if (step.txOutcome === "reverted") {
      if (step.actionExecuted)
        push({
          ...ctx,
          field: "actionExecuted",
          expected: "false",
          actual: "true",
          code: "reverted-action-executed",
          message: "Reverted transaction cannot report actionExecuted=true",
        });

      if (!statesEqual(pre, post))
        push({
          ...ctx,
          field: "postState",
          expected: stateCanonical(pre),
          actual: stateCanonical(post),
          code: "reverted-state-mutation",
          message:
            "Reverted transaction must roll back postState identically to preState",
        });

      if (pre.halted && !post.halted)
        push({
          ...ctx,
          field: "postState.halted",
          expected: "true",
          actual: "false",
          code: "silent-breaker-clear",
          message: "Reverted transaction cleared an already persisted breaker",
        });

      if (
        !pre.halted &&
        (step.attemptedTrip || stepBreached || step.kind === "tripBreaker")
      ) {
        rolledBackTripCount += 1;
        latchedBreach = true;
        push({
          ...ctx,
          field: "postState.halted",
          expected: "committed-trip with persisted halted=true",
          actual: `txOutcome=reverted,postState.halted=${String(post.halted)}`,
          code: "trip-rolled-back-on-revert",
          message:
            "Circuit-breaker trip was rolled back inside an atomic transaction revert",
        });
        if (stepBreached)
          push({
            ...ctx,
            field: "postState.halted",
            expected: "true (persisted across boundary)",
            actual: String(post.halted),
            code: "breach-unpersisted",
            message:
              "Threshold breach left circuit breaker unpersisted after revert",
          });
      }
    } else if (step.txOutcome === "committed-trip") {
      if (step.kind === "resetBreaker")
        push({
          ...ctx,
          field: "kind",
          expected: "non-reset action for committed-trip",
          actual: "resetBreaker",
          code: "invalid-breaker-reset",
          message: "resetBreaker cannot have txOutcome=committed-trip",
        });

      if (step.actionExecuted)
        push({
          ...ctx,
          field: "actionExecuted",
          expected: "false",
          actual: "true",
          code: "trip-executed-guarded-action",
          message:
            "Committed circuit-breaker trip must halt without executing the action",
        });

      if (!post.halted) {
        latchedBreach = true;
        push({
          ...ctx,
          field: "postState.halted",
          expected: "true",
          actual: "false",
          code: "breach-unpersisted",
          message: "committed-trip transaction failed to persist halted=true",
        });
      } else if (!pre.halted) {
        if (post.tripCount !== pre.tripCount + 1)
          push({
            ...ctx,
            field: "postState.tripCount",
            expected: String(pre.tripCount + 1),
            actual: String(post.tripCount),
            code: "trip-counter-regression",
            message:
              "Initial committed-trip transition must increment tripCount by exactly 1",
          });
        if (post.trippedAtSlot !== step.slot)
          push({
            ...ctx,
            field: "postState.trippedAtSlot",
            expected: String(step.slot),
            actual: String(post.trippedAtSlot ?? "<missing>"),
            code: "trip-metadata-mismatch",
            message:
              "Committed trip trippedAtSlot does not match tripping step slot",
          });
        if (post.trippedAtTimestampMs !== step.timestampMs)
          push({
            ...ctx,
            field: "postState.trippedAtTimestampMs",
            expected: String(step.timestampMs),
            actual: String(post.trippedAtTimestampMs ?? "<missing>"),
            code: "trip-metadata-mismatch",
            message:
              "Committed trip trippedAtTimestampMs does not match tripping step timestampMs",
          });
        if (!stepBreached && !step.attemptedTrip && step.kind !== "tripBreaker")
          push({
            ...ctx,
            field: "txOutcome",
            expected: "attemptedTrip=true, breachObserved=true, or tripBreaker",
            actual: "committed-trip without trip trigger",
            code: "unclassified-trip-outcome",
            message:
              "committed-trip transition requires a breach, attemptedTrip, or tripBreaker action",
          });
        persistedTripCount += 1;
        latchedBreach = true;
      } else {
        if (post.tripCount > pre.tripCount + 1)
          push({
            ...ctx,
            field: "postState.tripCount",
            expected: `${String(pre.tripCount)} or ${String(pre.tripCount + 1)}`,
            actual: String(post.tripCount),
            code: "trip-counter-regression",
            message:
              "Repeated committed-trip incremented tripCount by more than 1",
          });
        else if (post.tripCount === pre.tripCount) {
          if (
            post.trippedAtSlot !== pre.trippedAtSlot ||
            post.trippedAtTimestampMs !== pre.trippedAtTimestampMs ||
            post.tripReason !== pre.tripReason
          )
            push({
              ...ctx,
              field: "postState.trippedAtSlot",
              expected: canonicalJson({
                trippedAtSlot: pre.trippedAtSlot ?? null,
                trippedAtTimestampMs: pre.trippedAtTimestampMs ?? null,
                tripReason: pre.tripReason ?? null,
              }),
              actual: canonicalJson({
                trippedAtSlot: post.trippedAtSlot ?? null,
                trippedAtTimestampMs: post.trippedAtTimestampMs ?? null,
                tripReason: post.tripReason ?? null,
              }),
              code: "trip-metadata-mismatch",
              message:
                "Idempotent committed-trip mutated existing trip metadata",
            });
        } else {
          if (post.trippedAtSlot !== step.slot)
            push({
              ...ctx,
              field: "postState.trippedAtSlot",
              expected: String(step.slot),
              actual: String(post.trippedAtSlot ?? "<missing>"),
              code: "trip-metadata-mismatch",
              message:
                "Re-tripped breaker trippedAtSlot does not match step slot",
            });
          if (post.trippedAtTimestampMs !== step.timestampMs)
            push({
              ...ctx,
              field: "postState.trippedAtTimestampMs",
              expected: String(step.timestampMs),
              actual: String(post.trippedAtTimestampMs ?? "<missing>"),
              code: "trip-metadata-mismatch",
              message:
                "Re-tripped breaker trippedAtTimestampMs does not match step timestampMs",
            });
          persistedTripCount += 1;
        }
        latchedBreach = true;
      }
    } else if (step.kind === "resetBreaker") {
      let resetValid = true;
      if (
        !policy.allowAuthorizedReset ||
        !policy.resetAuthorities.has(step.actor)
      ) {
        resetValid = false;
        push({
          ...ctx,
          field: "actor",
          expected: policy.allowAuthorizedReset
            ? "declared reset authority"
            : "resets disabled by policy",
          actual: step.actor,
          code: "unauthorized-breaker-reset",
          message: `Actor ${step.actor} is not authorized to reset circuit breaker`,
        });
      }
      if (!pre.halted) {
        resetValid = false;
        push({
          ...ctx,
          field: "preState.halted",
          expected: "true",
          actual: "false",
          code: "invalid-breaker-reset",
          message: "Cannot reset circuit breaker when preState.halted is false",
        });
      }
      if (post.halted) {
        resetValid = false;
        push({
          ...ctx,
          field: "postState.halted",
          expected: "false",
          actual: "true",
          code: "invalid-breaker-reset",
          message:
            "Committed resetBreaker must clear postState.halted to false",
        });
      }
      if (post.tripCount !== pre.tripCount) {
        resetValid = false;
        push({
          ...ctx,
          field: "postState.tripCount",
          expected: String(pre.tripCount),
          actual: String(post.tripCount),
          code: "trip-counter-regression",
          message: "resetBreaker must preserve historical tripCount",
        });
      }
      if (
        pre.trippedAtSlot !== undefined &&
        step.slot - pre.trippedAtSlot < policy.resetCooldownSlots
      ) {
        resetValid = false;
        push({
          ...ctx,
          field: "slot",
          expected: `>= ${String(pre.trippedAtSlot + policy.resetCooldownSlots)}`,
          actual: String(step.slot),
          code: "premature-breaker-reset",
          message: "resetBreaker occurred before resetCooldownSlots elapsed",
        });
      }
      if (
        pre.trippedAtTimestampMs !== undefined &&
        step.timestampMs - pre.trippedAtTimestampMs < policy.resetCooldownMs
      ) {
        resetValid = false;
        push({
          ...ctx,
          field: "timestampMs",
          expected: `>= ${String(pre.trippedAtTimestampMs + policy.resetCooldownMs)}`,
          actual: String(step.timestampMs),
          code: "premature-breaker-reset",
          message: "resetBreaker occurred before resetCooldownMs elapsed",
        });
      }
      if (
        postDrawdownBreached ||
        postMetricsBreached ||
        evalDrawdownBreached ||
        evalMetricsBreached ||
        step.breachObserved
      ) {
        resetValid = false;
        push({
          ...ctx,
          field: "postState.currentEquity",
          expected: "post-reset state strictly within safety thresholds",
          actual: post.currentEquity.toString(),
          code: "reset-while-breached",
          message:
            "Cannot reset circuit breaker while safety threshold remains breached",
        });
      }
      if (resetValid) latchedBreach = false;
    } else {
      if (!pre.halted && post.halted) {
        latchedBreach = true;
        push({
          ...ctx,
          field: "txOutcome",
          expected: "committed-trip",
          actual: "committed",
          code: "unclassified-trip-outcome",
          message:
            "Breaker trip transition must be recorded with txOutcome=committed-trip",
        });
        if (step.actionExecuted && isGuarded)
          push({
            ...ctx,
            field: "actionExecuted",
            expected: "false",
            actual: "true",
            code: "trip-executed-guarded-action",
            message:
              "Transaction that tripped circuit breaker also executed a guarded action",
          });
      }

      if (pre.halted && !post.halted)
        push({
          ...ctx,
          field: "postState.halted",
          expected: "true",
          actual: "false",
          code: "silent-breaker-clear",
          message: `Non-reset ${step.kind} transaction silently cleared halted breaker`,
        });

      if (!pre.halted && !post.halted && post.tripCount !== pre.tripCount)
        push({
          ...ctx,
          field: "postState.tripCount",
          expected: String(pre.tripCount),
          actual: String(post.tripCount),
          code: "trip-metadata-mismatch",
          message:
            "Non-trip committed step mutated tripCount without persisting halted=true",
        });

      if (pre.halted && post.halted) {
        if (post.tripCount !== pre.tripCount)
          push({
            ...ctx,
            field: "postState.tripCount",
            expected: String(pre.tripCount),
            actual: String(post.tripCount),
            code: "trip-counter-regression",
            message: "Non-trip committed step mutated tripCount while halted",
          });
        if (
          post.trippedAtSlot !== pre.trippedAtSlot ||
          post.trippedAtTimestampMs !== pre.trippedAtTimestampMs ||
          post.tripReason !== pre.tripReason
        )
          push({
            ...ctx,
            field: "postState.trippedAtSlot",
            expected: canonicalJson({
              trippedAtSlot: pre.trippedAtSlot ?? null,
              trippedAtTimestampMs: pre.trippedAtTimestampMs ?? null,
              tripReason: pre.tripReason ?? null,
            }),
            actual: canonicalJson({
              trippedAtSlot: post.trippedAtSlot ?? null,
              trippedAtTimestampMs: post.trippedAtTimestampMs ?? null,
              tripReason: post.tripReason ?? null,
            }),
            code: "trip-metadata-mismatch",
            message:
              "Non-trip committed step mutated persisted trip metadata while halted",
          });
      }

      if (pre.halted && isGuarded)
        push({
          ...ctx,
          field: "actionExecuted",
          expected: "reverted or committed-trip with actionExecuted=false",
          actual: `txOutcome=committed,actionExecuted=${String(step.actionExecuted)}`,
          code: "action-allowed-while-halted",
          message: `Guarded action ${step.kind} committed while circuit breaker was halted`,
        });

      if (stepBreached) {
        latchedBreach = true;
        if (!post.halted)
          push({
            ...ctx,
            field: "postState.halted",
            expected: "true",
            actual: "false",
            code: "breach-unpersisted",
            message: `Threshold breach during ${step.kind} left postState.halted=false`,
          });
        if (step.actionExecuted && isGuarded)
          push({
            ...ctx,
            field: "actionExecuted",
            expected: "false",
            actual: "true",
            code: "action-executed-on-breach",
            message: `Guarded action ${step.kind} executed despite safety threshold breach`,
          });
      } else if (
        (step.attemptedTrip || step.kind === "tripBreaker") &&
        !post.halted
      ) {
        latchedBreach = true;
        push({
          ...ctx,
          field: "postState.halted",
          expected: "true",
          actual: "false",
          code: "breach-unpersisted",
          message:
            "Step attempted to trip circuit breaker but left postState.halted=false",
        });
      }

      if (wasLatchedBeforeStep && isGuarded)
        push({
          ...ctx,
          field: "kind",
          expected: "blocked until authorized reset",
          actual: `${step.kind} (actionExecuted=${String(step.actionExecuted)})`,
          code: "subsequent-action-past-breach",
          message: `Subsequent guarded action ${step.kind} was allowed past an uncleared breach`,
        });
    }

    if (
      wasLatchedBeforeStep &&
      isGuarded &&
      step.actionExecuted &&
      step.txOutcome !== "committed"
    )
      push({
        ...ctx,
        field: "actionExecuted",
        expected: "false",
        actual: "true",
        code: "subsequent-action-past-breach",
        message: `Subsequent guarded action ${step.kind} executed past an uncleared breach`,
      });

    prevState = post;
    finalRaw = step.postState;
    finalHalted = post.halted;
  }

  return buildVerdict({
    seamId: input.seamId,
    evaluatedSteps: input.steps.length,
    breachCount,
    persistedTripCount,
    rolledBackTripCount,
    finalHalted,
    finalState: finalRaw,
    findings,
  });
};

const evaluateUnknownRevertPersistence = (
  raw: unknown
): RevertPersistenceVerdict => {
  const missing = checkMissingRequiredFields(raw);
  if (missing.findings.length > 0)
    return refuseInput(missing.seamId, missing.findings);
  const decoded = S.decodeUnknownResult(RevertPersistenceSeamInput)(
    raw,
    strict
  );
  if (Result.isFailure(decoded))
    return refuseInput(missing.seamId, [
      {
        ...INPUT_CTX,
        field: "<input>",
        expected: "valid RevertPersistenceSeamInput",
        actual: decoded.failure.message,
        code: "invalid-input",
        message: `Invalid revert-persistence seam input: ${decoded.failure.message}`,
      },
    ]);
  return evaluateDecoded(decoded.success);
};

export const evaluateRevertPersistenceSeam = (
  input: RevertPersistenceSeamInput
): RevertPersistenceVerdict => evaluateUnknownRevertPersistence(input);

export const evaluateRevertPersistenceSeamJson = (
  raw: string
): RevertPersistenceVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseInput("<input>", [
      {
        ...INPUT_CTX,
        field: "<json>",
        expected: "strict RFC 8259 JSON",
        actual: parsed.failure.message,
        code: "invalid-input",
        message: parsed.failure.message,
      },
    ]);
  return evaluateUnknownRevertPersistence(parsed.success);
};
