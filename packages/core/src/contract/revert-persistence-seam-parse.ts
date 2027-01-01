import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";

import { canonicalJson } from "./receipt.ts";
import {
  type CircuitBreakerState,
  INPUT_CTX,
  MAX_U128,
  NEG_INT_RE,
  type ParsedState,
  type ParsedThresholdRule,
  REVERT_PERSISTENCE_SCHEMA_VERSION,
  type RevertPersistenceFinding,
  type RevertPersistenceVerdict,
  type StepContext,
  UINT_RE,
} from "./revert-persistence-seam-schema.ts";
import {
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  ownKeysSorted,
} from "./seam-value.ts";
import { digestOf, kit } from "./text.ts";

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

const isRuleBreached = (value: bigint, rule: ParsedThresholdRule): boolean =>
  rule.comparison === "gt" ? value > rule.maxValue : value >= rule.maxValue;

const checkThresholdMetrics = (
  metrics: ReadonlyMap<string, bigint>,
  additionalThresholds: ReadonlyArray<ParsedThresholdRule>,
  ctx: StepContext,
  prefix: string,
  requireAllDeclared: boolean,
  push: (f: RevertPersistenceFinding) => void
): boolean => {
  let breached = false;
  for (const rule of additionalThresholds) {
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

export const revertPersistenceParseOps = {
  buildVerdict,
  parseUint128,
  checkMissingRequiredFields,
  parseMetricsMap,
  parseState,
  checkThresholdMetrics,
  stateCanonical,
};
