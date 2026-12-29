import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import {
  isAttributionToken,
  parseStructuredKillOutput,
  sealTraceDiffReceipt,
  type TraceDiffReceipt,
} from "../contract/index.ts";
import { isRec } from "./proc.ts";
import type {
  TraceDiffOptions,
  TraceDiffOutcome,
  TraceEntrypoint,
} from "./trace-diff.ts";

type Diff = (
  refSteps: ReadonlyArray<unknown>,
  portSteps: ReadonlyArray<unknown>,
  options: TraceDiffOptions
) => TraceDiffOutcome;

const entryOf = (v: unknown): TraceEntrypoint | undefined =>
  isRec(v) &&
  typeof v["entrypoint"] === "string" &&
  typeof v["digest"] === "string"
    ? { entrypoint: v["entrypoint"], digest: v["digest"] }
    : undefined;

const arrOf = (v: unknown): ReadonlyArray<unknown> | undefined =>
  Arr.isArray(v) ? v : undefined;

const normalize = (raw: unknown, refSteps: ReadonlyArray<unknown>) => {
  if (Arr.isArray(raw))
    return {
      referenceSteps: refSteps,
      portSteps: raw,
      hasExpectedInvariantId: false,
      expectedInvariantId: undefined,
      hasExpectedErrorCode: false,
      expectedErrorCode: undefined,
    };
  if (!isRec(raw)) return undefined;
  const [ref, port] = [raw["reference"], raw["port"]];
  const portSteps =
    arrOf(raw["portSteps"]) ?? arrOf(raw["steps"]) ?? arrOf(port);
  if (portSteps === undefined) return undefined;
  const [rEntry, pEntry] = [entryOf(ref), entryOf(port)];
  const hasExpectedInvariantId = "expectedInvariantId" in raw;
  const hasExpectedErrorCode = "expectedErrorCode" in raw;
  const rawInv = raw["expectedInvariantId"];
  const rawErr = raw["expectedErrorCode"];
  if (hasExpectedInvariantId && !isAttributionToken(rawInv)) return undefined;
  if (hasExpectedErrorCode && !isAttributionToken(rawErr)) return undefined;
  return {
    referenceSteps:
      arrOf(raw["referenceSteps"]) ??
      arrOf(raw["refSteps"]) ??
      arrOf(ref) ??
      refSteps,
    portSteps,
    hasExpectedInvariantId,
    expectedInvariantId: typeof rawInv === "string" ? rawInv : undefined,
    hasExpectedErrorCode,
    expectedErrorCode: typeof rawErr === "string" ? rawErr : undefined,
    ...(rEntry === undefined ? {} : { reference: rEntry }),
    ...(pEntry === undefined ? {} : { port: pEntry }),
  };
};

const INVARIANT_FIELD_NAMES = new Set([
  "invariantId",
  "invariant_id",
  "invariant",
]);
const ERROR_CODE_FIELD_NAMES = new Set([
  "errorCode",
  "error_code",
  "code",
  "error",
]);
const EVIDENCE_SKIP_KEYS = new Set([
  "expected",
  "expectedInvariantId",
  "expectedErrorCode",
  "expectedInvariant",
  "expectedCode",
  "reference",
  "referenceValue",
  "baseline",
  "spec",
]);

const fieldNameOf = (fieldPath: string): string | undefined => {
  const bracket = /\["([^"]+)"\]$/u.exec(fieldPath);
  if (bracket?.[1] !== undefined) return bracket[1];
  const parts = Str.split(".")(fieldPath);
  const last = parts[parts.length - 1];
  if (last === undefined || Str.includes("[")(last)) return undefined;
  return last;
};

const collectValueEvidence = (
  value: unknown,
  invSet: Set<string>,
  errSet: Set<string>,
  depth = 0
): void => {
  if (depth > 8 || value === null || typeof value !== "object") return;
  if (Arr.isArray(value)) {
    for (const item of value)
      collectValueEvidence(item, invSet, errSet, depth + 1);
    return;
  }
  if (!isRec(value)) return;
  for (const [k, v] of Rec.toEntries(value)) {
    if (EVIDENCE_SKIP_KEYS.has(k)) continue;
    if (INVARIANT_FIELD_NAMES.has(k) && isAttributionToken(v)) invSet.add(v);
    else if (ERROR_CODE_FIELD_NAMES.has(k) && isAttributionToken(v))
      errSet.add(v);
    else if (typeof v === "object" && v !== null)
      collectValueEvidence(v, invSet, errSet, depth + 1);
  }
};

const matchesDivergenceExpectation = (
  receipt: TraceDiffReceipt,
  expectedInvariantId: string | undefined,
  expectedErrorCode: string | undefined
): boolean => {
  const div = receipt.firstDivergence;
  if (div === null) return false;
  const parsed = parseStructuredKillOutput(div.message);
  const invSet = new Set<string>(
    parsed.genericCrash ? [] : parsed.invariantIds
  );
  const errSet = new Set<string>(parsed.genericCrash ? [] : parsed.errorCodes);
  const term = fieldNameOf(div.fieldPath);
  if (term !== undefined && INVARIANT_FIELD_NAMES.has(term)) {
    if (isAttributionToken(div.portValue)) invSet.add(div.portValue);
  }
  if (term !== undefined && ERROR_CODE_FIELD_NAMES.has(term)) {
    if (isAttributionToken(div.portValue)) errSet.add(div.portValue);
  }
  if (isRec(div.portValue) || Arr.isArray(div.portValue)) {
    collectValueEvidence(div.portValue, invSet, errSet);
  }
  if (expectedInvariantId !== undefined) {
    const invMatched = invSet.has(expectedInvariantId);
    if (!invMatched) return false;
  }
  if (expectedErrorCode !== undefined) {
    const errMatched = errSet.has(expectedErrorCode);
    if (!errMatched) return false;
  }
  return true;
};

const vacuous = (receipt: TraceDiffReceipt): TraceDiffOutcome => {
  const { receiptDigest: _ignored, ...body } = receipt;
  return {
    receipt: sealTraceDiffReceipt({
      ...body,
      verdict: "VACUOUS_CHECK",
      firstDivergence: null,
      minimalPrefix: [],
    }),
    vector: null,
  };
};

export const withControl: {
  (
    options: TraceDiffOptions,
    refSteps: ReadonlyArray<unknown>,
    diff: Diff
  ): (primary: TraceDiffOutcome) => TraceDiffOutcome;
  (
    primary: TraceDiffOutcome,
    options: TraceDiffOptions,
    refSteps: ReadonlyArray<unknown>,
    diff: Diff
  ): TraceDiffOutcome;
} = dual(
  4,
  (
    primary: TraceDiffOutcome,
    options: TraceDiffOptions,
    refSteps: ReadonlyArray<unknown>,
    diff: Diff
  ): TraceDiffOutcome => {
    if (options.negativeControl === undefined) return primary;
    const control = normalize(options.negativeControl, refSteps);
    if (control === undefined) return vacuous(primary.receipt);
    const { negativeControl: _ignored, ...rest } = options;
    const neg = diff(control.referenceSteps, control.portSteps, {
      ...rest,
      ...(control.reference === undefined
        ? {}
        : { reference: control.reference }),
      ...(control.port === undefined ? {} : { port: control.port }),
    });
    if (neg.receipt.verdict !== "diverged") return vacuous(neg.receipt);
    if (
      (control.hasExpectedInvariantId || control.hasExpectedErrorCode) &&
      !matchesDivergenceExpectation(
        neg.receipt,
        control.expectedInvariantId,
        control.expectedErrorCode
      )
    )
      return vacuous(neg.receipt);
    return primary;
  }
);
