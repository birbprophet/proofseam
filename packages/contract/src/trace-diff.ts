import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { Sha256Digest, sha256Digest } from "./merkle.ts";
import { WellFormedString } from "./text.ts";

const Nat = S.Int.check(S.isGreaterThanOrEqualTo(0));
const Pos = S.Int.check(S.isGreaterThanOrEqualTo(1));
const NonNegativeFinite = S.Finite.check(S.isGreaterThanOrEqualTo(0));

export const TRACE_DIFF_SCHEMA_VERSION = "proofseam.trace-diff.v1";
export const TRACE_SEAMS_SCHEMA_VERSION = "proofseam.trace-seams.v1";

export const TraceStep = S.Struct({
  tick: Nat,
  state: S.Record(S.String, S.Unknown),
  actions: S.optionalKey(S.Unknown),
  events: S.optionalKey(S.Array(S.Unknown)),
});
export type TraceStep = typeof TraceStep.Type;

export const TracePrecision = S.Literals(["f64", "f32"]);
export type TracePrecision = typeof TracePrecision.Type;

const exactFields = { mode: S.Literal("exact") };
const ulpFields = {
  mode: S.Literal("ulp"),
  maxUlps: Nat,
  precision: S.optionalKey(TracePrecision),
};
const absFields = { mode: S.Literal("abs"), epsilon: NonNegativeFinite };

export const TraceFieldTolerance = S.Union([
  S.Struct(exactFields),
  S.Struct(ulpFields),
  S.Struct(absFields),
]);
export type TraceFieldTolerance = typeof TraceFieldTolerance.Type;

const overrides = {
  fieldTolerances: S.optionalKey(S.Record(S.String, TraceFieldTolerance)),
};
export const TraceTolerance = S.Union([
  S.Struct({ ...exactFields, ...overrides }),
  S.Struct({ ...ulpFields, ...overrides }),
  S.Struct({ ...absFields, ...overrides }),
]);
export type TraceTolerance = typeof TraceTolerance.Type;

export const TraceDivergencePhase = S.Literals([
  "actions",
  "state",
  "events",
  "length",
  "tick-order",
  "schema",
]);
export type TraceDivergencePhase = typeof TraceDivergencePhase.Type;

export const TraceDivergence = S.Struct({
  tick: Nat,
  phase: TraceDivergencePhase,
  fieldPath: S.String,
  refValue: S.optionalKey(S.Unknown),
  portValue: S.optionalKey(S.Unknown),
  ulpDelta: S.optionalKey(S.Number),
  absDelta: S.optionalKey(S.Number),
  minimalPrefixLength: Pos,
  message: S.String,
});
export type TraceDivergence = typeof TraceDivergence.Type;

export const TraceDiffVerdict = S.Literals([
  "equivalent",
  "diverged",
  "incomplete",
]);
export type TraceDiffVerdict = typeof TraceDiffVerdict.Type;

export const TraceDiffReceipt = S.Struct({
  schemaVersion: S.Literal(TRACE_DIFF_SCHEMA_VERSION),
  seamId: WellFormedString,
  referenceEntrypoint: WellFormedString,
  referenceDigest: Sha256Digest,
  portEntrypoint: WellFormedString,
  portDigest: Sha256Digest,
  seed: S.optionalKey(S.Union([S.Finite, S.String])),
  ticksChecked: Nat,
  expectedMinTicks: Pos,
  tolerance: TraceTolerance,
  verdict: TraceDiffVerdict,
  firstDivergence: S.NullOr(TraceDivergence),
  minimalPrefix: S.Array(TraceStep),
  receiptDigest: Sha256Digest,
});
export type TraceDiffReceipt = typeof TraceDiffReceipt.Type;
export type TraceDiffReceiptBody = Omit<TraceDiffReceipt, "receiptDigest">;

export const TRACE_VECTOR_SCHEMA_VERSION = "proofseam.trace-diff-vector.v1";

export const TraceFailingVector = S.Struct({
  schemaVersion: S.Literal(TRACE_VECTOR_SCHEMA_VERSION),
  seamId: WellFormedString,
  receiptDigest: Sha256Digest,
  tolerance: TraceTolerance,
  divergence: TraceDivergence,
  referenceSteps: S.Array(TraceStep),
  portSteps: S.Array(TraceStep),
});
export type TraceFailingVector = typeof TraceFailingVector.Type;

export const TraceSeamRequirement = S.Struct({
  seamId: WellFormedString,
  referenceEntrypoint: WellFormedString,
  portEntrypoint: WellFormedString,
  minTicks: Pos,
  tolerance: TraceTolerance,
});
export type TraceSeamRequirement = typeof TraceSeamRequirement.Type;

export const TraceSeamManifest = S.Struct({
  schemaVersion: S.Literal(TRACE_SEAMS_SCHEMA_VERSION),
  seams: S.Array(TraceSeamRequirement),
});
export type TraceSeamManifest = typeof TraceSeamManifest.Type;

export const TraceSeamRefusalReason = S.Literals([
  "empty-manifest",
  "duplicate-seam",
  "missing-receipt",
  "malformed-receipt",
  "tampered-digest",
  "inconsistent-receipt",
  "entrypoint-mismatch",
  "unbound-entrypoint",
  "verdict-not-equivalent",
  "stale-reference-digest",
  "stale-port-digest",
  "insufficient-ticks",
  "tolerance-weakened",
]);
export type TraceSeamRefusalReason = typeof TraceSeamRefusalReason.Type;

export const TraceSeamRefusal = S.Struct({
  seamId: WellFormedString,
  reason: TraceSeamRefusalReason,
  message: S.String,
});
export type TraceSeamRefusal = typeof TraceSeamRefusal.Type;

export const TraceSeamAuditReport = S.Struct({
  schemaVersion: S.Literal(TRACE_SEAMS_SCHEMA_VERSION),
  ok: S.Boolean,
  seamsChecked: Nat,
  passedSeams: S.Array(WellFormedString),
  refusals: S.Array(TraceSeamRefusal),
});
export type TraceSeamAuditReport = typeof TraceSeamAuditReport.Type;

const POS_INF_BITS = "7ff0000000000000";
const NEG_INF_BITS = "fff0000000000000";
const NAN_BITS = "7ff8000000000000";
const NEG_ZERO_BITS = "8000000000000000";

const floatTag = (n: number): string | undefined => {
  if (Number.isNaN(n)) return "NaN";
  if (!Number.isFinite(n)) return n > 0 ? "Infinity" : "-Infinity";
  return Object.is(n, -0) ? "-0" : undefined;
};

const isPlainRecord = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const sortedKeys = (o: Record<string, unknown>): ReadonlyArray<string> =>
  Arr.sort(Rec.keys(o), Order.String);

const jsonString = S.encodeSync(S.fromJsonString(S.String));

const encodeValue = (v: unknown): string => {
  if (v === undefined) return '{"$undefined":true}';
  if (v === null) return "null";
  if (typeof v === "boolean") return v ? "true" : "false";
  if (typeof v === "number") {
    const tag = floatTag(v);
    return tag === undefined ? String(v) : `{"$f64":"${tag}"}`;
  }
  if (typeof v === "string") return jsonString(v);
  if (typeof v === "bigint") return `{"$bigint":"${v.toString()}"}`;
  if (Arr.isArray(v))
    return `[${Arr.join(
      Arr.map(v, (x: unknown) => encodeValue(x)),
      ","
    )}]`;
  if (isPlainRecord(v)) {
    const parts = Arr.flatMap(sortedKeys(v), (k) => {
      const x = v[k];
      return x === undefined ? [] : [`${jsonString(k)}:${encodeValue(x)}`];
    });
    return `{${Arr.join(parts, ",")}}`;
  }
  return `{"$unsupported":${jsonString(typeof v)}}`;
};

export const encodeTraceJson = (value: unknown): string => encodeValue(value);

const HEX64 = /^[0-9a-f]{16}$/u;
const HEX32 = /^[0-9a-f]{8}$/u;
const DECIMAL = /^-?(?:0|[1-9]\d*)$/u;
const NAMED_BITS = {
  NaN: NAN_BITS,
  Infinity: POS_INF_BITS,
  "-Infinity": NEG_INF_BITS,
  "-0": NEG_ZERO_BITS,
} as const;

const bitsToFloat = (hex: string, wide: boolean): number => {
  const view = new DataView(new ArrayBuffer(8));
  if (wide) {
    view.setBigUint64(0, BigInt(`0x${hex}`));
    return view.getFloat64(0);
  }
  view.setUint32(0, Number.parseInt(hex, 16));
  return view.getFloat32(0);
};

const reviveTag = (o: Record<string, unknown>): Option.Option<unknown> => {
  const ks = Rec.keys(o);
  if (ks.length !== 1) return Option.none();
  const tag = ks[0] ?? "";
  const raw = o[tag];
  if (tag === "$undefined" && raw === true) return Option.some(undefined);
  if (typeof raw !== "string") return Option.none();
  if (tag === "$bigint" && DECIMAL.test(raw)) return Option.some(BigInt(raw));
  const named = Arr.findFirst(Rec.toEntries(NAMED_BITS), ([k]) => k === raw);
  if (tag === "$f64" && Option.isSome(named))
    return Option.some(bitsToFloat(named.value[1], true));
  if (tag === "$f64" && HEX64.test(raw))
    return Option.some(bitsToFloat(raw, true));
  if (tag === "$f32" && HEX32.test(raw))
    return Option.some(bitsToFloat(raw, false));
  return Option.none();
};

export const reviveTraceValue = (v: unknown): unknown => {
  if (Arr.isArray(v)) return Arr.map(v, (x: unknown) => reviveTraceValue(x));
  if (!isPlainRecord(v)) return v;
  const tagged = reviveTag(v);
  if (Option.isSome(tagged)) return tagged.value;
  return Rec.fromEntries(
    Arr.map(Rec.keys(v), (k) => [k, reviveTraceValue(v[k])] as const)
  );
};

const parseJson = S.decodeUnknownResult(S.fromJsonString(S.Unknown));

export const decodeTraceJson = (text: string): Result.Result<unknown, string> =>
  Result.mapBoth(parseJson(text), {
    onFailure: (e) => e.message,
    onSuccess: reviveTraceValue,
  });

export const computeTraceDiffReceiptDigest = (
  receipt: TraceDiffReceiptBody | TraceDiffReceipt
): Sha256Digest => {
  const { receiptDigest: _ignored, ...body } = {
    receiptDigest: undefined,
    ...receipt,
  };
  return sha256Digest(encodeTraceJson(["proofseam:trace-diff/1", body]));
};

export const sealTraceDiffReceipt = (
  body: TraceDiffReceiptBody
): TraceDiffReceipt => ({
  ...body,
  receiptDigest: computeTraceDiffReceiptDigest(body),
});

export const traceDiffReceiptProblems = (
  r: TraceDiffReceipt
): ReadonlyArray<string> => {
  const d = r.firstDivergence;
  const problems: Array<string> = [];
  if (r.verdict === "equivalent" && d !== null)
    problems.push("equivalent receipt carries a divergence");
  if (r.verdict === "equivalent" && r.ticksChecked < r.expectedMinTicks)
    problems.push("equivalent receipt checked fewer ticks than required");
  if (r.verdict === "diverged" && (d === null || d.phase === "length"))
    problems.push("diverged receipt lacks a content divergence");
  if (r.verdict === "incomplete" && d !== null && d.phase !== "length")
    problems.push("incomplete receipt carries a content divergence");
  if (
    r.verdict === "incomplete" &&
    d === null &&
    r.ticksChecked >= r.expectedMinTicks
  )
    problems.push("incomplete receipt met its tick floor");
  if (d === null && r.minimalPrefix.length > 0)
    problems.push("minimal prefix without a divergence");
  if (d !== null && r.minimalPrefix.length > d.minimalPrefixLength)
    problems.push("minimal prefix exceeds its declared length");
  return problems;
};

export const decodeTraceDiffReceipt = (input: unknown) =>
  S.decodeUnknownResult(TraceDiffReceipt)(input, {
    onExcessProperty: "error",
  });

export const decodeTraceSeamManifest = (input: unknown) =>
  S.decodeUnknownResult(TraceSeamManifest)(input, {
    onExcessProperty: "error",
  });
