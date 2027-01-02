import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import {
  Nat,
  Pos,
  Sha256Digest as H,
  WellFormedString as NE,
  WellFormedText as Txt,
  decodeStrict,
  kit,
  parseJson,
  sha256Digest,
} from "./text.ts";

const {
  Struct: St,
  Array: A,
  makeFilter: F,
  Union: U,
  Literals: Lit,
  optionalKey: Opt,
  Literal: L,
  NullOr: Null,
} = S;
export const TranscriptEventSource = Lit([
  "untrusted-ai",
  "kernel-verified",
  "human-acknowledged",
]);
export type TranscriptEventSource = typeof TranscriptEventSource.Type;
export const TranscriptHumanVerdict = Lit(["intended", "regression"]);
export type TranscriptHumanVerdict = typeof TranscriptHumanVerdict.Type;
export const TranscriptClaimStatus = Lit([
  "unverified",
  "inconclusive",
  "proven",
  "refuted",
]);
export type TranscriptClaimStatus = typeof TranscriptClaimStatus.Type;
const wf = {
  claimHash: NE,
  input: Txt,
  beforeOutcome: Txt,
  afterOutcome: Txt,
  verdict: TranscriptHumanVerdict,
};
export const TranscriptEvent = St({
  ...wf,
  source: TranscriptEventSource,
  status: TranscriptClaimStatus,
});
export type TranscriptEvent = typeof TranscriptEvent.Type;
export const stripUntrusted = (es: ReadonlyArray<TranscriptEvent>) =>
  Arr.filter(es, (e) => e.source !== "untrusted-ai");
export const projectStatus: {
  (
    claimHash: string
  ): (events: ReadonlyArray<TranscriptEvent>) => TranscriptClaimStatus;
  (
    events: ReadonlyArray<TranscriptEvent>,
    claimHash: string
  ): TranscriptClaimStatus;
} = dual(
  2,
  (
    es: ReadonlyArray<TranscriptEvent>,
    claimHash: string
  ): TranscriptClaimStatus =>
    Arr.reduce<TranscriptEvent, TranscriptClaimStatus>(
      stripUntrusted(es),
      "unverified",
      (s, e) =>
        e.source === "kernel-verified" && e.claimHash === claimHash
          ? e.status
          : s
    )
);
export const acknowledgedWitnesses = (es: ReadonlyArray<TranscriptEvent>) =>
  Arr.map(
    Arr.filter(stripUntrusted(es), (e) => e.source === "human-acknowledged"),
    ({ claimHash, input, beforeOutcome, afterOutcome, verdict }) => ({
      claimHash,
      input,
      beforeOutcome,
      afterOutcome,
      verdict,
    })
  );
export const lengthFrame: {
  (rest: string): (s: string) => string;
  (s: string, rest: string): string;
} = dual(
  2,
  (s: string, rest: string) => `${String(Array.from(s).length)}_${s}${rest}`
);
export const encodeTranscriptEvent = (e: TranscriptEvent) =>
  Arr.reduceRight(
    [
      e.source,
      e.claimHash,
      e.status,
      e.input,
      e.beforeOutcome,
      e.afterOutcome,
      e.verdict,
    ],
    "",
    (rest, p) => lengthFrame(p, rest)
  );
const GENESIS = sha256Digest("proofseam:witness-transcript/1");
const entryDigest = (prev: string, payload: string) =>
  sha256Digest(lengthFrame(prev, payload));
export const TranscriptChainEntry = St({
  event: TranscriptEvent,
  prevHash: H,
  payloadHash: H,
  entryHash: H,
});
export type TranscriptChainEntry = typeof TranscriptChainEntry.Type;
export const WitnessTranscript = St({
  claimHash: NE,
  entries: A(TranscriptChainEntry),
  headHash: H,
});
export type WitnessTranscript = typeof WitnessTranscript.Type;
export const decodeWitnessTranscript = decodeStrict(WitnessTranscript);
export const sealWitnessTranscript = (seal: {
  readonly claimHash: string;
  readonly events: ReadonlyArray<TranscriptEvent>;
  readonly genesis?: H;
}): WitnessTranscript => {
  const entries: Array<TranscriptChainEntry> = [];
  let prevHash = seal.genesis ?? GENESIS;
  for (const event of seal.events) {
    const payloadHash = sha256Digest(encodeTranscriptEvent(event));
    const entryHash = entryDigest(prevHash, payloadHash);
    entries.push({ event, prevHash, payloadHash, entryHash });
    prevHash = entryHash;
  }
  return { claimHash: seal.claimHash, entries, headHash: prevHash };
};
const CHECKS = [
  "non-empty",
  "genesis-link",
  "payload-integrity",
  "entry-integrity",
  "chain-continuity",
  "head-anchor",
  "kernel-proven",
] as const;
type CheckId = (typeof CHECKS)[number];
export const TranscriptVerdict = St({
  accepted: S.Boolean,
  status: TranscriptClaimStatus,
  validPrefix: Nat,
  refusals: A(St({ check: Lit(CHECKS), reason: S.String })),
}).check(
  F((v) =>
    v.accepted === (v.refusals.length === 0) &&
    (!v.accepted || v.status === "proven")
      ? undefined
      : "accepted iff no refusals and accepted implies proven"
  )
);
export type TranscriptVerdict = typeof TranscriptVerdict.Type;
const idxFail = (
  label: string,
  es: ReadonlyArray<TranscriptChainEntry>,
  ok: (e: TranscriptChainEntry, i: number) => boolean
) => {
  const bad = Arr.flatMap(es, (e, i) => (ok(e, i) ? [] : [`${i}`]));
  return bad.length === 0 ? undefined : `${label} at ${Arr.join(bad, ",")}`;
};
const payloadOk = (e: TranscriptChainEntry) =>
  e.payloadHash === sha256Digest(encodeTranscriptEvent(e.event));
const entryOk = (e: TranscriptChainEntry) =>
  e.entryHash === entryDigest(e.prevHash, e.payloadHash);
const linkOk =
  (entries: ReadonlyArray<TranscriptChainEntry>) =>
  (e: TranscriptChainEntry, i: number) =>
    i === 0 ? true : e.prevHash === entries[i - 1]?.entryHash;
const failures: Record<
  CheckId,
  (t: WitnessTranscript, genesis: H) => string | undefined
> = {
  "non-empty": (t) =>
    t.entries.length > 0 ? undefined : "empty transcript chain",
  "genesis-link": (t, genesis) => {
    const first = t.entries[0];
    return first === undefined || first.prevHash === genesis
      ? undefined
      : "first entry does not link to genesis";
  },
  "payload-integrity": (t) =>
    idxFail("payload hash mismatch", t.entries, payloadOk),
  "entry-integrity": (t) => idxFail("entry hash mismatch", t.entries, entryOk),
  "chain-continuity": (t) =>
    idxFail("broken link", t.entries, linkOk(t.entries)),
  "head-anchor": (t, genesis) =>
    t.headHash === (t.entries.at(-1)?.entryHash ?? genesis)
      ? undefined
      : "head hash does not anchor last entry",
  "kernel-proven": (t) => {
    if (t.entries.length === 0) return undefined;
    const status = projectStatus(
      Arr.map(t.entries, (e) => e.event),
      t.claimHash
    );
    return status === "proven" ? undefined : `trusted status ${status}`;
  },
};
const validPrefix = (es: ReadonlyArray<TranscriptChainEntry>, g: H) => {
  const link = linkOk(es);
  let n = 0;
  for (const e of es) {
    if (!(
      (n === 0 ? e.prevHash === g : link(e, n)) &&
      payloadOk(e) &&
      entryOk(e)
    ))
      break;
    n += 1;
  }
  return n;
};
export const verifyWitnessTranscript: {
  (genesis?: H): (transcript: WitnessTranscript) => TranscriptVerdict;
  (transcript: WitnessTranscript, genesis?: H): TranscriptVerdict;
} = dual(
  (args) =>
    args.length >= 1 && typeof args[0] !== "string" && args[0] !== undefined,
  (t: WitnessTranscript, g: H = GENESIS): TranscriptVerdict => {
    const refusals = kit.refusals(CHECKS, (c) => failures[c](t, g));
    const intact = !Arr.some(
      refusals,
      (r) => r.check !== "kernel-proven" && r.check !== "non-empty"
    );
    return {
      accepted: refusals.length === 0,
      status: intact
        ? projectStatus(
            Arr.map(t.entries, (e) => e.event),
            t.claimHash
          )
        : "unverified",
      validPrefix: validPrefix(t.entries, g),
      refusals,
    };
  }
);
export const TRACE_DIFF_SCHEMA_VERSION = "proofseam.trace-diff.v1";
export const TRACE_SEAMS_SCHEMA_VERSION = "proofseam.trace-seams.v1";
export const TRACE_VECTOR_SCHEMA_VERSION = "proofseam.trace-diff-vector.v1";
export type TraceVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | ReadonlyArray<TraceVal>
  | { readonly [key: string]: TraceVal };
type TraceRec = Record<string, TraceVal>;
const isRec = (v: unknown): v is TraceRec => {
  if (typeof v !== "object" || v === null || Arr.isArray(v)) return false;
  const proto: unknown = Object.getPrototypeOf(v);
  return proto === Object.prototype || proto === null;
};
const isTraceVal = (v: unknown, seen = new Set<object>()): v is TraceVal => {
  if (
    v === undefined ||
    v === null ||
    typeof v === "boolean" ||
    typeof v === "number" ||
    typeof v === "string" ||
    typeof v === "bigint"
  )
    return true;
  if (typeof v !== "object" || seen.has(v)) return false;
  seen.add(v);
  const ok = Arr.isArray(v)
    ? Arr.every(v, (item: unknown) => isTraceVal(item, seen))
    : isRec(v) &&
      Arr.every(Rec.values(v), (val: unknown) => isTraceVal(val, seen));
  seen.delete(v);
  return ok;
};
const TraceValue = S.declare((v: unknown): v is TraceVal => isTraceVal(v));
export const TraceStep = St({
  tick: Nat,
  state: S.Record(S.String, TraceValue),
  actions: Opt(S.Unknown),
  events: Opt(A(S.Unknown)),
});
export type TraceStep = typeof TraceStep.Type;
export const TracePrecision = Lit(["f64", "f32"]);
export type TracePrecision = typeof TracePrecision.Type;
const exactF = { mode: L("exact") };
const ulpF = { mode: L("ulp"), maxUlps: Nat, precision: Opt(TracePrecision) };
const absF = {
  mode: L("abs"),
  epsilon: S.Finite.check(S.isGreaterThanOrEqualTo(0)),
};
export const TraceFieldTolerance = U([St(exactF), St(ulpF), St(absF)]);
export type TraceFieldTolerance = typeof TraceFieldTolerance.Type;
const ov = { fieldTolerances: Opt(S.Record(S.String, TraceFieldTolerance)) };
export const TraceTolerance = U([
  St({ ...exactF, ...ov }),
  St({ ...ulpF, ...ov }),
  St({ ...absF, ...ov }),
]);
export type TraceTolerance = typeof TraceTolerance.Type;
export const TraceDivergencePhase = Lit([
  "actions",
  "state",
  "events",
  "length",
  "tick-order",
  "schema",
]);
export type TraceDivergencePhase = typeof TraceDivergencePhase.Type;
export const TraceDivergence = St({
  tick: Nat,
  phase: TraceDivergencePhase,
  fieldPath: S.String,
  refValue: Opt(S.Unknown),
  portValue: Opt(S.Unknown),
  ulpDelta: Opt(S.Number),
  absDelta: Opt(S.Number),
  minimalPrefixLength: Pos,
  message: S.String,
});
export type TraceDivergence = typeof TraceDivergence.Type;
export const TraceDiffVerdict = Lit([
  "equivalent",
  "diverged",
  "incomplete",
  "VACUOUS_CHECK",
]);
export type TraceDiffVerdict = typeof TraceDiffVerdict.Type;
export const TraceDiffReceipt = St({
  schemaVersion: L(TRACE_DIFF_SCHEMA_VERSION),
  seamId: NE,
  referenceEntrypoint: NE,
  referenceDigest: H,
  portEntrypoint: NE,
  portDigest: H,
  seed: Opt(U([S.Finite, S.String])),
  ticksChecked: Nat,
  expectedMinTicks: Pos,
  tolerance: TraceTolerance,
  verdict: TraceDiffVerdict,
  firstDivergence: Null(TraceDivergence),
  minimalPrefix: A(TraceStep),
  receiptDigest: H,
});
export type TraceDiffReceipt = typeof TraceDiffReceipt.Type;
export type TraceDiffReceiptBody = Omit<TraceDiffReceipt, "receiptDigest">;
export const TraceFailingVector = St({
  schemaVersion: L(TRACE_VECTOR_SCHEMA_VERSION),
  seamId: NE,
  receiptDigest: H,
  tolerance: TraceTolerance,
  divergence: TraceDivergence,
  referenceSteps: A(TraceStep),
  portSteps: A(TraceStep),
});
export type TraceFailingVector = typeof TraceFailingVector.Type;
export const TraceSeamRequirement = St({
  seamId: NE,
  referenceEntrypoint: NE,
  portEntrypoint: NE,
  minTicks: Pos,
  tolerance: TraceTolerance,
});
export type TraceSeamRequirement = typeof TraceSeamRequirement.Type;
const TraceSeamManifest = St({
  schemaVersion: L(TRACE_SEAMS_SCHEMA_VERSION),
  seams: A(TraceSeamRequirement),
});
export const TraceSeamRefusalReason = Lit([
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
export const TraceSeamRefusal = St({
  seamId: NE,
  reason: TraceSeamRefusalReason,
  message: S.String,
});
export type TraceSeamRefusal = typeof TraceSeamRefusal.Type;
export const TraceSeamAuditReport = St({
  schemaVersion: L(TRACE_SEAMS_SCHEMA_VERSION),
  ok: S.Boolean,
  seamsChecked: Nat,
  passedSeams: A(NE),
  refusals: A(TraceSeamRefusal),
});
export type TraceSeamAuditReport = typeof TraceSeamAuditReport.Type;
const floatTag = (n: number) => {
  if (Number.isNaN(n)) return "NaN";
  if (!Number.isFinite(n)) return n > 0 ? "Infinity" : "-Infinity";
  return Object.is(n, -0) ? "-0" : undefined;
};
const js = S.encodeSync(S.fromJsonString(S.String));
export const encodeTraceJson = (v: unknown): string => {
  if (v === undefined) return '{"$undefined":true}';
  if (v === null) return "null";
  if (typeof v === "boolean") return String(v);
  if (typeof v === "number") {
    const tag = floatTag(v);
    return tag === undefined ? String(v) : `{"$f64":"${tag}"}`;
  }
  if (typeof v === "string") return js(v);
  if (typeof v === "bigint") return `{"$bigint":"${v.toString()}"}`;
  if (Arr.isArray(v))
    return `[${Arr.join(
      Arr.map(v, (x: unknown) => encodeTraceJson(x)),
      ","
    )}]`;
  if (isRec(v)) {
    const keys: ReadonlyArray<string> = Arr.sort(Rec.keys(v), Order.String);
    return `{${Arr.join(
      Arr.flatMap(keys, (k) =>
        v[k] === undefined ? [] : [`${js(k)}:${encodeTraceJson(v[k])}`]
      ),
      ","
    )}}`;
  }
  return `{"$unsupported":${js(typeof v)}}`;
};
const namedBit = (raw: string): string | undefined => {
  switch (raw) {
    case "NaN":
      return "7ff8000000000000";
    case "Infinity":
      return "7ff0000000000000";
    case "-Infinity":
      return "fff0000000000000";
    case "-0":
      return "8000000000000000";
    default:
      return undefined;
  }
};
const bitsToFloat = (hex: string, wide: boolean): number => {
  const view = new DataView(new ArrayBuffer(8));
  if (wide) {
    view.setBigUint64(0, BigInt(`0x${hex}`));
    return view.getFloat64(0);
  }
  view.setUint32(0, Number.parseInt(hex, 16));
  return view.getFloat32(0);
};
const reviveTag = (o: TraceRec): Option.Option<unknown> => {
  const ks = Rec.keys(o);
  if (ks.length !== 1) return Option.none();
  const tag = ks[0] ?? "";
  const raw = o[tag];
  if (tag === "$undefined" && raw === true) return Option.some(undefined);
  if (typeof raw !== "string") return Option.none();
  if (tag === "$bigint" && /^-?(?:0|[1-9]\d*)$/u.test(raw))
    return Option.some(BigInt(raw));
  const named = tag === "$f64" ? namedBit(raw) : undefined;
  if (named !== undefined) return Option.some(bitsToFloat(named, true));
  if (tag === "$f64" && /^[0-9a-f]{16}$/u.test(raw))
    return Option.some(bitsToFloat(raw, true));
  if (tag === "$f32" && /^[0-9a-f]{8}$/u.test(raw))
    return Option.some(bitsToFloat(raw, false));
  return Option.none();
};
export const reviveTraceJson = (v: unknown): unknown => {
  if (Arr.isArray(v)) return Arr.map(v, (x: unknown) => reviveTraceJson(x));
  if (!isRec(v)) return v;
  const tagged = reviveTag(v);
  return Option.isSome(tagged)
    ? tagged.value
    : Rec.fromEntries(
        Arr.map(Rec.keys(v), (k) => [k, reviveTraceJson(v[k])] as const)
      );
};
export const decodeTraceJson = (text: string): Result.Result<unknown, string> =>
  Result.mapBoth(parseJson(text), {
    onFailure: (e) => e.message,
    onSuccess: reviveTraceJson,
  });
export const computeTraceDiffReceiptDigest = (
  r: TraceDiffReceiptBody | TraceDiffReceipt
): H => {
  const { receiptDigest: _ignored, ...body } = {
    receiptDigest: undefined,
    ...r,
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
  const out: Array<string> = [];
  const add = (bad: boolean, msg: string) => {
    if (bad) out.push(msg);
  };
  add(
    r.verdict === "equivalent" && d !== null,
    "equivalent receipt carries a divergence"
  );
  add(
    r.verdict === "VACUOUS_CHECK" && d !== null,
    "VACUOUS_CHECK receipt carries a divergence"
  );
  add(
    r.verdict === "equivalent" && r.ticksChecked < r.expectedMinTicks,
    "equivalent receipt checked fewer ticks than required"
  );
  add(
    r.verdict === "diverged" && (d === null || d.phase === "length"),
    "diverged receipt lacks a content divergence"
  );
  add(
    r.verdict === "incomplete" && d !== null && d.phase !== "length",
    "incomplete receipt carries a content divergence"
  );
  add(
    r.verdict === "incomplete" &&
      d === null &&
      r.ticksChecked >= r.expectedMinTicks,
    "incomplete receipt met its tick floor"
  );
  add(
    d === null && r.minimalPrefix.length > 0,
    "minimal prefix without a divergence"
  );
  add(
    d !== null && r.minimalPrefix.length > d.minimalPrefixLength,
    "minimal prefix exceeds its declared length"
  );
  return out;
};
export const decodeTraceDiffReceipt = decodeStrict(TraceDiffReceipt);
export const decodeTraceSeamManifest = decodeStrict(TraceSeamManifest);
