import * as A from "effect/Array";
import { dual } from "effect/Function";
import * as O from "effect/Option";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as Res from "effect/Result";
import * as T from "effect/Schema";
import * as S from "effect/String";

import {
  encodeTraceJson,
  Sha256Digest,
  type TraceDiffReceipt,
  type TraceFailingVector,
  type TraceFieldTolerance,
  type TracePrecision,
  TraceStep,
  type TraceTolerance,
} from "../contract/index.ts";
import { isRec, sortedUnique } from "./proc.ts";

export class TraceDiffError extends T.TaggedError<
  TraceDiffError,
  { readonly brand: unique symbol }
>()("TraceDiffError", {
  code: T.Literals(["parse", "command", "io", "usage"]),
  message: T.String,
}) {}

export const EXACT_TOLERANCE: TraceTolerance = { mode: "exact" };
export const DEFAULT_TRACE_PREFIX_CAP = 64;
export const DEFAULT_TRACE_COMMAND_TIMEOUT_MS = 120_000;

const FORBIDDEN_PROTO_KEYS = new Set(["__proto__", "constructor", "prototype"]);
const MAX_TRACE_JSON_DEPTH = 64;

const checkProtoKey = (value: unknown, depth: number): boolean => {
  if (depth > MAX_TRACE_JSON_DEPTH) return true;
  if (A.isArray(value))
    return A.some(value, (item) => checkProtoKey(item, depth + 1));
  if (!isRec(value)) return false;
  for (const key of Object.getOwnPropertyNames(value)) {
    if (FORBIDDEN_PROTO_KEYS.has(key)) return true;
    if (checkProtoKey(value[key], depth + 1)) return true;
  }
  return false;
};

export const hasForbiddenTraceProtoKey = (value: unknown): boolean =>
  checkProtoKey(value, 0);

export const TraceCoveragePolicy = T.Struct({
  requireStateRevisit: T.optionalKey(T.Boolean),
});
export type TraceCoveragePolicy = typeof TraceCoveragePolicy.Type;

const TraceNat = T.Int.check(T.isGreaterThanOrEqualTo(0));
export const TraceCoverageEvidence = T.Struct({
  requireStateRevisit: T.Boolean,
  stateRevisited: T.Boolean,
  uniqueStates: TraceNat,
  revisitCount: TraceNat,
  firstSeenTick: T.optionalKey(TraceNat),
  firstRevisitTick: T.optionalKey(TraceNat),
  revisitedStateDigest: T.optionalKey(Sha256Digest),
});
export type TraceCoverageEvidence = typeof TraceCoverageEvidence.Type;

export interface TraceDiffReceiptWithCoverage extends TraceDiffReceipt {
  readonly coverage?: TraceCoverageEvidence;
}

const decCoveragePolicyRaw = T.decodeUnknownResult(TraceCoveragePolicy);
export const decodeTraceCoveragePolicy = (
  raw: unknown
): Res.Result<TraceCoveragePolicy, string> => {
  if (hasForbiddenTraceProtoKey(raw))
    return Res.fail("prototype-polluting key in coverage policy");
  return Res.mapError(
    decCoveragePolicyRaw(raw, { onExcessProperty: "error" }),
    (e) => e.message
  );
};

export interface NumericComparison {
  readonly equal: boolean;
  readonly ulpDelta?: number;
  readonly absDelta?: number;
}
export interface TracePrecedingAction {
  readonly tick: number;
  readonly index: number;
  readonly value: unknown;
}
export interface TraceStateFieldDiff {
  readonly path: string;
  readonly fieldPath: string;
  readonly kind: "value" | "length";
  readonly message: string;
  readonly refValue?: unknown;
  readonly portValue?: unknown;
  readonly ulpDelta?: number;
  readonly absDelta?: number;
}
export interface TraceStateLocalization {
  readonly tick: number;
  readonly paths: ReadonlyArray<string>;
  readonly fields: ReadonlyArray<TraceStateFieldDiff>;
  readonly precedingAction?: TracePrecedingAction;
}
export interface TraceEntrypoint {
  readonly entrypoint: string;
  readonly digest: Sha256Digest;
}
export interface TraceDiffOptions {
  readonly seamId: string;
  readonly reference: TraceEntrypoint;
  readonly port: TraceEntrypoint;
  readonly tolerance?: TraceTolerance;
  readonly expectedMinTicks?: number;
  readonly maxTicks?: number;
  readonly seed?: number | string;
  readonly prefixCap?: number;
  readonly negativeControl?: unknown;
  readonly coverage?: TraceCoveragePolicy;
}
export interface LocalizedTraceFailingVector extends TraceFailingVector {
  readonly stateLocalization?: TraceStateLocalization;
}
export interface TraceDiffOutcome {
  readonly receipt: TraceDiffReceiptWithCoverage;
  readonly vector: LocalizedTraceFailingVector | null;
}
export type TraceStepSource = Iterable<unknown> | AsyncIterable<unknown>;
export interface TraceCommandSide {
  readonly command: string;
  readonly entry?: string | undefined;
}
export interface TraceCommandOptions extends Omit<
  TraceDiffOptions,
  "reference" | "port"
> {
  readonly cwd: string;
  readonly reference: TraceCommandSide;
  readonly port: TraceCommandSide;
  readonly timeoutMs?: number;
  readonly auditTimeoutMs?: number | undefined;
  readonly stallTimeoutMs?: number | undefined;
  readonly maxTimeoutMs?: number | undefined;
  readonly maxTimeoutRetries?: 0 | 1 | undefined;
}
export interface TraceCommandRun extends TraceCommandSide {
  readonly cwd: string;
  readonly label: string;
  readonly seed?: number | string | undefined;
  readonly maxTicks?: number | undefined;
  readonly timeoutMs?: number | undefined;
  readonly auditTimeoutMs?: number | undefined;
  readonly stallTimeoutMs?: number | undefined;
  readonly maxTimeoutMs?: number | undefined;
  readonly maxTimeoutRetries?: 0 | 1 | undefined;
}
export interface TraceSideSteps {
  readonly entry: TraceEntrypoint;
  readonly steps: ReadonlyArray<unknown>;
}

export const baseOf = (t: TraceTolerance): TraceFieldTolerance => {
  if (t.mode === "exact") return { mode: "exact" };
  if (t.mode === "abs") return { mode: "abs", epsilon: t.epsilon };
  return t.precision === undefined
    ? { mode: "ulp", maxUlps: t.maxUlps }
    : { mode: "ulp", maxUlps: t.maxUlps, precision: t.precision };
};

export const toleranceAt = (i: {
  readonly tolerance: TraceTolerance;
  readonly fieldPath: string;
}): TraceFieldTolerance => {
  const { tolerance, fieldPath } = i;
  const ov = tolerance.fieldTolerances ?? {};
  const best = A.reduce(R.keys(ov), O.none<string>(), (acc, k) => {
    const hit =
      fieldPath === k ||
      S.startsWith(`${k}.`)(fieldPath) ||
      S.startsWith(`${k}[`)(fieldPath);
    return hit && (O.isNone(acc) || k.length > acc.value.length)
      ? O.some(k)
      : acc;
  });
  return O.match(best, {
    onNone: () => baseOf(tolerance),
    onSome: (k) => ov[k] ?? baseOf(tolerance),
  });
};

const bits = (x: number, p: TracePrecision): bigint => {
  const v = new DataView(new ArrayBuffer(8));
  if (p === "f32") {
    v.setFloat32(0, x);
    const i = v.getInt32(0);
    return BigInt(i < 0 ? -(i & 0x7f_ff_ff_ff) : i);
  }
  v.setFloat64(0, x);
  const i = v.getBigInt64(0);
  return i < 0n ? -(i & 0x7f_ff_ff_ff_ff_ff_ff_ffn) : i;
};

const ulpImpl = (a: number, b: number, p: TracePrecision): bigint => {
  const d = bits(a, p) - bits(b, p);
  return d < 0n ? -d : d;
};

const cmpImpl = (
  a: number,
  b: number,
  tol: TraceFieldTolerance
): NumericComparison => {
  if (Object.is(a, b)) return { equal: true };
  const p = tol.mode === "ulp" ? (tol.precision ?? "f64") : "f64";
  const fin = Number.isFinite(a) && Number.isFinite(b);
  const d = fin
    ? { ulpDelta: Number(ulpImpl(a, b, p)), absDelta: Math.abs(a - b) }
    : {};
  if (tol.mode === "exact" || !fin) return { equal: false, ...d };
  if (tol.mode === "abs")
    return { equal: Math.abs(a - b) <= tol.epsilon, ...d };
  const [fa, fb] = p === "f32" ? [Math.fround(a), Math.fround(b)] : [a, b];
  const eq =
    Number.isFinite(fa) &&
    Number.isFinite(fb) &&
    ulpImpl(fa, fb, p) <= BigInt(tol.maxUlps);
  return { equal: eq, ...d };
};

type D3<A1, A2, A3, R0> = {
  (b: A2, c: A3): (a: A1) => R0;
  (a: A1, b: A2, c: A3): R0;
};

export const ulpDistance: D3<number, number, TracePrecision, bigint> = dual(
  3,
  ulpImpl
);
export const compareTraceNumbers: D3<
  number,
  number,
  TraceFieldTolerance,
  NumericComparison
> = dual(3, cmpImpl);

const ID = /^[A-Za-z_$][A-Za-z0-9_$]*$/u;
const child = (p: string, k: string) => {
  if (!ID.test(k)) return `${p}[${encodeTraceJson(k)}]`;
  return p === "" ? k : `${p}.${k}`;
};
const kOf = (v: unknown) => {
  if (v === null) return "null";
  return A.isArray(v) ? "array" : typeof v;
};
type Diff = TraceStateFieldDiff;
type Sink = { readonly v: Array<Diff>; readonly l: Array<Diff> };
const push = (
  xs: Array<Diff>,
  fp: string,
  kind: Diff["kind"],
  message: string,
  rv?: unknown,
  pv?: unknown,
  ex?: { readonly ulpDelta?: number; readonly absDelta?: number }
) =>
  xs.push({
    path: S.replace(/^state\.?/u, "")(fp),
    fieldPath: fp,
    kind,
    message,
    ...(rv === undefined ? {} : { refValue: rv }),
    ...(pv === undefined ? {} : { portValue: pv }),
    ...ex,
  });

const walk = (
  ref: unknown,
  port: unknown,
  at: string,
  tol: TraceTolerance,
  sink: Sink,
  sm: boolean
): void => {
  const stop = () => !sm && (sink.v.length > 0 || sink.l.length > 0);
  if (stop()) return;
  if (typeof ref === "number" && typeof port === "number") {
    const c = cmpImpl(
      ref,
      port,
      toleranceAt({ tolerance: tol, fieldPath: at })
    );
    if (c.equal) return;
    const { equal: _e, ...ex } = c;
    return void push(
      sink.v,
      at,
      "value",
      "numeric value differs beyond tolerance",
      ref,
      port,
      ex
    );
  }
  const [rk, pk] = [kOf(ref), kOf(port)];
  if (rk !== pk)
    return void push(
      sink.v,
      at,
      "value",
      `kind differs: reference ${rk}, port ${pk}`,
      ref,
      port
    );
  if (A.isArray(ref) && A.isArray(port)) {
    const n = Math.min(ref.length, port.length);
    for (let i = 0; i < n && !stop(); i += 1)
      walk(ref[i], port[i], `${at}[${String(i)}]`, tol, sink, sm);
    if (ref.length !== port.length && !stop()) {
      const m = `array length differs: reference ${String(ref.length)}, port ${String(port.length)}`;
      if (sm)
        push(sink.l, child(at, "length"), "length", m, ref.length, port.length);
      else
        push(
          sink.v,
          `${at}[${String(n)}]`,
          "length",
          m,
          n < ref.length ? ref[n] : undefined,
          n < port.length ? port[n] : undefined
        );
    }
    return;
  }
  if (isRec(ref) && isRec(port)) {
    for (const k of sortedUnique([...R.keys(ref), ...R.keys(port)])) {
      const p = child(at, k);
      const [ir, ip] = [R.has(ref, k), R.has(port, k)];
      if (!ir || !ip)
        push(
          sink.v,
          p,
          "value",
          `field missing in ${ir ? "port" : "reference"}`,
          ir ? ref[k] : undefined,
          ip ? port[k] : undefined
        );
      else walk(ref[k], port[k], p, tol, sink, sm);
      if (stop()) return;
    }
    return;
  }
  if (ref !== port) push(sink.v, at, "value", "value differs", ref, port);
};

export const encodeRevisitState = (v: unknown): string => {
  if (v === undefined) return "U";
  if (v === null) return "N";
  if (typeof v === "boolean") return v ? "T" : "F";
  if (typeof v === "number") {
    if (Number.isNaN(v)) return "D:NaN";
    if (!Number.isFinite(v)) return v > 0 ? "D:Inf" : "D:-Inf";
    return Object.is(v, -0) ? "D:-0" : `D:${String(v)}`;
  }
  if (typeof v === "bigint") return `B:${v.toString()}`;
  if (typeof v === "string") return `S:${encodeTraceJson(v)}`;
  if (A.isArray(v)) {
    let out = "A:[";
    for (let i = 0; i < v.length; i += 1) {
      if (i > 0) out += ",";
      out += i in v ? encodeRevisitState(v[i]) : "H";
    }
    return `${out}]`;
  }
  if (isRec(v)) {
    const keys = A.sort(R.keys(v), Order.String);
    let out = "O:{";
    for (let i = 0; i < keys.length; i += 1) {
      if (i > 0) out += ",";
      const k = keys[i] ?? "";
      out += `${encodeTraceJson(k)}:${encodeRevisitState(v[k])}`;
    }
    return `${out}}`;
  }
  return `X:${encodeTraceJson(typeof v)}`;
};

const decStepRaw = T.decodeUnknownResult(TraceStep);

export const traceCompareOps = {
  err: (code: TraceDiffError["code"], message: string) =>
    TraceDiffError.make({ code, message }),
  decStep: (x: unknown) => decStepRaw(x, { onExcessProperty: "error" }),
  capPush: <X>(xs: Array<X>, x: X, cap: number) => {
    xs.push(x);
    if (xs.length > cap) xs.shift();
  },
  tickOf: (x: unknown, fb: number) =>
    isRec(x) &&
    typeof x["tick"] === "number" &&
    Number.isSafeInteger(x["tick"]) &&
    x["tick"] >= 0
      ? x["tick"]
      : fb,
  firstD: (r: unknown, p: unknown, at: string, tol: TraceTolerance) => {
    const s: Sink = { v: [], l: [] };
    walk(r, p, at, tol, s, false);
    return s.v[0];
  },
  locState: (
    r: TraceStep,
    p: TraceStep,
    tol: TraceTolerance
  ): TraceStateLocalization | null => {
    const s: Sink = { v: [], l: [] };
    walk(r.state, p.state, "state", tol, s, true);
    const fields = [...s.v, ...s.l];
    if (fields.length === 0) return null;
    const a = r.actions;
    let act: TracePrecedingAction | null = null;
    if (a !== undefined && !A.isArray(a))
      act = { tick: r.tick, index: -1, value: a };
    else if (A.isArray(a) && a.length > 0)
      act = { tick: r.tick, index: a.length - 1, value: a[a.length - 1] };
    return {
      tick: r.tick,
      paths: A.map(fields, (f) => f.path),
      fields,
      ...(act === null ? {} : { precedingAction: act }),
    };
  },
};
