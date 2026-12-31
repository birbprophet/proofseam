import * as fs from "node:fs";
import * as path from "node:path";

import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import { dual } from "effect/Function";
import * as Num from "effect/Number";
import * as O from "effect/Option";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as Res from "effect/Result";
import * as T from "effect/Schema";
import * as S from "effect/String";

import { bunParseJsonlExact } from "../bun-runtime.ts";
import {
  encodeTraceJson,
  parseStrictJson,
  reviveTraceJson,
  sealTraceDiffReceipt,
  Sha256Digest,
  sha256Digest,
  TRACE_DIFF_SCHEMA_VERSION,
  type TraceDiffReceipt,
  type TraceDiffReceiptBody,
  type TraceDiffVerdict,
  type TraceDivergence,
  type TraceDivergencePhase,
  type TraceFailingVector,
  type TraceFieldTolerance,
  type TracePrecision,
  TraceStep,
  type TraceTolerance,
  TRACE_VECTOR_SCHEMA_VERSION,
} from "../contract/index.ts";
import {
  buildDiagnosticEnvelope,
  MAX_AUDIT_TIMEOUT_MS,
  validateAuditTimeoutMs,
} from "./audit-diagnostics.ts";
import { runIsolatedControl } from "./audit-runner.ts";
import {
  errMsg,
  isRec,
  linkedComponent,
  OPEN_FLAGS,
  runProcAsync,
  sortedUnique,
  within,
} from "./proc.ts";
import { withControl } from "./trace-negative-control.ts";

export class TraceDiffError extends T.TaggedError<
  TraceDiffError,
  { readonly brand: unique symbol }
>()("TraceDiffError", {
  code: T.Literals(["parse", "command", "io", "usage"]),
  message: T.String,
}) {}

const err = (code: TraceDiffError["code"], message: string) =>
  TraceDiffError.make({ code, message });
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

const firstD = (r: unknown, p: unknown, at: string, tol: TraceTolerance) => {
  const s: Sink = { v: [], l: [] };
  walk(r, p, at, tol, s, false);
  return s.v[0];
};
const locState = (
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
};

const decStepRaw = T.decodeUnknownResult(TraceStep);
const decStep = (x: unknown) => decStepRaw(x, { onExcessProperty: "error" });
const capPush = <X>(xs: Array<X>, x: X, cap: number) => {
  xs.push(x);
  if (xs.length > cap) xs.shift();
};
const tickOf = (x: unknown, fb: number) =>
  isRec(x) &&
  typeof x["tick"] === "number" &&
  Number.isSafeInteger(x["tick"]) &&
  x["tick"] >= 0
    ? x["tick"]
    : fb;
const verdictOf = (
  d: TraceDivergence | null,
  n: number,
  min: number
): TraceDiffVerdict => {
  if (d) return d.phase === "length" ? "incomplete" : "diverged";
  return n < min ? "incomplete" : "equivalent";
};

const encodeRevisitState = (v: unknown): string => {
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

const makeLockstep = (o: TraceDiffOptions) => {
  const tol = o.tolerance ?? EXACT_TOLERANCE;
  const cap = Math.max(1, o.prefixCap ?? DEFAULT_TRACE_PREFIX_CAP);
  const limit = o.maxTicks ?? Number.MAX_SAFE_INTEGER;
  const covRes =
    o.coverage === undefined
      ? Res.succeed<TraceCoveragePolicy | undefined>(undefined)
      : decodeTraceCoveragePolicy(o.coverage);
  const invalidCoverage = Res.isFailure(covRes) ? covRes.failure : undefined;
  const requireRevisit =
    Res.isSuccess(covRes) && covRes.success?.requireStateRevisit === true;
  const rW: Array<TraceStep> = [];
  const pW: Array<TraceStep> = [];
  const seenStates = new Map<string, number>();
  const portSeenStates = new Map<string, number>();
  let revisitCount = 0;
  let portRevisitCount = 0;
  let firstRevisit: {
    readonly firstSeenTick: number;
    readonly revisitTick: number;
    readonly stateDigest: Sha256Digest;
  } | null = null;
  let [idx, prev] = [0, -1];
  let div: TraceDivergence | null = null;
  let loc: TraceStateLocalization | null = null;

  const fail = (
    tick: number,
    phase: TraceDivergencePhase,
    d: Pick<
      Diff,
      | "fieldPath"
      | "message"
      | "refValue"
      | "portValue"
      | "ulpDelta"
      | "absDelta"
    >,
    l: TraceStateLocalization | null = null
  ): false => {
    div = {
      tick,
      phase,
      fieldPath: d.fieldPath,
      ...(d.refValue === undefined ? {} : { refValue: d.refValue }),
      ...(d.portValue === undefined ? {} : { portValue: d.portValue }),
      ...(d.ulpDelta === undefined ? {} : { ulpDelta: d.ulpDelta }),
      ...(d.absDelta === undefined ? {} : { absDelta: d.absDelta }),
      minimalPrefixLength: idx + 1,
      message: d.message,
    };
    loc = l;
    return false;
  };

  const feed = (rO: O.Option<unknown>, pO: O.Option<unknown>): boolean => {
    if (div || idx >= limit || (O.isNone(rO) && O.isNone(pO))) return false;
    if (invalidCoverage !== undefined)
      return fail(0, "schema", {
        fieldPath: "$coverage",
        refValue: o.coverage,
        message: `invalid coverage policy: ${invalidCoverage}`,
      });
    if (O.isNone(rO) || O.isNone(pO)) {
      const rEnd = O.isNone(rO);
      const present = O.isSome(rO) ? rO.value : O.getOrUndefined(pO);
      if (O.isSome(rO)) {
        const d = decStep(rO.value);
        if (Res.isSuccess(d)) capPush(rW, d.success, cap);
      }
      return fail(tickOf(present, idx), "length", {
        fieldPath: "length",
        refValue: rEnd ? idx : idx + 1,
        portValue: rEnd ? idx + 1 : idx,
        message: `${rEnd ? "reference" : "port"} trace ended after ${String(idx)} steps while the other continued`,
      });
    }
    if (
      hasForbiddenTraceProtoKey(rO.value) ||
      hasForbiddenTraceProtoKey(pO.value)
    )
      return fail(tickOf(rO.value, idx), "schema", {
        fieldPath: "$step",
        message: `step ${String(idx)} contains a prototype-polluting key`,
      });
    const [rd, pd] = [decStep(rO.value), decStep(pO.value)];
    if (Res.isFailure(rd) || Res.isFailure(pd)) {
      const side = Res.isFailure(rd) ? "reference" : "port";
      let em = "";
      if (Res.isFailure(rd)) em = rd.failure.message;
      else if (Res.isFailure(pd)) em = pd.failure.message;
      return fail(tickOf(rO.value, idx), "schema", {
        fieldPath: "$step",
        refValue: rO.value,
        portValue: pO.value,
        message: `${side} step ${String(idx)} is not a TraceStep: ${em}`,
      });
    }
    const [r, p] = [rd.success, pd.success];
    capPush(rW, r, cap);
    capPush(pW, p, cap);
    if (r.tick !== p.tick)
      return fail(r.tick, "tick-order", {
        fieldPath: "tick",
        refValue: r.tick,
        portValue: p.tick,
        message: "reference and port ticks are not aligned",
      });
    if (r.tick <= prev)
      return fail(r.tick, "tick-order", {
        fieldPath: "tick",
        refValue: prev,
        portValue: r.tick,
        message: "ticks are not strictly increasing",
      });
    const act = firstD(r.actions, p.actions, "actions", tol);
    if (act) return fail(r.tick, "actions", act);
    const sl = locState(r, p, tol);
    if (sl && sl.fields[0]) return fail(r.tick, "state", sl.fields[0], sl);
    const evt = firstD(r.events, p.events, "events", tol);
    if (evt) return fail(r.tick, "events", evt);
    if (requireRevisit) {
      const stateKey = encodeRevisitState(r.state);
      const prevSeenTick = seenStates.get(stateKey);
      if (prevSeenTick !== undefined) {
        revisitCount += 1;
        firstRevisit ??= {
          firstSeenTick: prevSeenTick,
          revisitTick: r.tick,
          stateDigest: sha256Digest(stateKey),
        };
      } else {
        seenStates.set(stateKey, r.tick);
      }
      const portStateKey = encodeRevisitState(p.state);
      const prevPortSeenTick = portSeenStates.get(portStateKey);
      if (prevPortSeenTick !== undefined) {
        portRevisitCount += 1;
      } else {
        portSeenStates.set(portStateKey, p.tick);
      }
    }
    prev = r.tick;
    idx += 1;
    return idx < limit;
  };

  const finish = (): TraceDiffOutcome => {
    const min = Math.max(1, o.expectedMinTicks ?? 1);
    if (invalidCoverage !== undefined && div === null) {
      div = {
        tick: 0,
        phase: "schema",
        fieldPath: "$coverage",
        refValue: o.coverage,
        minimalPrefixLength: Math.max(1, idx),
        message: `invalid coverage policy: ${invalidCoverage}`,
      };
    }
    const bothRevisited = revisitCount > 0 && portRevisitCount > 0;
    let coverage: TraceCoverageEvidence | undefined;
    if (requireRevisit) {
      coverage = bothRevisited
        ? {
            requireStateRevisit: true,
            stateRevisited: true,
            uniqueStates: seenStates.size,
            revisitCount,
            ...(firstRevisit === null
              ? {}
              : {
                  firstSeenTick: firstRevisit.firstSeenTick,
                  firstRevisitTick: firstRevisit.revisitTick,
                  revisitedStateDigest: firstRevisit.stateDigest,
                }),
          }
        : {
            requireStateRevisit: true,
            stateRevisited: false,
            uniqueStates:
              revisitCount === 0 ? seenStates.size : portSeenStates.size,
            revisitCount: 0,
          };
    }
    if (requireRevisit && div === null && idx >= min && !bothRevisited) {
      const portOnlyMissing = revisitCount > 0 && portRevisitCount === 0;
      div = {
        tick: prev >= 0 ? prev : 0,
        phase: "state",
        fieldPath: "$coverage.requireStateRevisit",
        refValue: portOnlyMissing
          ? {
              requireStateRevisit: true,
              stateRevisited: true,
              uniqueStates: seenStates.size,
              revisitCount,
            }
          : { requireStateRevisit: true, stateRevisited: true },
        portValue: {
          requireStateRevisit: true,
          stateRevisited: false,
          uniqueStates: portOnlyMissing ? portSeenStates.size : seenStates.size,
          revisitCount: 0,
        },
        minimalPrefixLength: idx,
        message: portOnlyMissing
          ? "port trace never revisited an earlier canonical state"
          : "forward-only trace never revisited an earlier canonical state",
      };
    }
    const body: TraceDiffReceiptBody & {
      readonly coverage?: TraceCoverageEvidence;
    } = {
      schemaVersion: TRACE_DIFF_SCHEMA_VERSION,
      seamId: o.seamId,
      referenceEntrypoint: o.reference.entrypoint,
      referenceDigest: o.reference.digest,
      portEntrypoint: o.port.entrypoint,
      portDigest: o.port.digest,
      ...(o.seed === undefined ? {} : { seed: o.seed }),
      ticksChecked: idx,
      expectedMinTicks: min,
      tolerance: tol,
      verdict: verdictOf(div, idx, min),
      firstDivergence: div,
      minimalPrefix: div ? [...rW] : [],
      ...(coverage === undefined ? {} : { coverage }),
    };
    const receipt: TraceDiffReceiptWithCoverage = sealTraceDiffReceipt(body);
    const vector: LocalizedTraceFailingVector | null = div
      ? {
          schemaVersion: TRACE_VECTOR_SCHEMA_VERSION,
          seamId: o.seamId,
          receiptDigest: receipt.receiptDigest,
          tolerance: tol,
          divergence: div,
          referenceSteps: [...rW],
          portSteps: [...pW],
          ...(loc ? { stateLocalization: loc } : {}),
        }
      : null;
    return { receipt, vector };
  };
  return { feed, finish, limit };
};

const at = (xs: Steps, i: number) => (i < xs.length ? O.some(xs[i]) : O.none());
const diffImpl = (
  r: Steps,
  p: Steps,
  o: TraceDiffOptions
): TraceDiffOutcome => {
  const run = makeLockstep(o);
  for (let i = 0; run.feed(at(r, i), at(p, i)); i += 1);
  return withControl(run.finish(), o, r, diffImpl);
};

export const parseTraceJsonl = (
  text: string
): Res.Result<Steps, TraceDiffError> => {
  const ls = S.split(/\r?\n/u)(text);
  const body =
    ls.length > 0 && ls[ls.length - 1] === "" ? A.dropRight(ls, 1) : ls;
  const fast = bunParseJsonlExact({ text, expectedCount: body.length });
  const out: Array<unknown> = [];
  for (const [i, line] of body.entries()) {
    const no = String(i + 1);
    if (fast === undefined && S.trim(line) === "")
      return Res.fail(err("parse", `line ${no}: blank line in trace`));
    const stripped = S.replaceAll(/"(?:[^"\\]|\\.)*"/gu, '""')(line);
    const toks = A.map(
      A.fromIterable(
        S.matchAll(stripped, /-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?/gu)
      ),
      (m) => m[0]
    );
    const lossy = A.findFirst(
      toks,
      (t) => /^-?\d+$/u.test(t) && !Number.isSafeInteger(Number(t))
    );
    if (O.isSome(lossy))
      return Res.fail(
        err(
          "parse",
          `line ${no}: integer ${lossy.value} exceeds 2^53 and would lose precision; encode it as {"$bigint":"${lossy.value}"}`
        )
      );
    const strict = parseStrictJson(line);
    if (Res.isFailure(strict))
      return Res.fail(err("parse", `line ${no}: ${strict.failure.message}`));
    const revived = reviveTraceJson(strict.success);
    if (!isRec(revived))
      return Res.fail(
        err("parse", `line ${no}: expected one JSON object per line`)
      );
    out.push(revived);
  }
  return Res.succeed(out);
};

const iterOf = (s: TraceStepSource) =>
  Symbol.asyncIterator in s ? s[Symbol.asyncIterator]() : s[Symbol.iterator]();
const pull = (it: Iterator<unknown> | AsyncIterator<unknown>, side: string) =>
  E.tryPromise({
    try: async () => {
      const r = await it.next();
      return r.done === true ? O.none() : O.some<unknown>(r.value);
    },
    catch: (e) => err("command", `${side} stepper failed: ${errMsg(e)}`),
  });
const closeIt = (it: Iterator<unknown> | AsyncIterator<unknown>) =>
  E.tryPromise(async () => {
    await it.return?.();
  }).pipe(E.orElseSucceed(() => undefined));

export const bisectTrace = E.fn("Realize.bisectTrace")(function* (
  runRef: TraceStepSource,
  runPort: TraceStepSource,
  options: TraceDiffOptions
) {
  const run = makeLockstep(options);
  const [ri, pi] = [iterOf(runRef), iterOf(runPort)];
  let more = run.limit > 0;
  yield* E.whileLoop({
    while: () => more,
    body: () =>
      E.all([pull(ri, "reference"), pull(pi, "port")], { concurrency: 2 }),
    step: ([r, p]) => {
      more = run.feed(r, p);
    },
  }).pipe(E.ensuring(E.all([closeIt(ri), closeIt(pi)], { concurrency: 2 })));
  return run.finish();
});

export const splitCommand = (
  command: string
): Res.Result<ReadonlyArray<string>, TraceDiffError> => {
  const out: Array<string> = [];
  let [cur, started, q] = ["", false, null as "'" | '"' | null];
  const cs = A.fromIterable(command);
  for (let i = 0; i < cs.length; i += 1) {
    const c = cs[i] ?? "";
    if (q === "'") {
      if (c === "'") q = null;
      else cur += c;
    } else if (c === "\\" && i + 1 < cs.length) {
      cur += cs[(i += 1)] ?? "";
      started = true;
    } else if (q === '"') {
      if (c === '"') q = null;
      else cur += c;
    } else if (c === "'" || c === '"') {
      q = c;
      started = true;
    } else if (/\s/u.test(c)) {
      if (started) out.push(cur);
      cur = "";
      started = false;
    } else {
      cur += c;
      started = true;
    }
  }
  if (q)
    return Res.fail(err("usage", `Unterminated quote in command: ${command}`));
  if (started) out.push(cur);
  return out.length === 0
    ? Res.fail(err("usage", "Empty command"))
    : Res.succeed(out);
};

export const readEntrypoint = ({
  cwd,
  entry,
  open,
}: {
  readonly cwd: string;
  readonly entry: string;
  readonly open: (file: string, flags: number) => number;
}): O.Option<Sha256Digest> => {
  const root = path.resolve(cwd);
  const file = path.resolve(root, entry);
  if (!within(root, file) || file === root) return O.none();
  const result = Res.try(() => {
    const base = fs.realpathSync(root);
    const rel = path.relative(root, file);
    const parent = path.dirname(rel);
    const dir = path.join(base, parent);
    const searchOnly = process.platform === "linux" ? 0o10000000 : 0;
    const handle = fs.openSync(
      dir,
      searchOnly | OPEN_FLAGS | fs.constants.O_DIRECTORY
    );
    try {
      const anchor =
        process.platform === "linux" ? `/proc/self/fd/${String(handle)}` : dir;
      const linked = linkedComponent(base, parent) !== undefined;
      if (linked || fs.realpathSync.native(anchor) !== dir)
        return O.none<Sha256Digest>();
      const fd = open(path.join(anchor, path.basename(file)), OPEN_FLAGS);
      try {
        if (!fs.fstatSync(fd).isFile()) return O.none<Sha256Digest>();
        return O.some(sha256Digest(fs.readFileSync(fd)));
      } finally {
        fs.closeSync(fd);
      }
    } finally {
      fs.closeSync(handle);
    }
  });
  return Res.getOrElse(result, () => O.none());
};

const hashImpl = (cwd: string, entry: string) =>
  readEntrypoint({ cwd, entry, open: fs.openSync });

export const runTraceCommand = E.fn("Realize.runTraceCommand")(function* (
  o: TraceCommandRun
) {
  const argv = yield* E.fromResult(splitCommand(o.command));
  const entry: TraceEntrypoint =
    o.entry === undefined
      ? { entrypoint: o.command, digest: sha256Digest(encodeTraceJson(argv)) }
      : yield* O.match(hashImpl(o.cwd, o.entry), {
          onNone: () =>
            E.fail(
              err(
                "io",
                `Entrypoint must be a regular file inside the working directory without symbolic links: ${o.entry ?? ""}`
              )
            ),
          onSome: (digest) => E.succeed({ entrypoint: o.entry ?? "", digest }),
        });
  const env = {
    ...(o.seed === undefined ? {} : { PROOFSEAM_TRACE_SEED: String(o.seed) }),
    ...(o.maxTicks === undefined
      ? {}
      : { PROOFSEAM_TRACE_MAX_TICKS: String(o.maxTicks) }),
  };
  const loadAware =
    o.auditTimeoutMs !== undefined ||
    o.stallTimeoutMs !== undefined ||
    o.maxTimeoutMs !== undefined ||
    o.maxTimeoutRetries !== undefined;
  if (o.auditTimeoutMs !== undefined) {
    const valid = validateAuditTimeoutMs(o.auditTimeoutMs);
    if (Res.isFailure(valid)) return yield* err("usage", valid.failure);
  }
  const baseTimeout =
    o.auditTimeoutMs ?? o.timeoutMs ?? DEFAULT_TRACE_COMMAND_TIMEOUT_MS;
  const stallTimeoutMs = o.stallTimeoutMs ?? baseTimeout;
  const maxTimeoutMs =
    o.maxTimeoutMs ??
    (loadAware
      ? Num.clamp(stallTimeoutMs * 2, {
          minimum: baseTimeout,
          maximum: MAX_AUDIT_TIMEOUT_MS,
        })
      : baseTimeout);
  const maxTimeoutRetries: 0 | 1 = loadAware ? (o.maxTimeoutRetries ?? 1) : 0;
  const decodeChunks = (chunks: ReadonlyArray<Uint8Array>): string => {
    if (chunks.length === 0) return "";
    const dec = new TextDecoder();
    let text = "";
    for (const chunk of chunks) text += dec.decode(chunk, { stream: true });
    return text + dec.decode();
  };
  let attemptOutChunks: Array<Uint8Array> = [];
  let attemptErrChunks: Array<Uint8Array> = [];
  let capturedStdout = "";
  let capturedStderr = "";
  const receipt = yield* runIsolatedControl(
    {
      id: `${o.label}:trace-cmd`,
      run: (ctx) =>
        E.suspend(() => {
          attemptOutChunks = [];
          attemptErrChunks = [];
          capturedStdout = "";
          capturedStderr = "";
          return runProcAsync({
            cmd: argv[0] ?? "",
            args: A.drop(argv, 1),
            cwd: o.cwd,
            env,
            identity: "fresh",
            timeoutMs: maxTimeoutMs,
            onStdoutChunk: (chunk) => {
              attemptOutChunks.push(chunk.slice());
            },
            onStderrChunk: (chunk) => {
              attemptErrChunks.push(chunk.slice());
            },
            ...(loadAware
              ? {
                  stallTimeoutMs,
                  maxTimeoutMs,
                  onProgress: (bytes: number) => ctx.reportProgress({ bytes }),
                }
              : {}),
          }).pipe(
            E.map((res) => {
              capturedStdout = res.stdout;
              capturedStderr = res.stderr;
              return {
                status: res.code === 0 ? ("PASS" as const) : ("FAIL" as const),
                exitCode: res.code,
                stdout: res.stdout,
                stderr: res.stderr,
              };
            }),
            E.catch((e) => {
              const timedOut = e.timedOut === true;
              const partialOut =
                e.partialStdout !== undefined && e.partialStdout !== ""
                  ? e.partialStdout
                  : decodeChunks(attemptOutChunks);
              const partialErr =
                e.partialStderr !== undefined && e.partialStderr !== ""
                  ? e.partialStderr
                  : decodeChunks(attemptErrChunks);
              capturedStdout = partialOut;
              capturedStderr =
                partialErr !== "" ? `${e.message}\n${partialErr}` : e.message;
              return E.succeed({
                status: timedOut
                  ? ("TIMEOUT" as const)
                  : ("INFRA_ERROR" as const),
                exitCode: null,
                stdout: partialOut,
                stderr: capturedStderr,
                timedOut,
                timeoutKind:
                  e.timeoutKind ??
                  (timedOut ? ("stalled" as const) : ("none" as const)),
              });
            })
          );
        }),
    },
    {
      timeoutMs: baseTimeout,
      stallTimeoutMs,
      maxTimeoutMs,
      maxTimeoutRetries,
    }
  );
  if (receipt.status !== "PASS") {
    const partialOut =
      capturedStdout !== "" ? capturedStdout : decodeChunks(attemptOutChunks);
    const streamedErr = decodeChunks(attemptErrChunks);
    let errText = capturedStderr;
    if (errText === "") {
      if (streamedErr !== "" && receipt.errorTail !== "")
        errText = `${receipt.errorTail}\n${streamedErr}`;
      else errText = streamedErr !== "" ? streamedErr : receipt.errorTail;
    }
    const diag = buildDiagnosticEnvelope({
      stdout: partialOut,
      stderr: errText,
    });
    const summary =
      diag.failingTests.failedCount > 0
        ? ` [failing: ${String(diag.failingTests.failedCount)}]`
        : "";
    const detail = receipt.timedOut
      ? `timed out (${receipt.timeoutKind}) after ${String(receipt.attempts)} attempt(s): ${diag.diagnostic.text}`
      : `exited ${String(receipt.exitCode ?? 1)}${summary}: ${diag.diagnostic.text}`;
    return yield* err("command", `${o.label} command ${detail}`);
  }
  const steps = yield* E.fromResult(parseTraceJsonl(capturedStdout)).pipe(
    E.mapError((e) => err("parse", `${o.label} trace ${e.message}`))
  );
  return { entry, steps } satisfies TraceSideSteps;
});

export const runTraceDiffCommands = E.fn("Realize.runTraceDiffCommands")(
  function* (o: TraceCommandOptions) {
    const side = (s: TraceCommandSide, label: string) =>
      runTraceCommand({
        ...s,
        cwd: o.cwd,
        label,
        seed: o.seed,
        maxTicks: o.maxTicks,
        timeoutMs: o.timeoutMs,
        auditTimeoutMs: o.auditTimeoutMs,
        stallTimeoutMs: o.stallTimeoutMs,
        maxTimeoutMs: o.maxTimeoutMs,
        maxTimeoutRetries: o.maxTimeoutRetries,
      });
    const [refEx, portEx] = yield* E.all(
      [E.exit(side(o.reference, "reference")), E.exit(side(o.port, "port"))],
      { concurrency: 2 }
    );
    if (Exit.isFailure(refEx) || Exit.isFailure(portEx)) {
      const readFail = (
        ex: Exit.Exit<TraceSideSteps, TraceDiffError>
      ):
        | { readonly code: TraceDiffError["code"]; readonly message: string }
        | undefined => {
        if (Exit.isSuccess(ex)) return undefined;
        const sq = Cause.squash(ex.cause);
        if (T.is(TraceDiffError)(sq))
          return { code: sq.code, message: sq.message };
        return { code: "command", message: errMsg(sq) };
      };
      const rf = readFail(refEx);
      const pf = readFail(portEx);
      const msgs = A.filter(
        [rf?.message ?? "", pf?.message ?? ""],
        S.isNonEmpty
      );
      return yield* err(rf?.code ?? pf?.code ?? "command", A.join(msgs, "\n"));
    }
    const [ref, port] = [refEx.value, portEx.value];
    return diffImpl(ref.steps, port.steps, {
      ...o,
      reference: ref.entry,
      port: port.entry,
    });
  }
);

type Steps = ReadonlyArray<unknown>;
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
export const diffTraceDetailed: D3<
  Steps,
  Steps,
  TraceDiffOptions,
  TraceDiffOutcome
> = dual(3, diffImpl);
export const diffTrace: D3<
  Steps,
  Steps,
  TraceDiffOptions,
  TraceDiffReceiptWithCoverage
> = dual(
  3,
  (r: Steps, p: Steps, o: TraceDiffOptions) => diffImpl(r, p, o).receipt
);
export const diffTraceJsonl: D3<
  string,
  string,
  TraceDiffOptions,
  Res.Result<TraceDiffOutcome, TraceDiffError>
> = dual(3, (rj: string, pj: string, o: TraceDiffOptions) =>
  Res.flatMap(parseTraceJsonl(rj), (r) =>
    Res.map(parseTraceJsonl(pj), (p) => diffImpl(r, p, o))
  )
);
export const hashEntrypointFile: {
  (entry: string): (cwd: string) => O.Option<Sha256Digest>;
  (cwd: string, entry: string): O.Option<Sha256Digest>;
} = dual(2, hashImpl);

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
