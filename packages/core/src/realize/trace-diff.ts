import * as fs from "node:fs";
import * as path from "node:path";

import * as A from "effect/Array";
import * as E from "effect/Effect";
import { dual } from "effect/Function";
import * as O from "effect/Option";
import * as R from "effect/Record";
import * as Res from "effect/Result";
import * as T from "effect/Schema";
import * as S from "effect/String";

import { bunParseJsonlExact } from "../bun-runtime.ts";
import {
  decodeTraceJson,
  encodeTraceJson,
  reviveTraceJson,
  sealTraceDiffReceipt,
  type Sha256Digest,
  sha256Digest,
  TRACE_DIFF_SCHEMA_VERSION,
  type TraceDiffReceipt,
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
import { errMsg, isRec, lst, runProcAsync, sortedUnique } from "./proc.ts";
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
}
export interface LocalizedTraceFailingVector extends TraceFailingVector {
  readonly stateLocalization?: TraceStateLocalization;
}
export interface TraceDiffOutcome {
  readonly receipt: TraceDiffReceipt;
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
}
export interface TraceCommandRun extends TraceCommandSide {
  readonly cwd: string;
  readonly label: string;
  readonly seed?: number | string | undefined;
  readonly maxTicks?: number | undefined;
  readonly timeoutMs?: number | undefined;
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

const makeLockstep = (o: TraceDiffOptions) => {
  const tol = o.tolerance ?? EXACT_TOLERANCE;
  const cap = Math.max(1, o.prefixCap ?? DEFAULT_TRACE_PREFIX_CAP);
  const limit = o.maxTicks ?? Number.MAX_SAFE_INTEGER;
  const rW: Array<TraceStep> = [];
  const pW: Array<TraceStep> = [];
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
    prev = r.tick;
    idx += 1;
    return idx < limit;
  };

  const finish = (): TraceDiffOutcome => {
    const min = Math.max(1, o.expectedMinTicks ?? 1);
    const receipt = sealTraceDiffReceipt({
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
    });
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
    const p =
      fast !== undefined
        ? Res.succeed(reviveTraceJson(fast[i]))
        : decodeTraceJson(line);
    if (Res.isFailure(p))
      return Res.fail(err("parse", `line ${no}: ${p.failure}`));
    if (!isRec(p.success))
      return Res.fail(
        err("parse", `line ${no}: expected one JSON object per line`)
      );
    out.push(p.success);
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

const hashImpl = (cwd: string, entry: string): O.Option<Sha256Digest> => {
  const file = path.resolve(cwd, entry);
  return lst(file)?.isFile() === true
    ? O.some(sha256Digest(fs.readFileSync(file)))
    : O.none();
};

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
              err("io", `Entrypoint is not a regular file: ${o.entry ?? ""}`)
            ),
          onSome: (digest) => E.succeed({ entrypoint: o.entry ?? "", digest }),
        });
  const env = {
    ...(o.seed === undefined ? {} : { PROOFSEAM_TRACE_SEED: String(o.seed) }),
    ...(o.maxTicks === undefined
      ? {}
      : { PROOFSEAM_TRACE_MAX_TICKS: String(o.maxTicks) }),
  };
  const res = yield* runProcAsync({
    cmd: argv[0] ?? "",
    args: A.drop(argv, 1),
    cwd: o.cwd,
    env,
    identity: "fresh",
    timeoutMs: o.timeoutMs ?? DEFAULT_TRACE_COMMAND_TIMEOUT_MS,
  }).pipe(
    E.mapError((e) => err("command", `${o.label} command: ${e.message}`))
  );
  if (res.code !== 0)
    return yield* err(
      "command",
      `${o.label} command exited ${String(res.code)}: ${S.slice(-400)(res.stderr)}`
    );
  const steps = yield* E.fromResult(parseTraceJsonl(res.stdout)).pipe(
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
      });
    const [ref, port] = yield* E.all(
      [side(o.reference, "reference"), side(o.port, "port")],
      { concurrency: 2 }
    );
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
export const diffTrace: D3<Steps, Steps, TraceDiffOptions, TraceDiffReceipt> =
  dual(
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
