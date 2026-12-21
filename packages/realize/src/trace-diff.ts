import * as fs from "node:fs";
import * as path from "node:path";

import {
  decodeTraceJson,
  encodeTraceJson,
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
} from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import { dual } from "effect/Function";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { runProcAsync } from "./proc.ts";

export class TraceDiffError extends Schema.TaggedError<
  TraceDiffError,
  { readonly brand: unique symbol }
>()("TraceDiffError", {
  code: Schema.Literals(["parse", "command", "io", "usage"]),
  message: Schema.String,
}) {}

const traceError = (code: TraceDiffError["code"], message: string) =>
  TraceDiffError.make({ code, message });

export const EXACT_TOLERANCE: TraceTolerance = { mode: "exact" };
export const DEFAULT_TRACE_PREFIX_CAP = 64;
const NO_TICK_LIMIT = Number.MAX_SAFE_INTEGER;

export interface NumericComparison {
  readonly equal: boolean;
  readonly ulpDelta?: number;
  readonly absDelta?: number;
}

const orderedBits = (x: number, precision: TracePrecision): bigint => {
  const view = new DataView(new ArrayBuffer(8));
  if (precision === "f32") {
    view.setFloat32(0, x);
    const i = view.getInt32(0);
    return BigInt(i < 0 ? -(i & 0x7f_ff_ff_ff) : i);
  }
  view.setFloat64(0, x);
  const i = view.getBigInt64(0);
  return i < 0n ? -(i & 0x7f_ff_ff_ff_ff_ff_ff_ffn) : i;
};

const ulpDistanceImpl = (
  a: number,
  b: number,
  precision: TracePrecision
): bigint => {
  const d = orderedBits(a, precision) - orderedBits(b, precision);
  return d < 0n ? -d : d;
};

const finiteDeltas = (a: number, b: number, precision: TracePrecision) =>
  Number.isFinite(a) && Number.isFinite(b)
    ? {
        ulpDelta: Number(ulpDistanceImpl(a, b, precision)),
        absDelta: Math.abs(a - b),
      }
    : {};

const compareTraceNumbersImpl = (
  a: number,
  b: number,
  tolerance: TraceFieldTolerance
): NumericComparison => {
  if (Object.is(a, b)) return { equal: true };
  const precision =
    tolerance.mode === "ulp" ? (tolerance.precision ?? "f64") : "f64";
  const deltas = finiteDeltas(a, b, precision);
  if (tolerance.mode === "exact" || !Number.isFinite(a) || !Number.isFinite(b))
    return { equal: false, ...deltas };
  if (tolerance.mode === "abs")
    return { equal: Math.abs(a - b) <= tolerance.epsilon, ...deltas };
  const [fa, fb] =
    precision === "f32" ? [Math.fround(a), Math.fround(b)] : [a, b];
  if (!Number.isFinite(fa) || !Number.isFinite(fb))
    return { equal: false, ...deltas };
  return {
    equal: ulpDistanceImpl(fa, fb, precision) <= BigInt(tolerance.maxUlps),
    ...deltas,
  };
};

interface Mismatch {
  readonly fieldPath: string;
  readonly refValue: Option.Option<unknown>;
  readonly portValue: Option.Option<unknown>;
  readonly ulpDelta?: number;
  readonly absDelta?: number;
  readonly message: string;
}

const IDENT = /^[A-Za-z_$][A-Za-z0-9_$]*$/u;
const childPath = (parent: string, key: string) => {
  if (IDENT.test(key)) return parent === "" ? key : `${parent}.${key}`;
  return `${parent}[${encodeTraceJson(key)}]`;
};

const isRecord = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const kindOf = (v: unknown): string => {
  if (v === null) return "null";
  if (Arr.isArray(v)) return "array";
  return typeof v;
};

const mismatch = (
  fieldPath: string,
  ref: Option.Option<unknown>,
  port: Option.Option<unknown>,
  message: string,
  extra: { readonly ulpDelta?: number; readonly absDelta?: number } = {}
): Option.Option<Mismatch> =>
  Option.some({
    fieldPath,
    refValue: ref,
    portValue: port,
    message,
    ...extra,
  });

const diffArrays = (
  ref: ReadonlyArray<unknown>,
  port: ReadonlyArray<unknown>,
  at: string,
  tol: TraceTolerance
): Option.Option<Mismatch> => {
  const n = Math.min(ref.length, port.length);
  for (let i = 0; i < n; i += 1) {
    const m = diffValues(ref[i], port[i], `${at}[${String(i)}]`, tol);
    if (Option.isSome(m)) return m;
  }
  if (ref.length === port.length) return Option.none();
  const p = `${at}[${String(n)}]`;
  return mismatch(
    p,
    n < ref.length ? Option.some(ref[n]) : Option.none(),
    n < port.length ? Option.some(port[n]) : Option.none(),
    `array length differs: reference ${String(ref.length)}, port ${String(port.length)}`
  );
};

const diffRecords = (
  ref: Record<string, unknown>,
  port: Record<string, unknown>,
  at: string,
  tol: TraceTolerance
): Option.Option<Mismatch> => {
  const keys = Arr.dedupe(
    Arr.sort([...Rec.keys(ref), ...Rec.keys(port)], Order.String)
  );
  for (const k of keys) {
    const p = childPath(at, k);
    const [inRef, inPort] = [Rec.has(ref, k), Rec.has(port, k)];
    if (!inRef || !inPort)
      return mismatch(
        p,
        inRef ? Option.some(ref[k]) : Option.none(),
        inPort ? Option.some(port[k]) : Option.none(),
        `field missing in ${inRef ? "port" : "reference"}`
      );
    const m = diffValues(ref[k], port[k], p, tol);
    if (Option.isSome(m)) return m;
  }
  return Option.none();
};

const diffValues = (
  ref: unknown,
  port: unknown,
  at: string,
  tol: TraceTolerance
): Option.Option<Mismatch> => {
  if (typeof ref === "number" && typeof port === "number") {
    const c = compareTraceNumbersImpl(
      ref,
      port,
      toleranceAt({ tolerance: tol, fieldPath: at })
    );
    if (c.equal) return Option.none();
    const { equal: _equal, ...deltas } = c;
    return mismatch(
      at,
      Option.some(ref),
      Option.some(port),
      "numeric value differs beyond tolerance",
      deltas
    );
  }
  const [rk, pk] = [kindOf(ref), kindOf(port)];
  if (rk !== pk)
    return mismatch(
      at,
      ref === undefined ? Option.none() : Option.some(ref),
      port === undefined ? Option.none() : Option.some(port),
      `kind differs: reference ${rk}, port ${pk}`
    );
  if (Arr.isArray(ref) && Arr.isArray(port))
    return diffArrays(ref, port, at, tol);
  if (isRecord(ref) && isRecord(port)) return diffRecords(ref, port, at, tol);
  return ref === port
    ? Option.none()
    : mismatch(at, Option.some(ref), Option.some(port), "value differs");
};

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
}

export interface TraceDiffOutcome {
  readonly receipt: TraceDiffReceipt;
  readonly vector: TraceFailingVector | null;
}

const decodeStepWith = Schema.decodeUnknownResult(TraceStep);
const decodeStep = (raw: unknown) =>
  decodeStepWith(raw, { onExcessProperty: "error" });

interface Lockstep {
  readonly feed: (
    ref: Option.Option<unknown>,
    port: Option.Option<unknown>
  ) => boolean;
  readonly finish: () => TraceDiffOutcome;
  readonly limit: number;
}

const pushCapped = <A>(xs: Array<A>, x: A, cap: number) => {
  xs.push(x);
  if (xs.length > cap) xs.shift();
};

const tickOf = (raw: unknown, fallback: number): number => {
  if (!isRecord(raw)) return fallback;
  const t = raw["tick"];
  return typeof t === "number" && Number.isSafeInteger(t) && t >= 0
    ? t
    : fallback;
};

const verdictFor = (
  d: TraceDivergence | null,
  ticks: number,
  minTicks: number
): TraceDiffVerdict => {
  if (d !== null) return d.phase === "length" ? "incomplete" : "diverged";
  return ticks < minTicks ? "incomplete" : "equivalent";
};

const makeLockstep = (options: TraceDiffOptions): Lockstep => {
  const tolerance = options.tolerance ?? EXACT_TOLERANCE;
  const cap = Math.max(1, options.prefixCap ?? DEFAULT_TRACE_PREFIX_CAP);
  const limit = options.maxTicks ?? NO_TICK_LIMIT;
  const refWindow: Array<TraceStep> = [];
  const portWindow: Array<TraceStep> = [];
  let index = 0;
  let previousTick = -1;
  let divergence: TraceDivergence | null = null;

  const diverge = (
    tick: number,
    phase: TraceDivergencePhase,
    m: Mismatch
  ): false => {
    divergence = {
      tick,
      phase,
      fieldPath: m.fieldPath,
      ...Option.match(m.refValue, {
        onNone: () => ({}),
        onSome: (v) => ({ refValue: v }),
      }),
      ...Option.match(m.portValue, {
        onNone: () => ({}),
        onSome: (v) => ({ portValue: v }),
      }),
      ...(m.ulpDelta === undefined ? {} : { ulpDelta: m.ulpDelta }),
      ...(m.absDelta === undefined ? {} : { absDelta: m.absDelta }),
      minimalPrefixLength: index + 1,
      message: m.message,
    };
    return false;
  };

  const feed = (
    refRaw: Option.Option<unknown>,
    portRaw: Option.Option<unknown>
  ): boolean => {
    if (divergence !== null || index >= limit) return false;
    if (Option.isNone(refRaw) && Option.isNone(portRaw)) return false;
    if (Option.isNone(refRaw) || Option.isNone(portRaw)) {
      const present = Option.isSome(refRaw)
        ? refRaw.value
        : Option.getOrUndefined(portRaw);
      const refEnded = Option.isNone(refRaw);
      if (Option.isSome(refRaw)) {
        const decoded = decodeStep(refRaw.value);
        if (Result.isSuccess(decoded))
          pushCapped(refWindow, decoded.success, cap);
      }
      const counts = [index, index + 1] as const;
      return diverge(tickOf(present, index), "length", {
        fieldPath: "length",
        refValue: Option.some(refEnded ? counts[0] : counts[1]),
        portValue: Option.some(refEnded ? counts[1] : counts[0]),
        message: `${refEnded ? "reference" : "port"} trace ended after ${String(index)} steps while the other continued`,
      });
    }
    const ref = decodeStep(refRaw.value);
    const port = decodeStep(portRaw.value);
    if (Result.isFailure(ref) || Result.isFailure(port)) {
      const side = Result.isFailure(ref) ? "reference" : "port";
      const failed = Result.isFailure(ref) ? ref : port;
      const err = Result.isFailure(failed) ? failed.failure.message : "";
      return diverge(tickOf(refRaw.value, index), "schema", {
        fieldPath: "$step",
        refValue: Option.some(refRaw.value),
        portValue: Option.some(portRaw.value),
        message: `${side} step ${String(index)} is not a TraceStep: ${err}`,
      });
    }
    const r = ref.success;
    const p = port.success;
    pushCapped(refWindow, r, cap);
    pushCapped(portWindow, p, cap);
    if (r.tick !== p.tick)
      return diverge(r.tick, "tick-order", {
        fieldPath: "tick",
        refValue: Option.some(r.tick),
        portValue: Option.some(p.tick),
        message: "reference and port ticks are not aligned",
      });
    if (r.tick <= previousTick)
      return diverge(r.tick, "tick-order", {
        fieldPath: "tick",
        refValue: Option.some(previousTick),
        portValue: Option.some(r.tick),
        message: "ticks are not strictly increasing",
      });
    const sections = [
      ["actions", r.actions, p.actions],
      ["state", r.state, p.state],
      ["events", r.events, p.events],
    ] as const;
    for (const [phase, a, b] of sections) {
      const m = diffValues(a, b, phase, tolerance);
      if (Option.isSome(m)) return diverge(r.tick, phase, m.value);
    }
    previousTick = r.tick;
    index += 1;
    return index < limit;
  };

  const finish = (): TraceDiffOutcome => {
    const minTicks = Math.max(1, options.expectedMinTicks ?? 1);
    const d: TraceDivergence | null = divergence;
    const verdict = verdictFor(d, index, minTicks);
    const receipt = sealTraceDiffReceipt({
      schemaVersion: TRACE_DIFF_SCHEMA_VERSION,
      seamId: options.seamId,
      referenceEntrypoint: options.reference.entrypoint,
      referenceDigest: options.reference.digest,
      portEntrypoint: options.port.entrypoint,
      portDigest: options.port.digest,
      ...(options.seed === undefined ? {} : { seed: options.seed }),
      ticksChecked: index,
      expectedMinTicks: minTicks,
      tolerance,
      verdict,
      firstDivergence: d,
      minimalPrefix: d === null ? [] : [...refWindow],
    });
    const vector: TraceFailingVector | null =
      d === null
        ? null
        : {
            schemaVersion: TRACE_VECTOR_SCHEMA_VERSION,
            seamId: options.seamId,
            receiptDigest: receipt.receiptDigest,
            tolerance,
            divergence: d,
            referenceSteps: [...refWindow],
            portSteps: [...portWindow],
          };
    return { receipt, vector };
  };

  return { feed, finish, limit };
};

const at = (xs: ReadonlyArray<unknown>, i: number): Option.Option<unknown> =>
  i < xs.length ? Option.some(xs[i]) : Option.none();

const diffTraceDetailedImpl = (
  refSteps: ReadonlyArray<unknown>,
  portSteps: ReadonlyArray<unknown>,
  options: TraceDiffOptions
): TraceDiffOutcome => {
  const run = makeLockstep(options);
  let i = 0;
  while (run.feed(at(refSteps, i), at(portSteps, i))) i += 1;
  return run.finish();
};

const JSON_STRING = /"(?:[^"\\]|\\.)*"/gu;
const NUMBER_TOKEN = /-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?/gu;
const INTEGER_TOKEN = /^-?\d+$/u;

const unsafeIntegerLiteral = (line: string): Option.Option<string> =>
  Arr.findFirst(
    Arr.map(
      Arr.fromIterable(
        Str.matchAll(Str.replaceAll(JSON_STRING, '""')(line), NUMBER_TOKEN)
      ),
      (m) => m[0]
    ),
    (tok) => INTEGER_TOKEN.test(tok) && !Number.isSafeInteger(Number(tok))
  );

export const parseTraceJsonl = (
  text: string
): Result.Result<ReadonlyArray<unknown>, TraceDiffError> => {
  const lines = Str.split(/\r?\n/u)(text);
  const body =
    lines.length > 0 && lines[lines.length - 1] === ""
      ? Arr.dropRight(lines, 1)
      : lines;
  const out: Array<unknown> = [];
  for (const [i, line] of body.entries()) {
    const no = String(i + 1);
    if (Str.trim(line) === "")
      return Result.fail(
        traceError("parse", `line ${no}: blank line in trace`)
      );
    const lossy = unsafeIntegerLiteral(line);
    if (Option.isSome(lossy))
      return Result.fail(
        traceError(
          "parse",
          `line ${no}: integer ${lossy.value} exceeds 2^53 and would lose precision; encode it as {"$bigint":"${lossy.value}"}`
        )
      );
    const parsed = decodeTraceJson(line);
    if (Result.isFailure(parsed))
      return Result.fail(traceError("parse", `line ${no}: ${parsed.failure}`));
    if (!isRecord(parsed.success))
      return Result.fail(
        traceError("parse", `line ${no}: expected one JSON object per line`)
      );
    out.push(parsed.success);
  }
  return Result.succeed(out);
};

const diffTraceJsonlImpl = (
  refJsonl: string,
  portJsonl: string,
  options: TraceDiffOptions
): Result.Result<TraceDiffOutcome, TraceDiffError> =>
  Result.flatMap(parseTraceJsonl(refJsonl), (ref) =>
    Result.map(parseTraceJsonl(portJsonl), (port) =>
      diffTraceDetailedImpl(ref, port, options)
    )
  );

export type TraceStepSource = Iterable<unknown> | AsyncIterable<unknown>;

const iteratorOf = (
  src: TraceStepSource
): Iterator<unknown> | AsyncIterator<unknown> =>
  Symbol.asyncIterator in src
    ? src[Symbol.asyncIterator]()
    : src[Symbol.iterator]();

const pull = (it: Iterator<unknown> | AsyncIterator<unknown>, side: string) =>
  Effect.tryPromise({
    try: async () => {
      const r = await it.next();
      return r.done === true ? Option.none() : Option.some<unknown>(r.value);
    },
    catch: (e) =>
      traceError(
        "command",
        `${side} stepper failed: ${e instanceof Error ? e.message : String(e)}`
      ),
  });

const close = (it: Iterator<unknown> | AsyncIterator<unknown>) =>
  Effect.tryPromise(async () => {
    await it.return?.();
  }).pipe(Effect.orElseSucceed(() => undefined));

export const bisectTrace = Effect.fn("Realize.bisectTrace")(function* (
  runRef: TraceStepSource,
  runPort: TraceStepSource,
  options: TraceDiffOptions
) {
  const run = makeLockstep(options);
  const ri = iteratorOf(runRef);
  const pi = iteratorOf(runPort);
  let more = run.limit > 0;
  yield* Effect.whileLoop({
    while: () => more,
    body: () =>
      Effect.all([pull(ri, "reference"), pull(pi, "port")], {
        concurrency: 2,
      }),
    step: ([r, p]) => {
      more = run.feed(r, p);
    },
  }).pipe(
    Effect.ensuring(Effect.all([close(ri), close(pi)], { concurrency: 2 }))
  );
  return run.finish();
});

export const splitCommand = (
  command: string
): Result.Result<ReadonlyArray<string>, TraceDiffError> => {
  const out: Array<string> = [];
  let cur = "";
  let started = false;
  let quote: "'" | '"' | null = null;
  const chars = Arr.fromIterable(command);
  for (let i = 0; i < chars.length; i += 1) {
    const c = chars[i] ?? "";
    if (quote === "'") {
      if (c === "'") quote = null;
      else cur += c;
      continue;
    }
    if (c === "\\" && i + 1 < chars.length) {
      i += 1;
      cur += chars[i] ?? "";
      started = true;
      continue;
    }
    if (quote === '"') {
      if (c === '"') quote = null;
      else cur += c;
      continue;
    }
    if (c === "'" || c === '"') {
      quote = c;
      started = true;
      continue;
    }
    if (/\s/u.test(c)) {
      if (started) out.push(cur);
      cur = "";
      started = false;
      continue;
    }
    cur += c;
    started = true;
  }
  if (quote !== null)
    return Result.fail(
      traceError("usage", `Unterminated quote in command: ${command}`)
    );
  if (started) out.push(cur);
  return out.length === 0
    ? Result.fail(traceError("usage", "Empty command"))
    : Result.succeed(out);
};

const hashEntrypointFileImpl = (
  cwd: string,
  entry: string
): Option.Option<Sha256Digest> => {
  const file = path.resolve(cwd, entry);
  const st = fs.lstatSync(file, { throwIfNoEntry: false });
  if (st?.isFile() !== true) return Option.none();
  return Option.some(sha256Digest(fs.readFileSync(file)));
};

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

export const DEFAULT_TRACE_COMMAND_TIMEOUT_MS = 120_000;

const traceEntrypoint = (
  cwd: string,
  side: TraceCommandSide,
  argv: ReadonlyArray<string>
): Result.Result<TraceEntrypoint, TraceDiffError> => {
  if (side.entry === undefined)
    return Result.succeed({
      entrypoint: side.command,
      digest: sha256Digest(encodeTraceJson(argv)),
    });
  const entry = side.entry;
  return Option.match(hashEntrypointFileImpl(cwd, entry), {
    onNone: () =>
      Result.fail(
        traceError("io", `Entrypoint is not a regular file: ${entry}`)
      ),
    onSome: (digest) => Result.succeed({ entrypoint: entry, digest }),
  });
};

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

export const runTraceCommand = Effect.fn("Realize.runTraceCommand")(function* (
  o: TraceCommandRun
) {
  const argv = yield* Effect.fromResult(splitCommand(o.command));
  const entry = yield* Effect.fromResult(traceEntrypoint(o.cwd, o, argv));
  const env = {
    ...(o.seed === undefined ? {} : { PROOFSEAM_TRACE_SEED: String(o.seed) }),
    ...(o.maxTicks === undefined
      ? {}
      : { PROOFSEAM_TRACE_MAX_TICKS: String(o.maxTicks) }),
  };
  const res = yield* runProcAsync({
    cmd: argv[0] ?? "",
    args: Arr.drop(argv, 1),
    cwd: o.cwd,
    env,
    timeoutMs: o.timeoutMs ?? DEFAULT_TRACE_COMMAND_TIMEOUT_MS,
  }).pipe(
    Effect.mapError((e) =>
      traceError("command", `${o.label} command: ${e.message}`)
    )
  );
  if (res.code !== 0)
    return yield* traceError(
      "command",
      `${o.label} command exited ${String(res.code)}: ${Str.slice(-400)(res.stderr)}`
    );
  const steps = yield* Effect.fromResult(parseTraceJsonl(res.stdout)).pipe(
    Effect.mapError((e) => traceError("parse", `${o.label} trace ${e.message}`))
  );
  const out: TraceSideSteps = { entry, steps };
  return out;
});

const runSide = (
  o: TraceCommandOptions,
  side: TraceCommandSide,
  label: string
) =>
  runTraceCommand({
    ...side,
    cwd: o.cwd,
    label,
    seed: o.seed,
    maxTicks: o.maxTicks,
    timeoutMs: o.timeoutMs,
  });

export const runTraceDiffCommands = Effect.fn("Realize.runTraceDiffCommands")(
  function* (options: TraceCommandOptions) {
    const [ref, port] = yield* Effect.all(
      [
        runSide(options, options.reference, "reference"),
        runSide(options, options.port, "port"),
      ],
      { concurrency: 2 }
    );
    return diffTraceDetailedImpl(ref.steps, port.steps, {
      ...options,
      reference: ref.entry,
      port: port.entry,
    });
  }
);

type Steps = ReadonlyArray<unknown>;

export const ulpDistance: {
  (b: number, precision: TracePrecision): (a: number) => bigint;
  (a: number, b: number, precision: TracePrecision): bigint;
} = dual(3, ulpDistanceImpl);

export const compareTraceNumbers: {
  (b: number, tolerance: TraceFieldTolerance): (a: number) => NumericComparison;
  (a: number, b: number, tolerance: TraceFieldTolerance): NumericComparison;
} = dual(3, compareTraceNumbersImpl);

export const diffTraceDetailed: {
  (
    portSteps: Steps,
    options: TraceDiffOptions
  ): (refSteps: Steps) => TraceDiffOutcome;
  (
    refSteps: Steps,
    portSteps: Steps,
    options: TraceDiffOptions
  ): TraceDiffOutcome;
} = dual(3, diffTraceDetailedImpl);

export const diffTrace: {
  (
    portSteps: Steps,
    options: TraceDiffOptions
  ): (refSteps: Steps) => TraceDiffReceipt;
  (
    refSteps: Steps,
    portSteps: Steps,
    options: TraceDiffOptions
  ): TraceDiffReceipt;
} = dual(
  3,
  (refSteps: Steps, portSteps: Steps, options: TraceDiffOptions) =>
    diffTraceDetailedImpl(refSteps, portSteps, options).receipt
);

export const diffTraceJsonl: {
  (
    portJsonl: string,
    options: TraceDiffOptions
  ): (refJsonl: string) => Result.Result<TraceDiffOutcome, TraceDiffError>;
  (
    refJsonl: string,
    portJsonl: string,
    options: TraceDiffOptions
  ): Result.Result<TraceDiffOutcome, TraceDiffError>;
} = dual(3, diffTraceJsonlImpl);

export const hashEntrypointFile: {
  (entry: string): (cwd: string) => Option.Option<Sha256Digest>;
  (cwd: string, entry: string): Option.Option<Sha256Digest>;
} = dual(2, hashEntrypointFileImpl);

export const baseOf = (t: TraceTolerance): TraceFieldTolerance => {
  if (t.mode === "exact") return { mode: "exact" };
  if (t.mode === "abs") return { mode: "abs", epsilon: t.epsilon };
  return t.precision === undefined
    ? { mode: "ulp", maxUlps: t.maxUlps }
    : { mode: "ulp", maxUlps: t.maxUlps, precision: t.precision };
};

const coversPath = (prefix: string, fieldPath: string): boolean =>
  fieldPath === prefix ||
  Str.startsWith(`${prefix}.`)(fieldPath) ||
  Str.startsWith(`${prefix}[`)(fieldPath);

export const toleranceAt = (i: {
  readonly tolerance: TraceTolerance;
  readonly fieldPath: string;
}): TraceFieldTolerance => {
  const { tolerance, fieldPath } = i;
  const overrides = tolerance.fieldTolerances ?? {};
  const best = Arr.reduce(
    Rec.keys(overrides),
    Option.none<string>(),
    (acc, k) =>
      coversPath(k, fieldPath) &&
      (Option.isNone(acc) || k.length > acc.value.length)
        ? Option.some(k)
        : acc
  );
  return Option.match(best, {
    onNone: () => baseOf(tolerance),
    onSome: (k) => overrides[k] ?? baseOf(tolerance),
  });
};
