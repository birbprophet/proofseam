import * as fs from "node:fs";
import * as path from "node:path";

import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import { dual } from "effect/Function";
import * as O from "effect/Option";
import * as Res from "effect/Result";
import * as T from "effect/Schema";
import * as S from "effect/String";

import {
  type Sha256Digest,
  sha256Digest,
  type TraceDiffVerdict,
  type TraceDivergence,
  type TraceDivergencePhase,
  type TraceStep,
} from "../contract/index.ts";
import { buildDiagnosticEnvelope } from "./audit-diagnostics.ts";
import { runIsolatedControl } from "./audit-runner.ts";
import {
  errMsg,
  linkedComponent,
  OPEN_FLAGS,
  runProcAsync,
  within,
} from "./proc.ts";
import {
  decodeTraceCoveragePolicy,
  DEFAULT_TRACE_PREFIX_CAP,
  encodeRevisitState,
  EXACT_TOLERANCE,
  hasForbiddenTraceProtoKey,
  type TraceCommandOptions,
  type TraceCommandRun,
  type TraceCommandSide,
  traceCompareOps,
  type TraceCoveragePolicy,
  TraceDiffError,
  type TraceDiffOptions,
  type TraceDiffOutcome,
  type TraceDiffReceiptWithCoverage,
  type TraceSideSteps,
  type TraceStateFieldDiff,
  type TraceStateLocalization,
  type TraceStepSource,
} from "./trace-diff-compare.ts";
import {
  closeIt,
  decodeChunks,
  iterOf,
  parseTraceJsonl,
  traceParseOps,
} from "./trace-diff-parse.ts";
import { withControl } from "./trace-negative-control.ts";

export {
  baseOf,
  compareTraceNumbers,
  decodeTraceCoveragePolicy,
  DEFAULT_TRACE_COMMAND_TIMEOUT_MS,
  DEFAULT_TRACE_PREFIX_CAP,
  EXACT_TOLERANCE,
  hasForbiddenTraceProtoKey,
  toleranceAt,
  TraceCoverageEvidence,
  TraceCoveragePolicy,
  TraceDiffError,
  ulpDistance,
  type LocalizedTraceFailingVector,
  type NumericComparison,
  type TraceCommandOptions,
  type TraceCommandRun,
  type TraceCommandSide,
  type TraceDiffOptions,
  type TraceDiffOutcome,
  type TraceDiffReceiptWithCoverage,
  type TraceEntrypoint,
  type TracePrecedingAction,
  type TraceSideSteps,
  type TraceStateFieldDiff,
  type TraceStateLocalization,
  type TraceStepSource,
} from "./trace-diff-compare.ts";
export { parseTraceJsonl, splitCommand } from "./trace-diff-parse.ts";

const { capPush, decStep, err, firstD, locState, tickOf } = traceCompareOps;
const {
  buildCoverageEvidence,
  prepareTraceCommand,
  pull,
  resolveCommandErrText,
  sealOutcome,
} = traceParseOps;

type Diff = TraceStateFieldDiff;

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
    const coverage = buildCoverageEvidence({
      requireRevisit,
      bothRevisited,
      revisitCount,
      seenStatesSize: seenStates.size,
      portSeenStatesSize: portSeenStates.size,
      firstRevisit,
    });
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
    return sealOutcome({
      o,
      idx,
      min,
      tol,
      verdict: verdictOf(div, idx, min),
      div,
      rW,
      pW,
      loc,
      coverage,
    });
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
  const {
    argv,
    entry,
    env,
    loadAware,
    baseTimeout,
    stallTimeoutMs,
    maxTimeoutMs,
    maxTimeoutRetries,
  } = yield* prepareTraceCommand(o, hashImpl);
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
    const errText = resolveCommandErrText({
      capturedStderr,
      attemptErrChunks,
      errorTail: receipt.errorTail,
    });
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
