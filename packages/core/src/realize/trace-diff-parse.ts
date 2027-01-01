import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Num from "effect/Number";
import * as O from "effect/Option";
import * as Res from "effect/Result";
import * as S from "effect/String";

import { bunParseJsonlExact } from "../bun-runtime.ts";
import {
  encodeTraceJson,
  parseStrictJson,
  reviveTraceJson,
  sealTraceDiffReceipt,
  type Sha256Digest,
  sha256Digest,
  TRACE_DIFF_SCHEMA_VERSION,
  type TraceDiffReceiptBody,
  type TraceDiffVerdict,
  type TraceDivergence,
  type TraceStep,
  type TraceTolerance,
  TRACE_VECTOR_SCHEMA_VERSION,
} from "../contract/index.ts";
import {
  MAX_AUDIT_TIMEOUT_MS,
  validateAuditTimeoutMs,
} from "./audit-diagnostics.ts";
import { errMsg, isRec } from "./proc.ts";
import {
  DEFAULT_TRACE_COMMAND_TIMEOUT_MS,
  type LocalizedTraceFailingVector,
  type TraceCommandRun,
  traceCompareOps,
  type TraceCoverageEvidence,
  type TraceDiffError,
  type TraceDiffOptions,
  type TraceDiffOutcome,
  type TraceDiffReceiptWithCoverage,
  type TraceEntrypoint,
  type TraceStateLocalization,
  type TraceStepSource,
} from "./trace-diff-compare.ts";

const { err } = traceCompareOps;

export const parseTraceJsonl = (
  text: string
): Res.Result<ReadonlyArray<unknown>, TraceDiffError> => {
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

export const iterOf = (s: TraceStepSource) =>
  Symbol.asyncIterator in s ? s[Symbol.asyncIterator]() : s[Symbol.iterator]();

export const closeIt = (it: Iterator<unknown> | AsyncIterator<unknown>) =>
  E.tryPromise(async () => {
    await it.return?.();
  }).pipe(E.orElseSucceed(() => undefined));

export const decodeChunks = (chunks: ReadonlyArray<Uint8Array>): string => {
  if (chunks.length === 0) return "";
  const dec = new TextDecoder("utf-8", { fatal: true });
  let text = "";
  for (const chunk of chunks) text += dec.decode(chunk, { stream: true });
  return text + dec.decode();
};

export const traceParseOps = {
  pull: (it: Iterator<unknown> | AsyncIterator<unknown>, side: string) =>
    E.tryPromise({
      try: async () => {
        const r = await it.next();
        return r.done === true ? O.none() : O.some<unknown>(r.value);
      },
      catch: (e) => err("command", `${side} stepper failed: ${errMsg(e)}`),
    }),
  buildCoverageEvidence: (args: {
    readonly requireRevisit: boolean;
    readonly bothRevisited: boolean;
    readonly revisitCount: number;
    readonly seenStatesSize: number;
    readonly portSeenStatesSize: number;
    readonly firstRevisit: {
      readonly firstSeenTick: number;
      readonly revisitTick: number;
      readonly stateDigest: Sha256Digest;
    } | null;
  }): TraceCoverageEvidence | undefined => {
    if (!args.requireRevisit) return undefined;
    return args.bothRevisited
      ? {
          requireStateRevisit: true,
          stateRevisited: true,
          uniqueStates: args.seenStatesSize,
          revisitCount: args.revisitCount,
          ...(args.firstRevisit === null
            ? {}
            : {
                firstSeenTick: args.firstRevisit.firstSeenTick,
                firstRevisitTick: args.firstRevisit.revisitTick,
                revisitedStateDigest: args.firstRevisit.stateDigest,
              }),
        }
      : {
          requireStateRevisit: true,
          stateRevisited: false,
          uniqueStates:
            args.revisitCount === 0
              ? args.seenStatesSize
              : args.portSeenStatesSize,
          revisitCount: 0,
        };
  },
  sealOutcome: (args: {
    readonly o: TraceDiffOptions;
    readonly idx: number;
    readonly min: number;
    readonly tol: TraceTolerance;
    readonly verdict: TraceDiffVerdict;
    readonly div: TraceDivergence | null;
    readonly rW: ReadonlyArray<TraceStep>;
    readonly pW: ReadonlyArray<TraceStep>;
    readonly loc: TraceStateLocalization | null;
    readonly coverage: TraceCoverageEvidence | undefined;
  }): TraceDiffOutcome => {
    const body: TraceDiffReceiptBody & {
      readonly coverage?: TraceCoverageEvidence;
    } = {
      schemaVersion: TRACE_DIFF_SCHEMA_VERSION,
      seamId: args.o.seamId,
      referenceEntrypoint: args.o.reference.entrypoint,
      referenceDigest: args.o.reference.digest,
      portEntrypoint: args.o.port.entrypoint,
      portDigest: args.o.port.digest,
      ...(args.o.seed === undefined ? {} : { seed: args.o.seed }),
      ticksChecked: args.idx,
      expectedMinTicks: args.min,
      tolerance: args.tol,
      verdict: args.verdict,
      firstDivergence: args.div,
      minimalPrefix: args.div ? [...args.rW] : [],
      ...(args.coverage === undefined ? {} : { coverage: args.coverage }),
    };
    const receipt: TraceDiffReceiptWithCoverage = sealTraceDiffReceipt(body);
    const vector: LocalizedTraceFailingVector | null = args.div
      ? {
          schemaVersion: TRACE_VECTOR_SCHEMA_VERSION,
          seamId: args.o.seamId,
          receiptDigest: receipt.receiptDigest,
          tolerance: args.tol,
          divergence: args.div,
          referenceSteps: [...args.rW],
          portSteps: [...args.pW],
          ...(args.loc ? { stateLocalization: args.loc } : {}),
        }
      : null;
    return { receipt, vector };
  },
  prepareTraceCommand: (
    o: TraceCommandRun,
    hashImpl: (cwd: string, entry: string) => O.Option<Sha256Digest>
  ) =>
    E.gen(function* () {
      const argv = yield* E.fromResult(splitCommand(o.command));
      const entry: TraceEntrypoint =
        o.entry === undefined
          ? {
              entrypoint: o.command,
              digest: sha256Digest(encodeTraceJson(argv)),
            }
          : yield* O.match(hashImpl(o.cwd, o.entry), {
              onNone: () =>
                E.fail(
                  err(
                    "io",
                    `Entrypoint must be a regular file inside the working directory without symbolic links: ${o.entry ?? ""}`
                  )
                ),
              onSome: (digest) =>
                E.succeed({ entrypoint: o.entry ?? "", digest }),
            });
      const env = {
        ...(o.seed === undefined
          ? {}
          : { PROOFSEAM_TRACE_SEED: String(o.seed) }),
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
      const maxTimeoutRetries: 0 | 1 = loadAware
        ? (o.maxTimeoutRetries ?? 1)
        : 0;
      return {
        argv,
        entry,
        env,
        loadAware,
        baseTimeout,
        stallTimeoutMs,
        maxTimeoutMs,
        maxTimeoutRetries,
      };
    }),
  resolveCommandErrText: (args: {
    readonly capturedStderr: string;
    readonly attemptErrChunks: ReadonlyArray<Uint8Array>;
    readonly errorTail: string;
  }): string => {
    const streamedErr = decodeChunks(args.attemptErrChunks);
    if (args.capturedStderr !== "") return args.capturedStderr;
    if (streamedErr !== "" && args.errorTail !== "")
      return `${args.errorTail}\n${streamedErr}`;
    return streamedErr !== "" ? streamedErr : args.errorTail;
  },
};
