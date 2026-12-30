import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as S from "effect/String";

import type { TraceDiffVerdict, TraceDivergence } from "../contract/index.ts";
import { truncateDiagnosticTail } from "./audit-diagnostics.ts";
import type { DeclarationError } from "./declared-file.ts";
import { runProcAsync } from "./proc.ts";
import {
  type Declaration,
  readTraceDeclarations,
} from "./trace-declaration.ts";
import {
  compareDeclaredTrace,
  type DeclaredTraceReport,
  type TraceCapture,
} from "./trace-declared.ts";

const LIVE_CLOCK = Clock.Clock.defaultValue();
export const MAX_DECLARED_STDERR_BYTES = 1024 * 1024;
const STDERR_HEAD_BYTES = 512;
const STDERR_TAIL_BYTES = 1024;

export interface DeclaredProducerRun {
  readonly capture: TraceCapture;
  readonly stderr: string;
  readonly stderrTruncated: boolean;
  readonly failureReason?: string;
  readonly signal?: string;
  readonly leftoverChildren?: boolean;
  readonly stderrOverflow?: boolean;
}

export interface DeclaredTraceRefusal {
  readonly code: DeclarationError["code"];
  readonly reason: string;
  readonly message: string;
  readonly side?: "reference" | "candidate";
  readonly field?: string;
  readonly position?: { readonly line: number; readonly column: number };
}

export interface DeclaredTraceStderr {
  readonly reference?: string;
  readonly candidate?: string;
  readonly truncated?: {
    readonly reference?: boolean;
    readonly candidate?: boolean;
  };
}

export interface DeclaredTraceComparisonResult {
  readonly name: string;
  readonly scope: "examples";
  readonly verdict: TraceDiffVerdict | "refused";
  readonly firstDifference: TraceDivergence | null;
  readonly coverage: DeclaredTraceReport["witnesses"];
  readonly tolerances: ReadonlyArray<DeclaredTraceReport["fields"][number]>;
  readonly plantedFaults: DeclaredTraceReport["killed"];
  readonly counts: {
    readonly reference: number | null;
    readonly candidate: number | null;
  };
  readonly refusal: DeclaredTraceRefusal | null;
  readonly stderr?: DeclaredTraceStderr;
}

export interface DeclaredTraceSuiteReport {
  readonly tool: "proofseam-realize";
  readonly command: "trace-diff";
  readonly config: string;
  readonly ok: boolean;
  readonly counts: {
    readonly total: number;
    readonly equivalent: number;
    readonly diverged: number;
    readonly incomplete: number;
    readonly refused: number;
  };
  readonly comparisons: ReadonlyArray<DeclaredTraceComparisonResult>;
}

const concatBytes = (chunks: ReadonlyArray<Uint8Array>): Uint8Array => {
  let total = 0;
  for (const chunk of chunks) total += chunk.byteLength;
  const out = new Uint8Array(total);
  let offset = 0;
  for (const chunk of chunks) {
    out.set(chunk, offset);
    offset += chunk.byteLength;
  }
  return out;
};

const shortStderr = (
  chunks: ReadonlyArray<Uint8Array>,
  overflowed: boolean
): { readonly text: string; readonly truncated: boolean } => {
  if (chunks.length === 0)
    return overflowed
      ? { text: "[stderr truncated: exceeded limit]", truncated: true }
      : { text: "", truncated: false };
  const decoded = new TextDecoder("utf-8", { fatal: false }).decode(
    concatBytes(chunks)
  );
  const res = truncateDiagnosticTail(decoded, {
    headBytes: STDERR_HEAD_BYTES,
    tailBytes: STDERR_TAIL_BYTES,
  });
  return { text: res.text, truncated: res.truncated || overflowed };
};

const elapsedMsFrom = (start: bigint, end: bigint): number => {
  const delta = end - start;
  if (delta <= 0n) return 0;
  return Number((delta + 999_999n) / 1_000_000n);
};

export const producerEnv = (d: Declaration): Record<string, string> => {
  const min = typeof d.rows === "number" ? d.rows : d.rows.min;
  const max = typeof d.rows === "number" ? d.rows : d.rows.max;
  return {
    PROOFSEAM_TRACE_NAME: d.name,
    PROOFSEAM_TRACE_MAX_TICKS: String(max),
    PROOFSEAM_TRACE_ROWS_MIN: String(min),
    PROOFSEAM_TRACE_ROWS_MAX: String(max),
  };
};

export const runDeclaredProducer = (input: {
  readonly argv: ReadonlyArray<string>;
  readonly cwd: string;
  readonly timeoutMs: number;
  readonly maxBytes: number;
  readonly env: Record<string, string>;
  readonly side: "reference" | "candidate";
}): E.Effect<DeclaredProducerRun> =>
  E.gen(function* () {
    const stdoutChunks: Array<Uint8Array> = [];
    const stderrChunks: Array<Uint8Array> = [];
    const state = {
      stdoutBytes: 0,
      stderrBytes: 0,
      stdoutOverflow: false,
      stderrOverflow: false,
    };
    const start = yield* Clock.monotonicTimeNanos;
    const cmd = input.argv[0] ?? "";
    const args = A.drop(input.argv, 1);
    const out = yield* E.result(
      runProcAsync({
        cmd,
        args,
        cwd: input.cwd,
        env: input.env,
        envMode: "sanitized",
        identity: "fresh",
        timeoutMs: input.timeoutMs,
        maxStdoutBytes: input.maxBytes,
        maxStderrBytes: MAX_DECLARED_STDERR_BYTES,
        rejectLeftoverChildren: true,
        onStdoutChunk: (chunk) => {
          if (state.stdoutBytes + chunk.byteLength <= input.maxBytes) {
            stdoutChunks.push(chunk.slice());
            state.stdoutBytes += chunk.byteLength;
          } else {
            state.stdoutOverflow = true;
          }
        },
        onStderrChunk: (chunk) => {
          if (
            state.stderrBytes + chunk.byteLength <=
            MAX_DECLARED_STDERR_BYTES
          ) {
            stderrChunks.push(chunk.slice());
            state.stderrBytes += chunk.byteLength;
          } else {
            state.stderrOverflow = true;
          }
        },
      })
    );
    const end = yield* Clock.monotonicTimeNanos;
    const elapsedMs = elapsedMsFrom(start, end);
    if (R.isSuccess(out)) {
      const res = out.success;
      const err = shortStderr(stderrChunks, state.stderrOverflow);
      let failureReason: string | undefined;
      if (res.code !== 0)
        failureReason = `${input.side}: exited with code ${String(res.code)}`;
      else if (elapsedMs > input.timeoutMs)
        failureReason = `${input.side}: elapsed ${String(elapsedMs)}ms exceeded timeout_ms (${String(input.timeoutMs)})`;
      return {
        capture: {
          stdout: concatBytes(stdoutChunks),
          exitCode: res.code,
          elapsedMs,
          timedOut: false,
          truncated: state.stdoutOverflow,
        },
        stderr: err.text,
        stderrTruncated: err.truncated,
        ...(failureReason === undefined ? {} : { failureReason }),
      } satisfies DeclaredProducerRun;
    }
    const e = out.failure;
    const timedOut = e.timedOut === true;
    const truncated =
      state.stdoutOverflow ||
      (e.truncated === true && e.overflowStream === "stdout");
    const errOverflow =
      state.stderrOverflow ||
      (e.truncated === true && e.overflowStream === "stderr");
    const leftoverChildren = e.leftoverChildren === true;
    const err = shortStderr(stderrChunks, errOverflow);
    let failureReason = `${input.side}: ${e.message}`;
    if (leftoverChildren)
      failureReason = `${input.side}: left child process running`;
    else if (timedOut)
      failureReason = `${input.side}: timed out after ${String(input.timeoutMs)}ms`;
    else if (truncated)
      failureReason = `${input.side}: stdout exceeded max_bytes (${String(input.maxBytes)})`;
    else if (errOverflow)
      failureReason = `${input.side}: stderr exceeded ${String(MAX_DECLARED_STDERR_BYTES)} bytes`;
    else if (e.signal !== undefined)
      failureReason = `${input.side}: terminated by signal ${e.signal}`;
    return {
      capture: {
        stdout: concatBytes(stdoutChunks),
        exitCode: null,
        elapsedMs,
        timedOut,
        truncated,
      },
      stderr: err.text,
      stderrTruncated: err.truncated,
      failureReason,
      ...(e.signal === undefined ? {} : { signal: e.signal }),
      ...(leftoverChildren ? { leftoverChildren: true } : {}),
      ...(errOverflow ? { stderrOverflow: true } : {}),
    } satisfies DeclaredProducerRun;
  }).pipe(E.provideService(Clock.Clock, LIVE_CLOCK));

const buildStderr = (
  ref: DeclaredProducerRun,
  cand: DeclaredProducerRun
): DeclaredTraceStderr | undefined => {
  const hasRef = ref.stderr !== "";
  const hasCand = cand.stderr !== "";
  if (!hasRef && !hasCand) return undefined;
  const hasTrunc = ref.stderrTruncated || cand.stderrTruncated;
  return {
    ...(hasRef ? { reference: ref.stderr } : {}),
    ...(hasCand ? { candidate: cand.stderr } : {}),
    ...(hasTrunc
      ? {
          truncated: {
            ...(ref.stderrTruncated ? { reference: true } : {}),
            ...(cand.stderrTruncated ? { candidate: true } : {}),
          },
        }
      : {}),
  };
};

const refusedEntry = (
  name: string,
  refusal: DeclaredTraceRefusal,
  stderr: DeclaredTraceStderr | undefined
): DeclaredTraceComparisonResult => ({
  name,
  scope: "examples",
  verdict: "refused",
  firstDifference: null,
  coverage: [],
  tolerances: [],
  plantedFaults: [],
  counts: { reference: null, candidate: null },
  refusal,
  ...(stderr === undefined ? {} : { stderr }),
});

export const runDeclaredTraceComparison = (input: {
  readonly source: string;
  readonly declaration: Declaration;
  readonly cwd: string;
  readonly order?: "parallel" | "ref-first" | "candidate-first";
}): E.Effect<DeclaredTraceComparisonResult> =>
  E.gen(function* () {
    const d = input.declaration;
    const env = producerEnv(d);
    const runSide = (side: "reference" | "candidate") =>
      runDeclaredProducer({
        argv: side === "reference" ? d.reference : d.candidate,
        cwd: input.cwd,
        timeoutMs: d.timeout_ms,
        maxBytes: d.max_bytes,
        env,
        side,
      });
    const order = input.order ?? "parallel";
    let refRun: DeclaredProducerRun;
    let candRun: DeclaredProducerRun;
    if (order === "ref-first") {
      refRun = yield* runSide("reference");
      candRun = yield* runSide("candidate");
    } else if (order === "candidate-first") {
      candRun = yield* runSide("candidate");
      refRun = yield* runSide("reference");
    } else {
      [refRun, candRun] = yield* E.all(
        [runSide("reference"), runSide("candidate")],
        { concurrency: 2 }
      );
    }
    const stderr = buildStderr(refRun, candRun);
    const sideRuns = [
      ["reference", refRun],
      ["candidate", candRun],
    ] as const;
    for (const [side, run] of sideRuns) {
      if (run.failureReason === undefined) continue;
      if (run.leftoverChildren === true || run.stderrOverflow === true)
        return refusedEntry(
          d.name,
          {
            code: "producer",
            side,
            reason: run.failureReason,
            message: run.failureReason,
          },
          stderr
        );
      break;
    }
    const compared = compareDeclaredTrace({
      source: input.source,
      name: d.name,
      reference: refRun.capture,
      candidate: candRun.capture,
    });
    if (R.isFailure(compared)) {
      const e = compared.failure;
      let sideRun: DeclaredProducerRun | undefined;
      if (e.side === "reference") sideRun = refRun;
      else if (e.side === "candidate") sideRun = candRun;
      const override =
        e.code === "producer" && sideRun?.failureReason !== undefined
          ? sideRun.failureReason
          : undefined;
      return refusedEntry(
        d.name,
        {
          code: e.code,
          reason: override ?? e.reason,
          message: override ?? e.message,
          ...(e.side === undefined ? {} : { side: e.side }),
          ...(e.field === undefined ? {} : { field: e.field }),
          ...(e.position === undefined ? {} : { position: e.position }),
        },
        stderr
      );
    }
    const rep = compared.success;
    return {
      name: rep.name,
      scope: rep.scope,
      verdict: rep.verdict,
      firstDifference: rep.divergence,
      coverage: rep.witnesses,
      tolerances: rep.fields,
      plantedFaults: rep.killed,
      counts: rep.rows,
      refusal: null,
      ...(stderr === undefined ? {} : { stderr }),
    };
  });

export const runDeclaredTraceSuite = (input: {
  readonly source: string;
  readonly configPath: string;
  readonly cwd: string;
  readonly name?: string | undefined;
  readonly order?: "parallel" | "ref-first" | "candidate-first";
}): E.Effect<
  DeclaredTraceSuiteReport,
  { readonly code: "usage" | "config"; readonly message: string }
> =>
  E.gen(function* () {
    const parsed = readTraceDeclarations(input.source);
    if (R.isFailure(parsed)) {
      const err = parsed.failure;
      const noDecls =
        err.code === "section" &&
        (err.reason === "missing [[trace-diff]]" ||
          err.reason === "expected [[trace-diff]] declarations");
      return yield* E.fail({
        code: noDecls ? ("usage" as const) : ("config" as const),
        message: err.message,
      });
    }
    const all = parsed.success;
    let selected = all;
    if (input.name !== undefined) {
      const found = A.findFirst(all, (d) => d.name === input.name);
      if (found._tag === "None")
        return yield* E.fail({
          code: "usage" as const,
          message: `Unknown trace-diff declaration: ${input.name}`,
        });
      selected = [found.value];
    }
    const comparisons = yield* E.forEach(
      selected,
      (declaration) =>
        runDeclaredTraceComparison({
          source: input.source,
          declaration,
          cwd: input.cwd,
          ...(input.order === undefined ? {} : { order: input.order }),
        }),
      { concurrency: 1 }
    );
    let equivalent = 0;
    let diverged = 0;
    let incomplete = 0;
    let refused = 0;
    for (const c of comparisons) {
      if (c.verdict === "equivalent") equivalent += 1;
      else if (c.verdict === "diverged") diverged += 1;
      else if (c.verdict === "incomplete") incomplete += 1;
      else refused += 1;
    }
    return {
      tool: "proofseam-realize",
      command: "trace-diff",
      config: input.configPath,
      ok: equivalent === comparisons.length,
      counts: {
        total: comparisons.length,
        equivalent,
        diverged,
        incomplete,
        refused,
      },
      comparisons,
    };
  });

const fmtTol = (f: DeclaredTraceReport["fields"][number]): string => {
  const eps = f.epsilon === undefined ? "" : `=${String(f.epsilon)}`;
  const norm =
    f.normTolerance === undefined ? "" : ` norm=${String(f.normTolerance)}`;
  return `${f.name}:${f.comparator}${eps}${norm} largest=${String(f.largest)}`;
};

export const formatDeclaredTraceText = (
  report: DeclaredTraceSuiteReport
): string => {
  const lines: Array<string> = [];
  for (const c of report.comparisons) {
    const rows =
      c.counts.reference === null && c.counts.candidate === null
        ? "-"
        : `ref=${String(c.counts.reference ?? "-")} cand=${String(c.counts.candidate ?? "-")}`;
    lines.push(`trace-diff: ${c.name} ${c.verdict} (${rows})`);
    if (c.firstDifference !== null)
      lines.push(
        `  first-diff: tick=${String(c.firstDifference.tick)} ${c.firstDifference.fieldPath}: ${c.firstDifference.message}`
      );
    if (c.coverage.length > 0)
      lines.push(
        `  coverage: ${A.join(
          A.map(
            c.coverage,
            (w) =>
              `${w.name}@ref:${String(w.reference)}/cand:${String(w.candidate)}${w.domainWide === true ? " (domain-wide)" : ""}`
          ),
          ", "
        )}`
      );
    if (c.tolerances.length > 0)
      lines.push(`  tolerances: ${A.join(A.map(c.tolerances, fmtTol), ", ")}`);
    if (c.plantedFaults.length > 0)
      lines.push(
        `  faults-killed: ${A.join(
          A.map(
            c.plantedFaults,
            (f) => `${f.name}@${String(f.tick)}.${f.field}`
          ),
          ", "
        )}`
      );
    if (c.refusal !== null)
      lines.push(`  refusal (${c.refusal.code}): ${c.refusal.message}`);
    if (c.stderr?.reference !== undefined)
      lines.push(
        `  stderr (reference, not read as trace${c.stderr.truncated?.reference === true ? ", truncated" : ""}): ${c.stderr.reference}`
      );
    if (c.stderr?.candidate !== undefined)
      lines.push(
        `  stderr (candidate, not read as trace${c.stderr.truncated?.candidate === true ? ", truncated" : ""}): ${c.stderr.candidate}`
      );
  }
  lines.push(
    `summary: ${String(report.counts.equivalent)}/${String(report.counts.total)} equivalent, ${String(report.counts.diverged)} diverged, ${String(report.counts.incomplete)} incomplete, ${String(report.counts.refused)} refused`
  );
  return A.join(lines, "\n");
};

const mdCode = (s: string) =>
  `\`${S.replace(/\r?\n|\r/gu, " ")(S.replaceAll("|", "\\|")(S.replaceAll("`", "'")(s)))}\``;

export const formatDeclaredTraceMarkdown = (
  report: DeclaredTraceSuiteReport
): string => {
  const rows = A.map(report.comparisons, (c) => {
    const counts =
      c.counts.reference === null && c.counts.candidate === null
        ? "-"
        : `${String(c.counts.reference ?? "-")}/${String(c.counts.candidate ?? "-")}`;
    let detail = "-";
    if (c.refusal !== null) detail = mdCode(c.refusal.message);
    else if (c.firstDifference !== null)
      detail = mdCode(
        `tick=${String(c.firstDifference.tick)} ${c.firstDifference.fieldPath}`
      );
    return `| ${mdCode(c.name)} | \`${c.verdict}\` | \`${counts}\` | \`${String(c.coverage.length)}\` | \`${String(c.plantedFaults.length)}\` | ${detail} |`;
  });
  return A.join(
    [
      `### Proofseam Declared Trace Diff: \`${report.ok ? "PASS" : "FAIL"}\``,
      `Config: ${mdCode(report.config)} | Equivalent: \`${String(report.counts.equivalent)}/${String(report.counts.total)}\` | Diverged: \`${String(report.counts.diverged)}\` | Incomplete: \`${String(report.counts.incomplete)}\` | Refused: \`${String(report.counts.refused)}\``,
      "",
      "| Comparison | Verdict | Rows | Coverage | Faults killed | Detail |",
      "| --- | --- | --- | --- | --- | --- |",
      ...rows,
    ],
    "\n"
  );
};
