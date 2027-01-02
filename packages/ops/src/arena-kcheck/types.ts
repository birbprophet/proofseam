import type { spawn } from "node:child_process";

export const HOST_PATTERN = /^[A-Za-z0-9._-]+$/u;
export const POSITIVE_INT_PATTERN = /^[1-9][0-9]*$/u;
export const UNSIGNED_INT_PATTERN = /^[0-9]+$/u;
export const SHA256_PATTERN = /^[0-9a-f]{64}$/u;
export const PERF_EVENTS =
  "instructions:u,cycles:u,cache-misses:u,branch-misses:u";

export const PINNED_ARENA_TARBALL = "lean-arena-tests.tar.gz";
export const PINNED_ARENA_TARBALL_SHA256 =
  "26b3ad136c91ced5d82ffad50f8d6068c328ece7f0ec580f7de7f1ed0158b824";
export const PINNED_ARENA_COUNTS = {
  total: 492,
  good: 258,
  bad: 234,
} as const;
export const DEFAULT_ROUND_NAME = "round-2026-12";
export const DEFAULT_TIMEOUT_MS = 120_000;

export const DEFAULT_DIFF_PERIOD = 1_000_000;
export const DEFAULT_DIFF_EVENT = "instructions:u";
export const DEFAULT_DIFF_TOP = 30;
export const DEFAULT_SAMPLE_FILE_TIMEOUT_MS = 300_000;
export const MAX_LIMITS_JOBS = 64;

export type TargetCpu = "portable" | "x86-64-v3" | "native";
export type RunLabel = "ref" | "cand";
export type ParityExpected = "accept" | "reject";
export type ParityOutcome =
  | "accept"
  | "reject"
  | "policy"
  | "io"
  | "timeout"
  | "signal"
  | "error";
export type ParityDiffKind =
  | "match"
  | "gain"
  | "wrong_accept"
  | "regression"
  | "accept_stdout_mismatch"
  | "other_diff";

export interface MetricStats {
  readonly min: number;
  readonly max: number;
  readonly median: number;
  readonly spread: number;
}

export interface PairSample {
  readonly ref: number;
  readonly cand: number;
}

export interface PairComparisonSummary {
  readonly ref: MetricStats;
  readonly cand: MetricStats;
  readonly delta: MetricStats;
  readonly pctMedian: number;
}

export interface MeasurementSample {
  readonly label: RunLabel;
  readonly corpus: string;
  readonly jobs: string;
  readonly runIdx: number;
  readonly pairIdx: number;
  readonly rc: number;
  readonly insn: number;
  readonly cyc: number;
  readonly cache: number;
  readonly branch: number;
  readonly ipc: number;
  readonly secs: number;
  readonly rssMib: number;
  readonly outSha: string;
}

export interface ParityCaseOutcome {
  readonly outcome: ParityOutcome;
  readonly exitCode: number | null;
  readonly stdoutSha256: string;
}

export interface ParityCaseResult {
  readonly path: string;
  readonly expected: ParityExpected;
  readonly outcome: ParityOutcome;
  readonly exitCode: number | null;
  readonly stdoutSha256: string;
  readonly stderrTail: string;
  readonly durationMs: number;
}

export interface ParityCaseDiff {
  readonly path: string;
  readonly expected: ParityExpected;
  readonly kind: Exclude<ParityDiffKind, "match">;
  readonly refOutcome: ParityOutcome;
  readonly refExitCode: number | null;
  readonly candOutcome: ParityOutcome;
  readonly candExitCode: number | null;
}

export type ReportVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | ParityCaseDiff
  | ReadonlyArray<ReportVal>
  | { readonly [key: string]: ReportVal };

export interface ParityCorpusSpec {
  readonly name: string;
  readonly dirPath: string;
  readonly archivePath: string;
  readonly archiveSha256: string;
  readonly pinnedCounts:
    | { readonly total: number; readonly good: number; readonly bad: number }
    | undefined;
  readonly pinnedArchiveSha256: string | undefined;
  readonly tempRoot: string;
}

export interface BuildCliOptions {
  readonly repoFlag: string;
  readonly outDirFlag: string;
  readonly initPath: string;
  readonly stdPath: string;
  readonly corpora: ReadonlyArray<string>;
  readonly targetCpu: TargetCpu;
  readonly extraRustflags: string;
  readonly reuseInstrumented: boolean;
  readonly reuseInstrumentedPath: string;
  readonly parallelTrain: boolean;
  readonly trainArgs: ReadonlyArray<string>;
  readonly positional: ReadonlyArray<string>;
}

export interface TrainTask {
  readonly label: string;
  readonly jobs: "1" | "4";
  readonly inputPath: string;
  readonly prefix: string;
}

export interface TrainerResult {
  readonly label: string;
  readonly status: number;
  readonly stdout: string;
  readonly stderr: string;
  readonly durationMs: number;
  readonly errorMessage: string;
}

export interface ChildTracker {
  readonly register: (
    child: ReturnType<typeof spawn>,
    detached?: boolean
  ) => void;
  readonly unregister: (child: ReturnType<typeof spawn>) => void;
  readonly onAbort: (fn: () => void) => () => void;
  readonly isAborted: () => boolean;
  readonly reason: () => string | null;
  readonly abort: (reason: string) => void;
}

export type LimitFlag = "max-steps" | "max-depth" | "max-nodes";

export const DEFAULT_LIMIT_FLAGS: ReadonlyArray<LimitFlag> = [
  "max-steps",
  "max-depth",
  "max-nodes",
];

export const DEFAULT_LIMIT_CAPS: Readonly<Record<LimitFlag, number>> = {
  "max-steps": 1_000_000_000_000,
  "max-depth": 1_048_576,
  "max-nodes": 2_147_483_647,
};

export type ParseResult<T> =
  | { readonly ok: true; readonly help: true }
  | { readonly ok: true; readonly help: false; readonly value: T }
  | { readonly ok: false; readonly error: string };

export interface DiffCliOptions {
  readonly refBin: string;
  readonly bin: string;
  readonly repoFlag: string;
  readonly outDirFlag: string;
  readonly cacheDir: string;
  readonly corpuses: string;
  readonly corpus: string;
  readonly explicitInputs: ReadonlyArray<{
    readonly name: string;
    readonly path: string;
  }>;
  readonly period: number;
  readonly event: string;
  readonly top: number;
  readonly jobs: string;
  readonly extraArgs: ReadonlyArray<string>;
}

export interface LimitsCliOptions {
  readonly refBin: string;
  readonly bin: string;
  readonly repoFlag: string;
  readonly outDirFlag: string;
  readonly cacheDir: string;
  readonly corpus: string;
  readonly corpusDirFlag: string;
  readonly roundDirFlag: string;
  readonly roundArchiveFlag: string;
  readonly files: ReadonlyArray<string>;
  readonly sample: number | undefined;
  readonly flags: ReadonlyArray<LimitFlag>;
  readonly maxCap: number | undefined;
  readonly timeoutMs: number;
  readonly fileTimeoutMs: number | undefined;
  readonly jobs: string;
  readonly extraArgs: ReadonlyArray<string>;
  readonly failOnRegression: boolean;
}

export interface PerfSymbolSample {
  readonly symbol: string;
  readonly period: number;
  readonly samples: number;
}

export type PerfReportParseResult =
  | { readonly ok: true; readonly samples: ReadonlyArray<PerfSymbolSample> }
  | { readonly ok: false; readonly error: string };

export interface SymbolDiffRow {
  readonly symbol: string;
  readonly ref: number;
  readonly cand: number;
  readonly delta: number;
  readonly deltaPct: number | null;
  readonly sharePct: number;
}

export interface InstructionDiffSummary {
  readonly refTotal: number;
  readonly candTotal: number;
  readonly deltaTotal: number;
  readonly deltaPctTotal: number | null;
  readonly totalSymbols: number;
  readonly rows: ReadonlyArray<SymbolDiffRow>;
}

export type LimitProbeResult =
  | { readonly status: "accept"; readonly stdoutSha256: string }
  | { readonly status: "limit_reject" }
  | { readonly status: "error"; readonly reason: string };

export type LimitSearchResult =
  | {
      readonly ok: true;
      readonly minAccepted: number;
      readonly stdoutSha256: string;
      readonly probes: number;
    }
  | {
      readonly ok: false;
      readonly reason:
        | "invalid_cap"
        | "cap_exceeded"
        | "non_monotonic"
        | "probe_error"
        | "budget_exceeded"
        | "aborted";
      readonly detail: string;
      readonly probes: number;
    };

export type LimitRowStatus =
  | "IMPROVED"
  | "SAME"
  | "REGRESSED"
  | "TIMEOUT"
  | "BUDGET"
  | "ERROR";

export interface LimitComparisonRow {
  readonly file: string;
  readonly flag: LimitFlag;
  readonly refMin: number | null;
  readonly candMin: number | null;
  readonly delta: number | null;
  readonly status: LimitRowStatus;
  readonly refProbes: number;
  readonly candProbes: number;
  readonly detail?: string;
}

export interface LimitComparisonSummary {
  readonly checked: number;
  readonly improved: number;
  readonly same: number;
  readonly regressed: number;
  readonly timedOut: number;
  readonly budgeted: number;
  readonly errored: number;
  readonly aborted: boolean;
  readonly maxRegression: number;
  readonly ok: boolean;
  readonly failureReason: string | null;
  readonly rows: ReadonlyArray<LimitComparisonRow>;
}
