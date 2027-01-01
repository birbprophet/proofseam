import type * as Effect from "effect/Effect";
import * as S from "effect/Schema";

export const DEFAULT_PAIRS = 3;
export const DEFAULT_JOBS = 1;
export const DEFAULT_CONCURRENCY = 1;
export const DEFAULT_MIN_AVAILABLE_MEM_MIB = 16_384;
export const LARGE_INPUT_BYTES_THRESHOLD = 100 * 1024 * 1024;
export const DEFAULT_TIMEOUT_MS = 120_000;
export const PERF_EVENTS = "instructions:u,cycles:u";

const STRICT_DECODE = { onExcessProperty: "error" } as const;
const UNSIGNED_INT_RE = /^[0-9]+$/u;
const MUTATION_ID_RE = /^[A-Za-z0-9._-]+$/u;
const WINDOWS_DRIVE_RE = /^[A-Za-z]:/u;
const TIME_RSS_RE = /Maximum resident set size \(kbytes\):\s*([0-9]+)/u;
const TIME_WALL_RE =
  /Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*([^\r\n]+)/u;
const MEM_AVAILABLE_RE = /^MemAvailable:\s+([0-9]+)\s+kB$/mu;
const WALL_MS_RE = /^([0-9]+):([0-5][0-9](?:\.[0-9]+)?)$/u;
const WALL_HMS_RE = /^([0-9]+):([0-5][0-9]):([0-5][0-9](?:\.[0-9]+)?)$/u;

const PositiveInt = S.Int.check(S.isGreaterThanOrEqualTo(1));
const NonNegativeInt = S.Int.check(S.isGreaterThanOrEqualTo(0));
const NonNegativeFinite = S.Finite.check(S.isGreaterThanOrEqualTo(0));

export const ProfilerKindSchema = S.Literals(["auto", "perf", "cachegrind"]);
export type ProfilerKind = typeof ProfilerKindSchema.Type;

export const ActiveProfilerSchema = S.Literals(["perf", "cachegrind"]);
export type ActiveProfiler = typeof ActiveProfilerSchema.Type;

export const DuelRoleSchema = S.Literals(["baseline", "candidate"]);
export type DuelRole = typeof DuelRoleSchema.Type;

export const ExpectedOutcomeSchema = S.Literals(["killed", "survived"]);
export type ExpectedOutcome = typeof ExpectedOutcomeSchema.Type;

export const EquivalenceFields = {
  label: S.optionalKey(S.Literal("equivalent-mutant")),
  reason: S.optionalKey(S.NonEmptyString),
  review: S.optionalKey(S.NonEmptyString),
};

export interface EquivalenceSummary {
  readonly equivalent: number;
  readonly equivalents: ReadonlyArray<{
    readonly id: string;
    readonly label: "equivalent-mutant" | undefined;
    readonly reason: string | undefined;
    readonly review: string | undefined;
  }>;
}

export const DuelOptionsSchema = S.Struct({
  mode: S.Literal("duel"),
  baselinePath: S.NonEmptyString,
  candidatePath: S.NonEmptyString,
  inputPath: S.NonEmptyString,
  pairs: PositiveInt,
  jobs: PositiveInt,
  concurrency: PositiveInt,
  profiler: ProfilerKindSchema,
  minAvailableMemMib: NonNegativeInt,
  largeInputThresholdBytes: PositiveInt,
  timeoutMs: PositiveInt,
  extraArgs: S.Array(S.String),
  json: S.Boolean,
});
export type DuelOptions = typeof DuelOptionsSchema.Type;

export const MutateOptionsSchema = S.Struct({
  mode: S.Literal("mutate"),
  manifestPath: S.NonEmptyString,
  sourceRoot: S.NonEmptyString,
  checkCmd: S.NonEmptyString,
  checkArgs: S.Array(S.String),
  timeoutMs: PositiveInt,
  json: S.Boolean,
});
export type MutateOptions = typeof MutateOptionsSchema.Type;

export const BenchCommandSchema = S.Union([
  DuelOptionsSchema,
  MutateOptionsSchema,
]);
export type BenchCommand = typeof BenchCommandSchema.Type;

export const RusageMetricsSchema = S.Struct({
  wallSeconds: NonNegativeFinite,
  peakRssKib: NonNegativeInt,
});
export type RusageMetrics = typeof RusageMetricsSchema.Type;

export interface PerfStatCounters {
  readonly instructions: number;
  readonly cycles: number;
}

export interface CachegrindCounters {
  readonly instructions: number;
  readonly cycles: null;
}

export interface TrialMeasurement {
  readonly role: DuelRole;
  readonly pairIndex: number;
  readonly profiler: ActiveProfiler;
  readonly exitCode: number | null;
  readonly signal: string | null;
  readonly timedOut: boolean;
  readonly instructions: number;
  readonly cycles: number | null;
  readonly wallSeconds: number;
  readonly peakRssKib: number;
  readonly stdoutSha256: string;
  readonly stdoutBytes: number;
}

export interface DuelPairMeasurement {
  readonly pairIndex: number;
  readonly order: readonly [DuelRole, DuelRole];
  readonly baseline: TrialMeasurement;
  readonly candidate: TrialMeasurement;
}

export interface MetricDeltaSummary {
  readonly baselineMin: number;
  readonly baselineMax: number;
  readonly baselineMedian: number;
  readonly candidateMin: number;
  readonly candidateMax: number;
  readonly candidateMedian: number;
  readonly deltaMin: number;
  readonly deltaMax: number;
  readonly deltaMedian: number;
  readonly medianDiff: number;
  readonly pctChange: number;
}

export interface DuelSummary {
  readonly pairs: number;
  readonly profiler: ActiveProfiler;
  readonly instructions: MetricDeltaSummary;
  readonly cycles: MetricDeltaSummary | null;
  readonly wallSeconds: MetricDeltaSummary;
  readonly peakRssKib: MetricDeltaSummary;
  readonly stdoutMatchedAllPairs: boolean;
}

export interface DuelRunnerDeps {
  readonly readMeminfo?: () => Result.Result<string, string>;
  readonly probeProfiler?: (
    requested: ProfilerKind
  ) => Result.Result<ActiveProfiler, string>;
  readonly executeTrial?: (input: {
    readonly role: DuelRole;
    readonly pairIndex: number;
    readonly binaryPath: string;
    readonly inputPath: string;
    readonly jobs: number;
    readonly profiler: ActiveProfiler;
    readonly timeoutMs: number;
    readonly extraArgs: ReadonlyArray<string>;
  }) => Result.Result<TrialMeasurement, string>;
}

export interface MutationResult {
  readonly id: string;
  readonly file: string;
  readonly expectedOutcome: ExpectedOutcome;
  readonly actualOutcome: ExpectedOutcome;
  readonly matchesExpected: boolean;
  readonly exitCode: number | null;
  readonly signal: string | null;
  readonly timedOut: boolean;
  readonly restoredExact: boolean;
}

export interface MutationReplayReport extends EquivalenceSummary {
  readonly sourceUnchanged: boolean;
  readonly total: number;
  readonly killed: number;
  readonly survived: number;
  readonly timedOut: number;
  readonly mismatchedExpected: number;
  readonly ok: boolean;
  readonly results: ReadonlyArray<MutationResult>;
}

export interface MutateCheckRun {
  readonly evidence?: string;
  readonly exitCode: number | null;
  readonly signal: string | null;
  readonly timedOut: boolean;
}

export interface MutateRunnerDeps {
  readonly runCheck?: (input: {
    readonly cwd: string;
    readonly checkCmd: string;
    readonly checkArgs: ReadonlyArray<string>;
    readonly timeoutMs: number;
    readonly mutationId: string;
  }) => Result.Result<MutateCheckRun, string>;
}

const decodeBenchCommand = S.decodeUnknownResult(
  BenchCommandSchema,
  STRICT_DECODE
);

const decodeRusageMetrics = S.decodeUnknownResult(
  RusageMetricsSchema,
  STRICT_DECODE
);
const encodeJsonPretty = S.encodeSync(
  S.fromJsonString(S.Unknown, { space: 2 })
);

export const kcheckBenchSchemaOps = {
  MEM_AVAILABLE_RE,
  MUTATION_ID_RE,
  STRICT_DECODE,
  TIME_RSS_RE,
  TIME_WALL_RE,
  UNSIGNED_INT_RE,
  WALL_HMS_RE,
  WALL_MS_RE,
  WINDOWS_DRIVE_RE,
  decodeBenchCommand,
  decodeRusageMetrics,
  encodeJsonPretty,
};
