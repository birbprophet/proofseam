import { spawn, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  accessSync,
  closeSync,
  constants,
  existsSync,
  lstatSync,
  mkdirSync,
  mkdtempSync,
  openSync,
  readdirSync,
  readFileSync,
  realpathSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { delimiter, join, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";

import { parseStrictJson } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Clock from "effect/Clock";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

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

export const MutationEntrySchema = S.Struct({
  ...EquivalenceFields,
  id: S.NonEmptyString.check(S.isPattern(MUTATION_ID_RE)),
  file: S.NonEmptyString,
  find: S.NonEmptyString,
  replace: S.String,
  expectedOutcome: ExpectedOutcomeSchema,
  ladder: S.Literals(["WontCompile", "WontLint", "WontHold"]),
  oracle: S.NonEmptyString.check(S.isPattern(/\S/u)),
});
export type MutationEntry = typeof MutationEntrySchema.Type;

export const reviewedEquivalentId = "pr590-fit-bvar-ignore-none";

export const validEquivalence = (entry: MutationEntry): boolean => {
  if (entry.label === undefined)
    return (
      entry.reason === undefined &&
      entry.review === undefined &&
      entry.id !== reviewedEquivalentId
    );
  const reason = Str.trim(entry.reason ?? "");
  return (
    entry.id === reviewedEquivalentId &&
    entry.file === "rust/proofseam-kcheck-core/src/nbe/constant/fit.rs" &&
    entry.find === "if known != arg || known == Val::NONE {" &&
    entry.replace === "if known != arg {" &&
    entry.ladder === "WontHold" &&
    entry.oracle === "cargo test -p proofseam-kcheck-core apply_test" &&
    entry.expectedOutcome === "killed" &&
    reason.length >= 120 &&
    Arr.every(
      [
        "Val::NONE",
        "value.rs",
        "can_push_slot",
        "fits_ready",
        "new_app1",
        "new_app2",
        "new_app_fixed",
        "new_app_n",
      ],
      (name) => Str.includes(name)(reason)
    ) &&
    entry.review ===
      "https://github.com/birbprophet/proofseam/pull/666#issuecomment-8229022559"
  );
};

export const equivalenceSummary = (entries: ReadonlyArray<MutationEntry>) => {
  const equivalents = Arr.map(
    Arr.filter(entries, (e) => e.label === "equivalent-mutant"),
    ({ id, label, reason, review }) => ({ id, label, reason, review })
  );
  return { equivalent: equivalents.length, equivalents };
};
export type EquivalenceSummary = ReturnType<typeof equivalenceSummary>;

export const formatEquivalence = (summary: EquivalenceSummary): string =>
  Arr.join(
    [
      `equivalent=${String(summary.equivalent)}`,
      ...Arr.map(
        summary.equivalents,
        (e) => `${e.id} equivalent-mutant ${e.reason ?? ""} ${e.review ?? ""}`
      ),
    ],
    "\n"
  );

export const MutationManifestSchema = S.Struct({
  version: S.Literal(2),
  mutations: S.NonEmptyArray(MutationEntrySchema),
});
export type MutationManifest = typeof MutationManifestSchema.Type;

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
const decodeMutationManifest = S.decodeUnknownResult(
  MutationManifestSchema,
  STRICT_DECODE
);
const decodeRusageMetrics = S.decodeUnknownResult(
  RusageMetricsSchema,
  STRICT_DECODE
);
const encodeJsonPretty = S.encodeSync(
  S.fromJsonString(S.Unknown, { space: 2 })
);

const numberOrder = Order.make((a: number, b: number) => {
  if (a < b) return -1;
  if (a > b) return 1;
  return 0;
});

const decodeUtf8Strict = (bytes: Uint8Array): Result.Result<string, string> =>
  Result.try({
    try: () =>
      new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes),
    catch: () => "file content is not valid UTF-8",
  });

const readUtf8File = (filePath: string): Result.Result<string, string> =>
  Result.flatMap(
    Result.try({
      try: () => readFileSync(filePath),
      catch: (err) =>
        `failed to read file ${filePath}: ${err instanceof Error ? err.message : String(err)}`,
    }),
    decodeUtf8Strict
  );

const sha256File = (filePath: string): Result.Result<string, string> =>
  Result.try({
    try: () =>
      createHash("sha256").update(readFileSync(filePath)).digest("hex"),
    catch: (err) =>
      `failed to hash file ${filePath}: ${err instanceof Error ? err.message : String(err)}`,
  });

const sha256Bytes = (bytes: Uint8Array): string =>
  createHash("sha256").update(bytes).digest("hex");

const readEnv = (key: string, fallback = ""): string =>
  Effect.runSync(Config.String(key).pipe(Config.withDefault(fallback)));

const isExecutableFile = (filePath: string): boolean => {
  try {
    accessSync(filePath, constants.X_OK);
    return statSync(filePath).isFile();
  } catch {
    return false;
  }
};

const findOnPath = (binary: string): string | undefined => {
  const pathEnv = readEnv("PATH");
  for (const dir of Str.split(delimiter)(pathEnv)) {
    if (dir === "") continue;
    const candidate = join(dir, binary);
    if (isExecutableFile(candidate)) return candidate;
  }
  return undefined;
};

const hasControlChar = (raw: string): boolean => {
  for (let i = 0; i < raw.length; i += 1) {
    const codeOpt = Str.charCodeAt(i)(raw);
    if (
      Option.isSome(codeOpt) &&
      (codeOpt.value <= 0x1f || codeOpt.value === 0x7f)
    ) {
      return true;
    }
  }
  return false;
};

export const rejectPathTraversal = (
  raw: string
): Result.Result<string, string> => {
  if (raw === "" || Str.trim(raw) === "") {
    return Result.fail("path must be non-empty");
  }
  if (hasControlChar(raw)) {
    return Result.fail(`path contains control characters: ${raw}`);
  }
  const normalized = Str.replaceAll("\\", "/")(raw);
  const segments = Str.split("/")(normalized);
  if (Arr.some(segments, (segment) => segment === "..")) {
    return Result.fail(`path traversal segment '..' is forbidden: ${raw}`);
  }
  return Result.succeed(raw);
};

export const validateSafeRelativePath = (
  raw: string
): Result.Result<string, string> => {
  if (raw === "" || Str.trim(raw) === "") {
    return Result.fail("relative path must be non-empty");
  }
  if (hasControlChar(raw)) {
    return Result.fail(`relative path contains control characters: ${raw}`);
  }
  if (Str.includes("\\")(raw)) {
    return Result.fail(`relative path must use POSIX '/' separators: ${raw}`);
  }
  if (Str.startsWith("/")(raw) || WINDOWS_DRIVE_RE.test(raw)) {
    return Result.fail(`path must be relative, not absolute: ${raw}`);
  }
  const segments = Str.split("/")(raw);
  for (const segment of segments) {
    if (segment === "" || segment === "." || segment === "..") {
      return Result.fail(`unsafe relative path segment in: ${raw}`);
    }
  }
  return Result.succeed(raw);
};

export const resolvePathWithinRoot = (input: {
  readonly rootDir: string;
  readonly relPath: string;
}): Result.Result<string, string> =>
  Result.gen(function* () {
    const { rootDir, relPath } = input;
    const safeRel = yield* validateSafeRelativePath(relPath);
    const rootReal = yield* Result.try({
      try: () => {
        const st = statSync(rootDir);
        if (!st.isDirectory()) return "";
        return realpathSync(rootDir);
      },
      catch: () => `root directory does not exist: ${rootDir}`,
    });
    if (rootReal === "") {
      return yield* Result.fail(`root directory does not exist: ${rootDir}`);
    }
    const segments = Str.split("/")(safeRel);
    for (let i = 0; i < segments.length; i += 1) {
      const partial = join(rootReal, ...Arr.take(segments, i + 1));
      const isSym = yield* Result.try({
        try: () => lstatSync(partial).isSymbolicLink(),
        catch: () => `target file is missing or unreadable: ${safeRel}`,
      });
      if (isSym) {
        return yield* Result.fail(
          `target path traverses a symbolic link: ${safeRel}`
        );
      }
    }
    const fullPath = join(rootReal, safeRel);
    const isFile = yield* Result.try({
      try: () => lstatSync(fullPath).isFile(),
      catch: () => `target path is not a regular file: ${safeRel}`,
    });
    if (!isFile) {
      return yield* Result.fail(
        `target path is not a regular file: ${safeRel}`
      );
    }
    const targetReal = yield* Result.try({
      try: () => realpathSync(fullPath),
      catch: () => `cannot resolve target file: ${safeRel}`,
    });
    const rootPrefix = Str.endsWith(sep)(rootReal)
      ? rootReal
      : `${rootReal}${sep}`;
    if (!Str.startsWith(rootPrefix)(targetReal)) {
      return yield* Result.fail(`target escapes root directory: ${safeRel}`);
    }
    return targetReal;
  });

const parseStrictIntFlag = (
  flag: string,
  raw: string
): Result.Result<number, string> => {
  if (!UNSIGNED_INT_RE.test(raw)) {
    return Result.fail(`${flag} expects a non-negative integer, got: ${raw}`);
  }
  const value = Number(raw);
  if (!Number.isSafeInteger(value)) {
    return Result.fail(`${flag} integer out of safe range: ${raw}`);
  }
  return Result.succeed(value);
};

const readFlagValue = (
  args: ReadonlyArray<string>,
  index: number,
  flag: string
): Result.Result<string, string> => {
  const value = args[index + 1];
  if (value === undefined || value === "") {
    return Result.fail(`${flag} requires a value`);
  }
  return Result.succeed(value);
};

const parseDuelArgs = (
  args: ReadonlyArray<string>
): Result.Result<DuelOptions, string> =>
  Result.gen(function* () {
    let baselinePath: string | undefined;
    let candidatePath: string | undefined;
    let inputPath: string | undefined;
    let pairs: number | undefined;
    let jobs: number | undefined;
    let concurrency: number | undefined;
    let profiler: string | undefined;
    let minAvailableMemMib: number | undefined;
    let largeInputThresholdBytes: number | undefined;
    let timeoutMs: number | undefined;
    const extraArgs: Array<string> = [];
    let json = false;

    for (let i = 0; i < args.length; i += 1) {
      const arg = args[i] ?? "";
      if (arg === "--baseline" || arg === "--ref") {
        if (baselinePath !== undefined)
          return yield* Result.fail("duplicate --baseline/--ref flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        baselinePath = yield* rejectPathTraversal(val);
        continue;
      }
      if (arg === "--candidate" || arg === "--bin") {
        if (candidatePath !== undefined)
          return yield* Result.fail("duplicate --candidate/--bin flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        candidatePath = yield* rejectPathTraversal(val);
        continue;
      }
      if (arg === "--input") {
        if (inputPath !== undefined)
          return yield* Result.fail("duplicate --input flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        inputPath = yield* rejectPathTraversal(val);
        continue;
      }
      if (arg === "--pairs") {
        if (pairs !== undefined)
          return yield* Result.fail("duplicate --pairs flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        pairs = yield* parseStrictIntFlag(arg, val);
        continue;
      }
      if (arg === "--jobs") {
        if (jobs !== undefined)
          return yield* Result.fail("duplicate --jobs flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        jobs = yield* parseStrictIntFlag(arg, val);
        continue;
      }
      if (arg === "--concurrency") {
        if (concurrency !== undefined)
          return yield* Result.fail("duplicate --concurrency flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        concurrency = yield* parseStrictIntFlag(arg, val);
        continue;
      }
      if (arg === "--profiler") {
        if (profiler !== undefined)
          return yield* Result.fail("duplicate --profiler flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        profiler = val;
        continue;
      }
      if (arg === "--min-mem-mib") {
        if (minAvailableMemMib !== undefined)
          return yield* Result.fail("duplicate --min-mem-mib flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        minAvailableMemMib = yield* parseStrictIntFlag(arg, val);
        continue;
      }
      if (arg === "--large-threshold-bytes") {
        if (largeInputThresholdBytes !== undefined)
          return yield* Result.fail("duplicate --large-threshold-bytes flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        largeInputThresholdBytes = yield* parseStrictIntFlag(arg, val);
        continue;
      }
      if (arg === "--timeout-ms") {
        if (timeoutMs !== undefined)
          return yield* Result.fail("duplicate --timeout-ms flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        timeoutMs = yield* parseStrictIntFlag(arg, val);
        continue;
      }
      if (arg === "--extra-arg") {
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        extraArgs.push(val);
        continue;
      }
      if (arg === "--json") {
        json = true;
        continue;
      }
      return yield* Result.fail(`unknown duel flag`);
    }

    const decoded = yield* Result.mapError(
      decodeBenchCommand({
        mode: "duel",
        baselinePath,
        candidatePath,
        inputPath,
        pairs: pairs ?? DEFAULT_PAIRS,
        jobs: jobs ?? DEFAULT_JOBS,
        concurrency: concurrency ?? DEFAULT_CONCURRENCY,
        profiler: profiler ?? "auto",
        minAvailableMemMib: minAvailableMemMib ?? DEFAULT_MIN_AVAILABLE_MEM_MIB,
        largeInputThresholdBytes:
          largeInputThresholdBytes ?? LARGE_INPUT_BYTES_THRESHOLD,
        timeoutMs: timeoutMs ?? DEFAULT_TIMEOUT_MS,
        extraArgs,
        json,
      }),
      (err) => err.message
    );
    if (decoded.mode !== "duel") {
      return yield* Result.fail("unexpected command mode");
    }
    return decoded;
  });

const parseMutateArgs = (
  args: ReadonlyArray<string>
): Result.Result<MutateOptions, string> =>
  Result.gen(function* () {
    let manifestPath: string | undefined;
    let sourceRoot: string | undefined;
    let checkCmd: string | undefined;
    const checkArgs: Array<string> = [];
    let timeoutMs: number | undefined;
    let json = false;

    for (let i = 0; i < args.length; i += 1) {
      const arg = args[i] ?? "";
      if (arg === "--manifest") {
        if (manifestPath !== undefined)
          return yield* Result.fail("duplicate --manifest flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        manifestPath = yield* rejectPathTraversal(val);
        continue;
      }
      if (arg === "--source-root") {
        if (sourceRoot !== undefined)
          return yield* Result.fail("duplicate --source-root flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        sourceRoot = yield* rejectPathTraversal(val);
        continue;
      }
      if (arg === "--check-cmd") {
        if (checkCmd !== undefined)
          return yield* Result.fail("duplicate --check-cmd flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        checkCmd = yield* Result.mapError(
          rejectPathTraversal(val),
          () => "invalid --check-cmd path"
        );
        continue;
      }
      if (arg === "--check-arg") {
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        checkArgs.push(val);
        continue;
      }
      if (arg === "--timeout-ms") {
        if (timeoutMs !== undefined)
          return yield* Result.fail("duplicate --timeout-ms flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        timeoutMs = yield* parseStrictIntFlag(arg, val);
        continue;
      }
      if (arg === "--json") {
        json = true;
        continue;
      }
      return yield* Result.fail(`unknown mutate flag`);
    }

    const decoded = yield* Result.mapError(
      decodeBenchCommand({
        mode: "mutate",
        manifestPath,
        sourceRoot,
        checkCmd,
        checkArgs,
        timeoutMs: timeoutMs ?? DEFAULT_TIMEOUT_MS,
        json,
      }),
      (err) => err.message
    );
    if (decoded.mode !== "mutate") {
      return yield* Result.fail("unexpected command mode");
    }
    return decoded;
  });

export const parseBenchArgs = (
  argv: ReadonlyArray<string>
): Result.Result<BenchCommand, string> => {
  const mode = argv[0];
  const rest = Arr.drop(argv, 1);
  if (mode === "duel") return parseDuelArgs(rest);
  if (mode === "mutate") return parseMutateArgs(rest);
  return Result.fail(
    `unknown or missing subcommand: ${mode ?? "<none>"} (expected duel or mutate)`
  );
};

export const parseMemAvailableKib = (
  meminfo: string
): Result.Result<number, string> => {
  const match = MEM_AVAILABLE_RE.exec(meminfo);
  const raw = match?.[1];
  if (raw === undefined || !UNSIGNED_INT_RE.test(raw)) {
    return Result.fail("MemAvailable not found in /proc/meminfo");
  }
  const value = Number(raw);
  if (!Number.isSafeInteger(value) || value < 0) {
    return Result.fail(`invalid MemAvailable value: ${raw}`);
  }
  return Result.succeed(value);
};

export const checkDuelSafetyPolicy = (input: {
  readonly concurrency: number;
  readonly inputSizeBytes: number;
  readonly largeInputThresholdBytes: number;
  readonly availableMemMib: number;
  readonly minAvailableMemMib: number;
}): Result.Result<void, string> => {
  const {
    concurrency,
    inputSizeBytes,
    largeInputThresholdBytes,
    availableMemMib,
    minAvailableMemMib,
  } = input;
  if (!Number.isSafeInteger(concurrency) || concurrency < 1) {
    return Result.fail(`invalid concurrency: ${String(concurrency)}`);
  }
  if (!Number.isFinite(inputSizeBytes) || inputSizeBytes < 0) {
    return Result.fail(`invalid input size: ${String(inputSizeBytes)}`);
  }
  if (
    !Number.isFinite(largeInputThresholdBytes) ||
    largeInputThresholdBytes < 1
  ) {
    return Result.fail(
      `invalid large input threshold: ${String(largeInputThresholdBytes)}`
    );
  }
  if (!Number.isFinite(availableMemMib) || availableMemMib < 0) {
    return Result.fail(`invalid available memory: ${String(availableMemMib)}`);
  }
  if (!Number.isFinite(minAvailableMemMib) || minAvailableMemMib < 0) {
    return Result.fail(
      `invalid minimum memory threshold: ${String(minAvailableMemMib)}`
    );
  }
  if (inputSizeBytes >= largeInputThresholdBytes && concurrency > 1) {
    return Result.fail(
      `concurrency ${String(concurrency)} exceeds single-pair limit (1) for large input (${String(inputSizeBytes)} bytes >= ${String(largeInputThresholdBytes)} bytes)`
    );
  }
  if (minAvailableMemMib > 0 && availableMemMib < minAvailableMemMib) {
    return Result.fail(
      `insufficient available memory: ${String(Math.floor(availableMemMib))} MiB < required ${String(minAvailableMemMib)} MiB`
    );
  }
  return Result.succeed(undefined);
};

export const validateDuelBinaries = (input: {
  readonly baselinePath: string;
  readonly candidatePath: string;
}): Result.Result<
  {
    readonly baselineRealPath: string;
    readonly candidateRealPath: string;
    readonly baselineSha256: string;
    readonly candidateSha256: string;
  },
  string
> =>
  Result.gen(function* () {
    yield* rejectPathTraversal(input.baselinePath);
    yield* rejectPathTraversal(input.candidatePath);
    if (!isExecutableFile(input.baselinePath)) {
      return yield* Result.fail(
        `baseline binary is missing or not executable: ${input.baselinePath}`
      );
    }
    if (!isExecutableFile(input.candidatePath)) {
      return yield* Result.fail(
        `candidate binary is missing or not executable: ${input.candidatePath}`
      );
    }
    const baselineRealPath = yield* Result.try({
      try: () => realpathSync(input.baselinePath),
      catch: () => `cannot resolve baseline binary: ${input.baselinePath}`,
    });
    const candidateRealPath = yield* Result.try({
      try: () => realpathSync(input.candidatePath),
      catch: () => `cannot resolve candidate binary: ${input.candidatePath}`,
    });
    if (baselineRealPath === candidateRealPath) {
      return yield* Result.fail(
        `baseline and candidate resolve to the same binary: ${baselineRealPath}`
      );
    }
    const baselineSha256 = yield* sha256File(baselineRealPath);
    const candidateSha256 = yield* sha256File(candidateRealPath);
    if (baselineSha256 === candidateSha256) {
      return yield* Result.fail(
        `stale baseline binary has identical SHA-256 to candidate: ${baselineSha256}`
      );
    }
    return {
      baselineRealPath,
      candidateRealPath,
      baselineSha256,
      candidateSha256,
    };
  });

export const buildInterleavedSchedule = (
  pairs: number
): Result.Result<ReadonlyArray<readonly [DuelRole, DuelRole]>, string> => {
  if (!Number.isSafeInteger(pairs) || pairs < 1) {
    return Result.fail(
      `pairs must be a positive integer, got: ${String(pairs)}`
    );
  }
  const schedule: Array<readonly [DuelRole, DuelRole]> = [];
  for (let i = 0; i < pairs; i += 1) {
    schedule.push(
      i % 2 === 0 ? ["baseline", "candidate"] : ["candidate", "baseline"]
    );
  }
  return Result.succeed(schedule);
};

export const parsePerfStatOutput = (
  content: string
): Result.Result<PerfStatCounters, string> => {
  let instructions: number | undefined;
  let cycles: number | undefined;
  const lines = Str.split("\n")(content);
  for (let i = 0; i < lines.length; i += 1) {
    const line = Str.trim(lines[i] ?? "");
    if (line === "" || Str.startsWith("#")(line)) continue;
    const parts = Str.split(",")(line);
    if (parts.length < 3) {
      return Result.fail(
        `malformed perf stat CSV line ${String(i + 1)}: ${line}`
      );
    }
    const rawValue = Str.trim(parts[0]);
    const event = Str.trim(parts[2] ?? "");
    if (event !== "instructions:u" && event !== "cycles:u") continue;
    if (!UNSIGNED_INT_RE.test(rawValue)) {
      return Result.fail(`invalid perf stat counter for ${event}: ${rawValue}`);
    }
    const parsed = Number(rawValue);
    if (!Number.isSafeInteger(parsed) || parsed <= 0) {
      return Result.fail(
        `out-of-range perf stat counter for ${event}: ${rawValue}`
      );
    }
    if (event === "instructions:u") {
      if (instructions !== undefined) {
        return Result.fail(
          "duplicate instructions:u entry in perf stat output"
        );
      }
      instructions = parsed;
    } else {
      if (cycles !== undefined) {
        return Result.fail("duplicate cycles:u entry in perf stat output");
      }
      cycles = parsed;
    }
  }
  if (instructions === undefined) {
    return Result.fail("missing instructions:u counter in perf stat output");
  }
  if (cycles === undefined) {
    return Result.fail("missing cycles:u counter in perf stat output");
  }
  return Result.succeed({ instructions, cycles });
};

export const parseCachegrindOutput = (
  content: string
): Result.Result<CachegrindCounters, string> => {
  let hasIrEvents = false;
  let instructions: number | undefined;
  for (const rawLine of Str.split("\n")(content)) {
    const line = Str.trim(rawLine);
    if (Str.startsWith("events:")(line)) {
      const tokens = Arr.filter(
        Str.split(" ")(Str.trim(Str.slice(7)(line))),
        (t) => t !== ""
      );
      if (tokens[0] !== "Ir") {
        return Result.fail(
          `cachegrind events line does not start with Ir: ${line}`
        );
      }
      hasIrEvents = true;
      continue;
    }
    if (Str.startsWith("summary:")(line)) {
      if (instructions !== undefined) {
        return Result.fail("duplicate summary line in cachegrind output");
      }
      const tokens = Arr.filter(
        Str.split(" ")(Str.trim(Str.slice(8)(line))),
        (t) => t !== ""
      );
      const first = tokens[0] ?? "";
      if (!UNSIGNED_INT_RE.test(first)) {
        return Result.fail(`invalid cachegrind summary counter: ${line}`);
      }
      const parsed = Number(first);
      if (!Number.isSafeInteger(parsed) || parsed <= 0) {
        return Result.fail(`out-of-range cachegrind summary counter: ${first}`);
      }
      instructions = parsed;
    }
  }
  if (!hasIrEvents) {
    return Result.fail("missing events: Ir header in cachegrind output");
  }
  if (instructions === undefined) {
    return Result.fail("missing summary line in cachegrind output");
  }
  return Result.succeed({ instructions, cycles: null });
};

const parseWallClockString = (raw: string): Result.Result<number, string> => {
  const trimmed = Str.trim(raw);
  const hms = WALL_HMS_RE.exec(trimmed);
  if (hms !== null) {
    const hours = Number(hms[1]);
    const minutes = Number(hms[2]);
    const seconds = Number(hms[3]);
    const total = hours * 3600 + minutes * 60 + seconds;
    if (!Number.isFinite(total) || total < 0) {
      return Result.fail(`invalid wall time: ${trimmed}`);
    }
    return Result.succeed(total);
  }
  const ms = WALL_MS_RE.exec(trimmed);
  if (ms !== null) {
    const minutes = Number(ms[1]);
    const seconds = Number(ms[2]);
    const total = minutes * 60 + seconds;
    if (!Number.isFinite(total) || total < 0) {
      return Result.fail(`invalid wall time: ${trimmed}`);
    }
    return Result.succeed(total);
  }
  return Result.fail(`malformed wall clock time: ${trimmed}`);
};

export const parseTimeVerboseOutput = (
  content: string
): Result.Result<RusageMetrics, string> =>
  Result.gen(function* () {
    const rssMatch = TIME_RSS_RE.exec(content);
    const rssRaw = rssMatch?.[1];
    if (rssRaw === undefined || !UNSIGNED_INT_RE.test(rssRaw)) {
      return yield* Result.fail(
        "missing Maximum resident set size in time -v output"
      );
    }
    const peakRssKib = Number(rssRaw);
    if (!Number.isSafeInteger(peakRssKib) || peakRssKib < 0) {
      return yield* Result.fail(`invalid peak RSS value: ${rssRaw}`);
    }
    const wallMatch = TIME_WALL_RE.exec(content);
    const wallRaw = wallMatch?.[1];
    if (wallRaw === undefined) {
      return yield* Result.fail(
        "missing Elapsed wall clock time in time -v output"
      );
    }
    const wallSeconds = yield* parseWallClockString(wallRaw);
    return { wallSeconds, peakRssKib };
  });

export const parseRusageOutput = (
  rawJson: string
): Result.Result<RusageMetrics, string> =>
  Result.gen(function* () {
    const parsed = yield* Result.mapError(
      parseStrictJson(rawJson),
      ({ message }) => `invalid rusage JSON: ${message}`
    );
    return yield* Result.mapError(
      decodeRusageMetrics(parsed),
      ({ message }) => `invalid rusage metrics: ${message}`
    );
  });

export const validateTrialMeasurement = (input: {
  readonly trial: TrialMeasurement;
  readonly requireNonEmptyStdout?: boolean;
}): Result.Result<TrialMeasurement, string> => {
  const { trial } = input;
  const requireNonEmptyStdout = input.requireNonEmptyStdout ?? true;
  if (trial.timedOut) {
    return Result.fail(
      `${trial.role} pair ${String(trial.pairIndex)} timed out`
    );
  }
  if (trial.signal !== null) {
    return Result.fail(
      `${trial.role} pair ${String(trial.pairIndex)} terminated by signal ${trial.signal}`
    );
  }
  if (trial.exitCode !== 0) {
    return Result.fail(
      `${trial.role} pair ${String(trial.pairIndex)} exited with code ${String(trial.exitCode)}`
    );
  }
  if (requireNonEmptyStdout && trial.stdoutBytes <= 0) {
    return Result.fail(
      `${trial.role} pair ${String(trial.pairIndex)} produced empty stdout`
    );
  }
  if (!Number.isSafeInteger(trial.instructions) || trial.instructions <= 0) {
    return Result.fail(
      `${trial.role} pair ${String(trial.pairIndex)} has invalid instruction count: ${String(trial.instructions)}`
    );
  }
  if (trial.profiler === "perf") {
    if (
      trial.cycles === null ||
      !Number.isSafeInteger(trial.cycles) ||
      trial.cycles <= 0
    ) {
      return Result.fail(
        `${trial.role} pair ${String(trial.pairIndex)} has invalid perf cycle count`
      );
    }
  } else if (trial.cycles !== null) {
    return Result.fail(
      `${trial.role} pair ${String(trial.pairIndex)} reported unexpected cycles under cachegrind`
    );
  }
  if (!Number.isFinite(trial.wallSeconds) || trial.wallSeconds < 0) {
    return Result.fail(
      `${trial.role} pair ${String(trial.pairIndex)} has invalid wallSeconds`
    );
  }
  if (!Number.isSafeInteger(trial.peakRssKib) || trial.peakRssKib < 0) {
    return Result.fail(
      `${trial.role} pair ${String(trial.pairIndex)} has invalid peakRssKib`
    );
  }
  return Result.succeed(trial);
};

export const computeMedian = (
  values: ReadonlyArray<number>
): Result.Result<number, string> => {
  if (values.length === 0) {
    return Result.fail("cannot compute median of empty sequence");
  }
  for (const v of values) {
    if (!Number.isFinite(v)) {
      return Result.fail(`non-finite value in median input: ${String(v)}`);
    }
  }
  const sorted = Arr.sort(values, numberOrder);
  const mid = Math.floor(sorted.length / 2);
  const median =
    sorted.length % 2 === 1
      ? (sorted[mid] ?? 0)
      : ((sorted[mid - 1] ?? 0) + (sorted[mid] ?? 0)) / 2;
  return Result.succeed(median);
};

export const computeMetricDelta = (input: {
  readonly baseline: ReadonlyArray<number>;
  readonly candidate: ReadonlyArray<number>;
}): Result.Result<MetricDeltaSummary, string> =>
  Result.gen(function* () {
    const { baseline, candidate } = input;
    if (baseline.length === 0 || baseline.length !== candidate.length) {
      return yield* Result.fail(
        `paired metric arrays must be non-empty and equal length (${String(baseline.length)} vs ${String(candidate.length)})`
      );
    }
    const baselineMedian = yield* computeMedian(baseline);
    const candidateMedian = yield* computeMedian(candidate);
    const deltas: Array<number> = [];
    for (let i = 0; i < baseline.length; i += 1) {
      deltas.push((candidate[i] ?? 0) - (baseline[i] ?? 0));
    }
    const deltaMedian = yield* computeMedian(deltas);
    const baseSorted = Arr.sort(baseline, numberOrder);
    const candSorted = Arr.sort(candidate, numberOrder);
    const deltaSorted = Arr.sort(deltas, numberOrder);
    const medianDiff = candidateMedian - baselineMedian;
    const pctChange =
      baselineMedian === 0 ? 0 : (medianDiff / baselineMedian) * 100;
    return {
      baselineMin: baseSorted[0] ?? 0,
      baselineMax: baseSorted[baseSorted.length - 1] ?? 0,
      baselineMedian,
      candidateMin: candSorted[0] ?? 0,
      candidateMax: candSorted[candSorted.length - 1] ?? 0,
      candidateMedian,
      deltaMin: deltaSorted[0] ?? 0,
      deltaMax: deltaSorted[deltaSorted.length - 1] ?? 0,
      deltaMedian,
      medianDiff,
      pctChange,
    };
  });

export const summarizeDuelPairs = (
  pairs: ReadonlyArray<DuelPairMeasurement>
): Result.Result<DuelSummary, string> =>
  Result.gen(function* () {
    if (pairs.length === 0) {
      return yield* Result.fail("cannot summarize zero duel pairs");
    }
    const first = pairs[0];
    if (first === undefined) {
      return yield* Result.fail("cannot summarize zero duel pairs");
    }
    const profiler = first.baseline.profiler;
    let stdoutMatchedAllPairs = true;
    const baseInsn: Array<number> = [];
    const candInsn: Array<number> = [];
    const baseCyc: Array<number> = [];
    const candCyc: Array<number> = [];
    const baseWall: Array<number> = [];
    const candWall: Array<number> = [];
    const baseRss: Array<number> = [];
    const candRss: Array<number> = [];

    for (const pair of pairs) {
      yield* validateTrialMeasurement({ trial: pair.baseline });
      yield* validateTrialMeasurement({ trial: pair.candidate });
      if (
        pair.baseline.profiler !== profiler ||
        pair.candidate.profiler !== profiler
      ) {
        return yield* Result.fail(
          `mixed profilers across pair ${String(pair.pairIndex)}`
        );
      }
      if (pair.baseline.stdoutSha256 !== pair.candidate.stdoutSha256) {
        stdoutMatchedAllPairs = false;
      }
      baseInsn.push(pair.baseline.instructions);
      candInsn.push(pair.candidate.instructions);
      if (profiler === "perf") {
        if (pair.baseline.cycles === null || pair.candidate.cycles === null) {
          return yield* Result.fail("missing cycles under perf profiler");
        }
        baseCyc.push(pair.baseline.cycles);
        candCyc.push(pair.candidate.cycles);
      }
      baseWall.push(pair.baseline.wallSeconds);
      candWall.push(pair.candidate.wallSeconds);
      baseRss.push(pair.baseline.peakRssKib);
      candRss.push(pair.candidate.peakRssKib);
    }

    const instructions = yield* computeMetricDelta({
      baseline: baseInsn,
      candidate: candInsn,
    });
    const cycles =
      profiler === "perf"
        ? yield* computeMetricDelta({ baseline: baseCyc, candidate: candCyc })
        : null;
    const wallSeconds = yield* computeMetricDelta({
      baseline: baseWall,
      candidate: candWall,
    });
    const peakRssKib = yield* computeMetricDelta({
      baseline: baseRss,
      candidate: candRss,
    });

    return {
      pairs: pairs.length,
      profiler,
      instructions,
      cycles,
      wallSeconds,
      peakRssKib,
      stdoutMatchedAllPairs,
    };
  });

const tryPerfBinary = (candidate: string): boolean => {
  if (!isExecutableFile(candidate)) return false;
  const res = spawnSync(
    candidate,
    ["stat", "-x,", "-e", PERF_EVENTS, "--", "/bin/true"],
    { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"], timeout: 10_000 }
  );
  if (res.error || res.status !== 0) return false;
  return Result.isSuccess(parsePerfStatOutput(res.stderr));
};

const resolvePerfExecutable = (): string | undefined => {
  const override = readEnv("PERF");
  if (override !== "") {
    return tryPerfBinary(override) ? override : undefined;
  }
  const onPath = findOnPath("perf");
  if (onPath !== undefined && tryPerfBinary(onPath)) return onPath;
  const toolsRoot = "/usr/lib/linux-tools";
  if (existsSync(toolsRoot)) {
    const entries = Arr.reverse(Arr.sort(readdirSync(toolsRoot), Str.Order));
    for (const entry of entries) {
      const candidate = join(toolsRoot, entry, "perf");
      if (tryPerfBinary(candidate)) return candidate;
    }
  }
  return undefined;
};

const resolveValgrindExecutable = (): string | undefined => {
  const override = readEnv("VALGRIND");
  if (override !== "") {
    return isExecutableFile(override) ? override : undefined;
  }
  return findOnPath("valgrind");
};

const defaultProbeProfiler = (
  requested: ProfilerKind
): Result.Result<ActiveProfiler, string> => {
  if (requested === "perf") {
    return resolvePerfExecutable() !== undefined
      ? Result.succeed("perf")
      : Result.fail(
          `perf stat cannot count ${PERF_EVENTS} on this host (PMU unavailable)`
        );
  }
  if (requested === "cachegrind") {
    return resolveValgrindExecutable() !== undefined
      ? Result.succeed("cachegrind")
      : Result.fail("valgrind executable not found for cachegrind profiler");
  }
  if (resolvePerfExecutable() !== undefined) {
    return Result.succeed("perf");
  }
  if (resolveValgrindExecutable() !== undefined) {
    return Result.succeed("cachegrind");
  }
  return Result.fail(
    `neither perf stat (${PERF_EVENTS}) nor valgrind --tool=cachegrind is available`
  );
};

const PYTHON_RUSAGE_SCRIPT = [
  "import json, resource, subprocess, sys, time",
  "out_path = sys.argv[1]",
  "cmd = sys.argv[2:]",
  "t0 = time.monotonic()",
  "proc = subprocess.run(cmd)",
  "wall = time.monotonic() - t0",
  "rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss",
  "with open(out_path, 'w', encoding='utf-8') as fh:",
  "    json.dump({'wallSeconds': wall, 'peakRssKib': int(rss)}, fh)",
  "sys.exit(proc.returncode if proc.returncode >= 0 else 128 - proc.returncode)",
];

const defaultExecuteTrial = (input: {
  readonly role: DuelRole;
  readonly pairIndex: number;
  readonly binaryPath: string;
  readonly inputPath: string;
  readonly jobs: number;
  readonly profiler: ActiveProfiler;
  readonly timeoutMs: number;
  readonly extraArgs: ReadonlyArray<string>;
}): Result.Result<TrialMeasurement, string> => {
  const workDir = mkdtempSync(join(tmpdir(), "proofseam-kcheck-duel-"));
  try {
    const outFile = join(workDir, "stdout.bin");
    const errFile = join(workDir, "stderr.log");
    const profFile = join(workDir, "profiler.log");
    const timeFile = join(workDir, "time.log");
    const rusageFile = join(workDir, "rusage.json");

    const targetCmd = [
      input.binaryPath,
      "--jobs",
      String(input.jobs),
      ...input.extraArgs,
      input.inputPath,
    ];

    const hasUsrBinTime = isExecutableFile("/usr/bin/time");
    const pythonExe = findOnPath("python3");
    let rusageMode: "time" | "python";
    if (hasUsrBinTime) {
      rusageMode = "time";
    } else if (pythonExe !== undefined) {
      rusageMode = "python";
    } else {
      return Result.fail(
        "neither /usr/bin/time nor python3 (getrusage) is available to measure peak RSS"
      );
    }

    let execPath: string;
    let execArgs: ReadonlyArray<string>;
    if (input.profiler === "perf") {
      const perfBin = resolvePerfExecutable();
      if (perfBin === undefined) {
        return Result.fail("perf binary disappeared before trial execution");
      }
      if (rusageMode === "time") {
        execPath = perfBin;
        execArgs = [
          "stat",
          "-x,",
          "-e",
          PERF_EVENTS,
          "-o",
          profFile,
          "--",
          "/usr/bin/time",
          "-v",
          "-o",
          timeFile,
          "--",
          ...targetCmd,
        ];
      } else {
        execPath = pythonExe ?? "";
        execArgs = [
          "-c",
          Arr.join(PYTHON_RUSAGE_SCRIPT, "\n"),
          rusageFile,
          perfBin,
          "stat",
          "-x,",
          "-e",
          PERF_EVENTS,
          "-o",
          profFile,
          "--",
          ...targetCmd,
        ];
      }
    } else {
      const vgBin = resolveValgrindExecutable();
      if (vgBin === undefined) {
        return Result.fail(
          "valgrind binary disappeared before trial execution"
        );
      }
      const vgCmd = [
        vgBin,
        "--tool=cachegrind",
        "--cache-sim=no",
        `--cachegrind-out-file=${profFile}`,
        "--",
        ...targetCmd,
      ];
      if (rusageMode === "time") {
        execPath = "/usr/bin/time";
        execArgs = ["-v", "-o", timeFile, "--", ...vgCmd];
      } else {
        execPath = pythonExe ?? "";
        execArgs = [
          "-c",
          Arr.join(PYTHON_RUSAGE_SCRIPT, "\n"),
          rusageFile,
          ...vgCmd,
        ];
      }
    }

    const liveClock = Clock.Clock.defaultValue();
    const started = liveClock.monotonicTimeNanosUnsafe();
    const outFd = openSync(outFile, "w");
    const errFd = openSync(errFile, "w");
    let exitCode: number | null = null;
    let signal: string | null = null;
    let timedOut = false;
    try {
      const res = spawnSync(execPath, [...execArgs], {
        stdio: ["ignore", outFd, errFd],
        timeout: input.timeoutMs,
        killSignal: "SIGKILL",
      });
      if (res.error) {
        const code = (res.error as NodeJS.ErrnoException).code;
        if (code === "ETIMEDOUT") {
          timedOut = true;
        } else {
          return Result.fail(
            `failed to launch ${execPath}: ${res.error.message}`
          );
        }
      }
      exitCode = res.status;
      signal = res.signal;
    } finally {
      closeSync(outFd);
      closeSync(errFd);
    }
    const elapsedSeconds =
      Number(liveClock.monotonicTimeNanosUnsafe() - started) / 1e9;

    const stdoutBuf = readFileSync(outFile);
    const stdoutSha256 = sha256Bytes(stdoutBuf);
    const stdoutBytes = stdoutBuf.length;

    if (timedOut || signal !== null || exitCode !== 0) {
      return Result.succeed({
        role: input.role,
        pairIndex: input.pairIndex,
        profiler: input.profiler,
        exitCode,
        signal,
        timedOut,
        instructions: 0,
        cycles: input.profiler === "perf" ? 0 : null,
        wallSeconds: elapsedSeconds,
        peakRssKib: 0,
        stdoutSha256,
        stdoutBytes,
      });
    }

    const profText = readUtf8File(profFile);
    if (Result.isFailure(profText)) return Result.fail(profText.failure);

    const counters: Result.Result<
      { readonly instructions: number; readonly cycles: number | null },
      string
    > =
      input.profiler === "perf"
        ? parsePerfStatOutput(profText.success)
        : parseCachegrindOutput(profText.success);
    if (Result.isFailure(counters)) return Result.fail(counters.failure);

    const rusage =
      rusageMode === "time"
        ? Result.flatMap(readUtf8File(timeFile), parseTimeVerboseOutput)
        : Result.flatMap(readUtf8File(rusageFile), parseRusageOutput);
    if (Result.isFailure(rusage)) return Result.fail(rusage.failure);

    return Result.succeed({
      role: input.role,
      pairIndex: input.pairIndex,
      profiler: input.profiler,
      exitCode,
      signal,
      timedOut,
      instructions: counters.success.instructions,
      cycles: counters.success.cycles,
      wallSeconds: rusage.success.wallSeconds,
      peakRssKib: rusage.success.peakRssKib,
      stdoutSha256,
      stdoutBytes,
    });
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
};

export const runDuel = (input: {
  readonly options: DuelOptions;
  readonly deps?: DuelRunnerDeps;
}): Effect.Effect<DuelSummary, string> =>
  Effect.suspend(() => {
    const { options } = input;
    const deps = input.deps ?? {};
    const result = Result.gen(function* () {
      const bins = yield* validateDuelBinaries({
        baselinePath: options.baselinePath,
        candidatePath: options.candidatePath,
      });
      yield* rejectPathTraversal(options.inputPath);
      const inputSizeBytes = yield* Result.try({
        try: () => {
          const st = statSync(options.inputPath);
          if (!st.isFile() || st.size <= 0) return -1;
          return st.size;
        },
        catch: () =>
          `input file is missing, unreadable, or empty: ${options.inputPath}`,
      });
      if (inputSizeBytes <= 0) {
        return yield* Result.fail(
          `input file is missing, unreadable, or empty: ${options.inputPath}`
        );
      }

      const readMeminfo =
        deps.readMeminfo ?? (() => readUtf8File("/proc/meminfo"));
      let availableMemMib = options.minAvailableMemMib;
      if (options.minAvailableMemMib > 0) {
        const memText = yield* readMeminfo();
        const memKib = yield* parseMemAvailableKib(memText);
        availableMemMib = memKib / 1024;
      }

      yield* checkDuelSafetyPolicy({
        concurrency: options.concurrency,
        inputSizeBytes,
        largeInputThresholdBytes: options.largeInputThresholdBytes,
        availableMemMib,
        minAvailableMemMib: options.minAvailableMemMib,
      });

      const probeProfiler = deps.probeProfiler ?? defaultProbeProfiler;
      const profiler = yield* probeProfiler(options.profiler);
      const schedule = yield* buildInterleavedSchedule(options.pairs);
      const executeTrial = deps.executeTrial ?? defaultExecuteTrial;

      const pairResults: Array<DuelPairMeasurement> = [];
      for (let pairIndex = 0; pairIndex < schedule.length; pairIndex += 1) {
        const order = schedule[pairIndex];
        if (order === undefined) {
          return yield* Result.fail("missing schedule pair entry");
        }
        let baselineTrial: TrialMeasurement | undefined;
        let candidateTrial: TrialMeasurement | undefined;
        for (const role of order) {
          const binaryPath =
            role === "baseline"
              ? bins.baselineRealPath
              : bins.candidateRealPath;
          const rawTrial = yield* executeTrial({
            role,
            pairIndex,
            binaryPath,
            inputPath: options.inputPath,
            jobs: options.jobs,
            profiler,
            timeoutMs: options.timeoutMs,
            extraArgs: options.extraArgs,
          });
          const validTrial = yield* validateTrialMeasurement({
            trial: rawTrial,
          });
          if (role === "baseline") {
            baselineTrial = validTrial;
          } else {
            candidateTrial = validTrial;
          }
        }
        if (baselineTrial === undefined || candidateTrial === undefined) {
          return yield* Result.fail(
            `incomplete duel pair ${String(pairIndex)}`
          );
        }
        pairResults.push({
          pairIndex,
          order,
          baseline: baselineTrial,
          candidate: candidateTrial,
        });
      }

      const summary = yield* summarizeDuelPairs(pairResults);
      if (!summary.stdoutMatchedAllPairs) {
        return yield* Result.fail(
          "baseline and candidate produced different stdout digests across duel pairs"
        );
      }
      return summary;
    });
    return Effect.fromResult(result);
  });

export const parseMutationManifest = (
  rawJson: string
): Result.Result<MutationManifest, string> =>
  Result.gen(function* () {
    const parsed = yield* Result.mapError(
      parseStrictJson(rawJson),
      ({ message }) => `invalid mutation manifest JSON: ${message}`
    );
    const manifest = yield* Result.mapError(
      decodeMutationManifest(parsed),
      ({ message }) => `invalid mutation manifest schema: ${message}`
    );
    const seenIds = new Set<string>();
    for (const entry of manifest.mutations) {
      if (!validEquivalence(entry))
        return yield* Result.fail("invalid equivalent mutation");
      if (seenIds.has(entry.id)) {
        return yield* Result.fail(`duplicate mutation id: ${entry.id}`);
      }
      seenIds.add(entry.id);
      yield* validateSafeRelativePath(entry.file);
      if (entry.find === entry.replace) {
        return yield* Result.fail(
          `no-op mutation ${entry.id}: find and replace are identical`
        );
      }
    }
    return manifest;
  });

export const applyExactSingleMatch = (input: {
  readonly source: string;
  readonly find: string;
  readonly replace: string;
}): Result.Result<string, string> => {
  const { source, find, replace } = input;
  if (find === "") {
    return Result.fail("mutation find pattern must be non-empty");
  }
  if (find === replace) {
    return Result.fail("mutation find and replace must differ");
  }
  const firstOpt = Str.indexOf(find)(source);
  if (Option.isNone(firstOpt)) {
    return Result.fail("mutation find pattern matched 0 times");
  }
  const first = firstOpt.value;
  const rest = Str.slice(first + 1)(source);
  if (Option.isSome(Str.indexOf(find)(rest))) {
    return Result.fail("mutation find pattern matched more than once");
  }
  return Result.succeed(
    `${Str.slice(0, first)(source)}${replace}${Str.slice(first + find.length)(source)}`
  );
};

export const restoreExactSingleMatch = (input: {
  readonly mutated: string;
  readonly find: string;
  readonly replace: string;
  readonly original: string;
}): Result.Result<string, string> => {
  const { mutated, find, replace, original } = input;
  const expectedMutated = applyExactSingleMatch({
    source: original,
    find,
    replace,
  });
  if (Result.isFailure(expectedMutated)) {
    return expectedMutated;
  }
  if (mutated !== expectedMutated.success) {
    return Result.fail(
      "mutated source does not match expected single-match transformation"
    );
  }
  return Result.succeed(original);
};

const sourceDigest = (root: string, destination?: string): string => {
  const hash = createHash("sha256");
  const visit = (relative: string): void => {
    const dir = join(root, relative);
    const entries = Arr.sort(readdirSync(dir), Str.Order);
    for (const name of entries) {
      if (name === ".git" || name === "node_modules") continue;
      const path = join(relative, name);
      const file = join(root, path);
      const st = lstatSync(file);
      hash
        .update(path)
        .update("\0")
        .update(String(st.mode & 0o7777))
        .update("\0");
      if (st.isDirectory()) {
        hash.update("D");
        if (destination !== undefined) mkdirSync(join(destination, path));
        visit(path);
      } else if (st.isFile()) {
        const bytes = readFileSync(file);
        hash.update(`F${String(bytes.length)}:`).update(bytes);
        if (destination !== undefined)
          writeFileSync(join(destination, path), bytes, {
            flag: "wx",
            mode: st.mode & 0o777,
          });
      } else {
        throw new Error("unsupported source file");
      }
    }
  };
  visit("");
  return hash.digest("hex");
};

const encodeEvidence = S.encodeSync(S.fromJsonString(S.Unknown));
type Cancellation = { aborted: boolean; stop: () => void };
type CheckInput = Parameters<NonNullable<MutateRunnerDeps["runCheck"]>>[0];

export const installCheckStop = ({
  cancellation,
  stop,
  timedOut,
}: {
  readonly cancellation: Cancellation;
  readonly stop: () => void;
  readonly timedOut: boolean;
}): void => {
  cancellation.stop = stop;
  if (timedOut || cancellation.aborted) stop();
};

const defaultRunMutateCheck = (
  input: CheckInput,
  cancellation: Cancellation
): Effect.Effect<MutateCheckRun, string> =>
  Effect.gen(function* () {
    let timedOut = false;
    yield* Effect.forkScoped(
      Effect.map(Effect.sleep(input.timeoutMs), () => {
        timedOut = true;
        cancellation.stop();
      })
    );
    const child = yield* Effect.try({
      try: () =>
        spawn(input.checkCmd, [...input.checkArgs], {
          cwd: input.cwd,
          detached: true,
          stdio: ["ignore", "ignore", "ignore", "pipe"],
        }),
      catch: () => "cannot launch check",
    });
    return yield* Effect.callback<MutateCheckRun, string>((resume) => {
      const evidence: Array<Buffer> = [];
      let size = 0;
      let failed = false;
      const stop = () => {
        if (child.pid !== undefined && child.pid > 0) {
          try {
            process.kill(-child.pid, "SIGKILL");
          } catch {
            if (child.exitCode === null && child.signalCode === null)
              child.kill("SIGKILL");
          }
        }
      };
      installCheckStop({ cancellation, stop, timedOut });
      const channel = child.stdio[3];
      let ended = false;
      let status: MutateCheckRun | undefined;
      const complete = () => {
        if (status === undefined || !ended) return;
        const completed = status;
        cancellation.stop = () => undefined;
        if (
          failed ||
          cancellation.aborted ||
          timedOut ||
          status.signal !== null ||
          status.exitCode === null
        ) {
          resume(
            Effect.fail("check failed to run, timed out or was interrupted")
          );
          return;
        }
        resume(
          Effect.map(
            Effect.fromResult(decodeUtf8Strict(Buffer.concat(evidence))),
            (value) => ({ ...completed, evidence: value })
          )
        );
      };
      if (channel) {
        channel.on("data", (chunk: Buffer) => {
          size += chunk.length;
          if (size > 8192) {
            failed = true;
            stop();
          } else evidence.push(chunk);
        });
        channel.once("error", () => {
          failed = true;
          stop();
          ended = true;
          complete();
        });
        channel.once("end", () => {
          ended = true;
          complete();
        });
      }
      child.once("error", () => {
        failed = true;
        ended = true;
        status = { exitCode: null, signal: null, timedOut: false };
        complete();
      });
      child.once("exit", (exitCode, childSignal) => {
        stop();
        status = { exitCode, signal: childSignal, timedOut };
        complete();
      });
    });
  }).pipe(Effect.scoped, Effect.uninterruptible);

type ReplayInput = { readonly deps?: MutateRunnerDeps } & (
  | { readonly options: MutateOptions; readonly projected?: never }
  | {
      readonly options: Omit<MutateOptions, "manifestPath">;
      readonly projected: MutationManifest;
    }
);

export const runMutationReplay = (
  input: ReplayInput
): Effect.Effect<MutationReplayReport, string> =>
  Effect.gen(function* () {
    const { options } = input;
    const deps = input.deps ?? {};
    const precheck = yield* Effect.fromResult(
      Result.gen(function* () {
        yield* rejectPathTraversal(options.sourceRoot);
        yield* Result.mapError(
          rejectPathTraversal(options.checkCmd),
          () => "invalid --check-cmd path"
        );
        const manifest =
          input.projected ??
          (yield* parseMutationManifest(
            yield* readUtf8File(
              yield* rejectPathTraversal(input.options.manifestPath)
            )
          ));
        const sourceReal = yield* Result.try({
          try: () => {
            const st = statSync(options.sourceRoot);
            if (!st.isDirectory()) return "";
            return realpathSync(options.sourceRoot);
          },
          catch: () =>
            `source root directory does not exist: ${options.sourceRoot}`,
        });
        if (sourceReal === "") {
          return yield* Result.fail(
            `source root directory does not exist: ${options.sourceRoot}`
          );
        }
        for (const entry of manifest.mutations) {
          const targetPath = yield* resolvePathWithinRoot({
            rootDir: sourceReal,
            relPath: entry.file,
          });
          const text = yield* readUtf8File(targetPath);
          const applied = applyExactSingleMatch({
            source: text,
            find: entry.find,
            replace: entry.replace,
          });
          if (Result.isFailure(applied)) {
            return yield* Result.fail(
              `mutation ${entry.id} (${entry.file}): ${applied.failure}`
            );
          }
        }
        return { manifest, sourceReal };
      })
    );

    const { sourceReal, manifest } = precheck;

    const cancellation: Cancellation = {
      aborted: false,
      stop: () => undefined,
    };
    const interrupt = () => {
      cancellation.aborted = true;
      cancellation.stop();
    };
    const snapshot = () =>
      Effect.try({
        try: () => sourceDigest(sourceReal),
        catch: () => "cannot compare source bytes",
      });
    const run = (initial: string, entry?: MutationEntry) =>
      Effect.acquireUseRelease(
        Effect.try({
          try: () => mkdtempSync(join(tmpdir(), "proofseam-kcheck-mut-")),
          catch: () => "cannot create workspace",
        }),
        (cwd) =>
          Effect.gen(function* () {
            yield* Effect.try({
              try: () => {
                if (
                  Str.startsWith(sourceReal + sep)(realpathSync(cwd)) ||
                  sourceDigest(sourceReal, cwd) !== initial
                )
                  throw new Error("source changed");
              },
              catch: () => "cannot copy source or source bytes changed",
            });
            if (entry !== undefined) {
              const target = yield* Effect.fromResult(
                resolvePathWithinRoot({ rootDir: cwd, relPath: entry.file })
              );
              const source = yield* Effect.fromResult(readUtf8File(target));
              const edited = yield* Effect.fromResult(
                applyExactSingleMatch({
                  source,
                  find: entry.find,
                  replace: entry.replace,
                })
              );
              yield* Effect.try({
                try: () => writeFileSync(target, edited),
                catch: () => "cannot edit workspace",
              });
            }
            const ctx = {
              cwd,
              checkCmd: options.checkCmd,
              checkArgs: options.checkArgs,
              timeoutMs: options.timeoutMs,
              mutationId: entry?.id ?? "",
            };
            if (cancellation.aborted) return yield* Effect.fail("interrupted");
            const verdict = yield* Effect.result(
              deps.runCheck === undefined
                ? defaultRunMutateCheck(ctx, cancellation)
                : Effect.fromResult(deps.runCheck(ctx))
            );
            const restoredExact = (yield* snapshot()) === initial;
            if (!restoredExact)
              return yield* Effect.fail("source bytes changed");
            const check = yield* Effect.fromResult(verdict);
            if (
              check.timedOut ||
              check.signal !== null ||
              check.exitCode === null
            )
              return yield* Effect.fail("check interrupted");
            if (check.exitCode === 0) {
              if (check.evidence)
                return yield* Effect.fail("unexpected success evidence");
            } else {
              if (entry === undefined)
                return yield* Effect.fail("baseline failed");

              if (
                check.exitCode !== 1 ||
                check.evidence !==
                  encodeEvidence([entry.ladder, entry.oracle]) + "\n"
              )
                return yield* Effect.fail("unrecognized check failure");
            }
            return { ...check, restoredExact };
          }),
        (cwd) =>
          Effect.sync(() => rmSync(cwd, { recursive: true, force: true }))
      );
    return yield* Effect.acquireUseRelease(
      Effect.sync(() => {
        process.on("SIGINT", interrupt);
        process.on("SIGTERM", interrupt);
      }),
      () =>
        Effect.gen(function* () {
          const initial = yield* snapshot();
          yield* run(initial);
          const labels = equivalenceSummary(manifest.mutations);
          const results: Array<MutationResult> = [];
          let killed = 0;
          let mismatchedExpected = 0;
          for (const entry of manifest.mutations) {
            const check = yield* run(initial, entry);
            const actualOutcome = check.exitCode === 0 ? "survived" : "killed";
            const expectedOutcome =
              entry.label === "equivalent-mutant"
                ? "survived"
                : entry.expectedOutcome;
            const matchesExpected = actualOutcome === expectedOutcome;
            if (!matchesExpected) mismatchedExpected += 1;
            if (entry.label === undefined && actualOutcome === "killed")
              killed += 1;
            results.push({
              id: entry.id,
              file: entry.file,
              expectedOutcome,
              actualOutcome,
              matchesExpected,
              exitCode: check.exitCode,
              signal: check.signal,
              timedOut: check.timedOut,
              restoredExact: check.restoredExact,
            });
          }
          return {
            sourceUnchanged: Arr.every(results, (r) => r.restoredExact),
            total: results.length,
            killed,
            ...labels,
            survived: results.length - labels.equivalent - killed,
            timedOut: 0,
            mismatchedExpected,
            ok: mismatchedExpected === 0,
            results,
          };
        }),
      () =>
        Effect.sync(() => {
          process.off("SIGINT", interrupt);
          process.off("SIGTERM", interrupt);
        })
    );
  });

const formatSignedPct = (pct: number): string =>
  `${pct >= 0 ? "+" : ""}${pct.toFixed(2)}%`;

export const formatDuelSummary = (summary: DuelSummary): string => {
  const lines: Array<string> = [
    `profiler=${summary.profiler} pairs=${String(summary.pairs)} stdout_match=${String(summary.stdoutMatchedAllPairs)}`,
    `instructions: baseline=${String(summary.instructions.baselineMedian)} candidate=${String(summary.instructions.candidateMedian)} delta=${String(summary.instructions.deltaMedian)} (${formatSignedPct(summary.instructions.pctChange)})`,
  ];
  if (summary.cycles !== null) {
    lines.push(
      `cycles: baseline=${String(summary.cycles.baselineMedian)} candidate=${String(summary.cycles.candidateMedian)} delta=${String(summary.cycles.deltaMedian)} (${formatSignedPct(summary.cycles.pctChange)})`
    );
  }
  lines.push(
    `wall_seconds: baseline=${summary.wallSeconds.baselineMedian.toFixed(3)} candidate=${summary.wallSeconds.candidateMedian.toFixed(3)} delta=${summary.wallSeconds.deltaMedian.toFixed(3)} (${formatSignedPct(summary.wallSeconds.pctChange)})`,
    `peak_rss_kib: baseline=${String(summary.peakRssKib.baselineMedian)} candidate=${String(summary.peakRssKib.candidateMedian)} delta=${String(summary.peakRssKib.deltaMedian)} (${formatSignedPct(summary.peakRssKib.pctChange)})`
  );
  return `${Arr.join(lines, "\n")}\n`;
};

export const formatMutationReport = (report: MutationReplayReport): string => {
  const lines: Array<string> = [
    `total=${String(report.total)} killed=${String(report.killed)} survived=${String(report.survived)} source_unchanged=${String(report.sourceUnchanged)} timed_out=${String(report.timedOut)} mismatched=${String(report.mismatchedExpected)} ok=${String(report.ok)}`,
  ];
  lines.push(formatEquivalence(report));
  for (const r of report.results) {
    lines.push(
      `${r.id}\t${r.file}\texpected=${r.expectedOutcome}\tactual=${r.actualOutcome}\tmatch=${String(r.matchesExpected)}\ttimed_out=${String(r.timedOut)}`
    );
  }
  return `${Arr.join(lines, "\n")}\n`;
};

export const runBenchCli = (input: {
  readonly argv: ReadonlyArray<string>;
  readonly deps?: {
    readonly duel?: DuelRunnerDeps;
    readonly mutate?: MutateRunnerDeps;
  };
}): Effect.Effect<{
  readonly exitCode: number;
  readonly stdout: string;
  readonly stderr: string;
}> =>
  Effect.gen(function* () {
    const parsed = parseBenchArgs(input.argv);
    if (Result.isFailure(parsed)) {
      return {
        exitCode: 2,
        stdout: "",
        stderr: `error: ${parsed.failure}\n`,
      };
    }
    const command = parsed.success;
    if (command.mode === "duel") {
      const duelArgs =
        input.deps?.duel === undefined
          ? { options: command }
          : { options: command, deps: input.deps.duel };
      const outcome = yield* Effect.result(runDuel(duelArgs));
      if (Result.isFailure(outcome)) {
        return {
          exitCode: 1,
          stdout: "",
          stderr: `error: ${outcome.failure}\n`,
        };
      }
      const stdout = command.json
        ? `${encodeJsonPretty(outcome.success)}\n`
        : formatDuelSummary(outcome.success);
      return { exitCode: 0, stdout, stderr: "" };
    }
    const mutateArgs =
      input.deps?.mutate === undefined
        ? { options: command }
        : { options: command, deps: input.deps.mutate };
    const outcome = yield* Effect.result(runMutationReplay(mutateArgs));
    if (Result.isFailure(outcome)) {
      return {
        exitCode: 1,
        stdout: "",
        stderr: `error: ${outcome.failure}\n`,
      };
    }
    const stdout = command.json
      ? `${encodeJsonPretty(outcome.success)}\n`
      : formatMutationReport(outcome.success);
    return {
      exitCode: outcome.success.ok ? 0 : 1,
      stdout,
      stderr: "",
    };
  });

const isMain = (): boolean => {
  const argv1 = process.argv[1];
  if (argv1 === undefined || argv1 === "") return false;
  try {
    return (
      realpathSync(resolve(argv1)) ===
      realpathSync(fileURLToPath(import.meta.url))
    );
  } catch {
    return false;
  }
};

if (isMain()) {
  const outcome = await Effect.runPromise(
    runBenchCli({ argv: process.argv.slice(2) })
  );
  if (outcome.stdout !== "") process.stdout.write(outcome.stdout);
  if (outcome.stderr !== "") process.stderr.write(outcome.stderr);
  process.exitCode = outcome.exitCode;
}
