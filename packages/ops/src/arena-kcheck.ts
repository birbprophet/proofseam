import { spawn, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  accessSync,
  closeSync,
  constants,
  createReadStream,
  existsSync,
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
import { cpus, homedir, tmpdir } from "node:os";
import { basename, delimiter, join, relative, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Clock from "effect/Clock";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

const root = fileURLToPath(new URL("../../../", import.meta.url));
const hostPattern = /^[A-Za-z0-9._-]+$/u;
const positiveIntPattern = /^[1-9][0-9]*$/u;
const unsignedIntPattern = /^[0-9]+$/u;
const sha256Pattern = /^[0-9a-f]{64}$/u;
const events = "instructions:u,cycles:u,cache-misses:u,branch-misses:u";

export const PINNED_ARENA_TARBALL = "lean-arena-tests.tar.gz";
export const PINNED_ARENA_TARBALL_SHA256 =
  "26b3ad136c91ced5d82ffad50f8d6068c328ece7f0ec580f7de7f1ed0158b824";
export const PINNED_ARENA_COUNTS = {
  total: 492,
  good: 258,
  bad: 234,
} as const;
const DEFAULT_ROUND_NAME = "round-2026-12";
const DEFAULT_TIMEOUT_MS = 120_000;
const profileWarningPattern =
  /warning:.*profile|profile.*mismatch|no profile data|corrupt|invalid profile/iu;

type TargetCpu = "portable" | "x86-64-v3" | "native";
type RunLabel = "ref" | "cand";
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

interface MeasurementSample {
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

interface ParityCaseResult {
  readonly path: string;
  readonly expected: ParityExpected;
  readonly outcome: ParityOutcome;
  readonly exitCode: number | null;
  readonly stdoutSha256: string;
  readonly stderrTail: string;
  readonly durationMs: number;
}

interface ParityCaseDiff {
  readonly path: string;
  readonly expected: ParityExpected;
  readonly kind: Exclude<ParityDiffKind, "match">;
  readonly refOutcome: ParityOutcome;
  readonly refExitCode: number | null;
  readonly candOutcome: ParityOutcome;
  readonly candExitCode: number | null;
}

interface ParityCorpusSpec {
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

const defaultTargetCpu: TargetCpu = "native";

const targetCpuFlags: Record<TargetCpu, string> = {
  portable: "",
  "x86-64-v3": "-C target-cpu=x86-64-v3",
  native: "-C target-cpu=native",
};

const readEnv = (key: string, fallback = ""): string =>
  Effect.runSync(Config.String(key).pipe(Config.withDefault(fallback)));

const fail = (message: string, code = 1): never => {
  process.stderr.write(`error: ${message}\n`);
  process.exit(code);
};

const isExecutable = (filePath: string): boolean => {
  try {
    accessSync(filePath, constants.X_OK);
    return statSync(filePath).isFile();
  } catch {
    return false;
  }
};

const isReadableNonEmptyFile = (filePath: string): boolean => {
  try {
    accessSync(filePath, constants.R_OK);
    const info = statSync(filePath);
    return info.isFile() && info.size > 0;
  } catch {
    return false;
  }
};

const isReadableFile = (filePath: string): boolean => {
  try {
    accessSync(filePath, constants.R_OK);
    return statSync(filePath).isFile();
  } catch {
    return false;
  }
};

const isReadableDir = (dirPath: string): boolean => {
  try {
    accessSync(dirPath, constants.R_OK | constants.X_OK);
    return statSync(dirPath).isDirectory();
  } catch {
    return false;
  }
};

const findOnPath = (binary: string): string | undefined => {
  const pathEnv = readEnv("PATH");
  for (const dir of Str.split(delimiter)(pathEnv)) {
    if (dir === "") continue;
    const candidate = join(dir, binary);
    if (isExecutable(candidate)) return candidate;
  }
  return undefined;
};

class HashError extends Schema.TaggedError<
  HashError,
  { readonly brand: unique symbol }
>()("HashError", {
  cause: Schema.Unknown,
}) {}

class CorpusError extends Schema.TaggedError<
  CorpusError,
  { readonly brand: unique symbol }
>()("CorpusError", {
  message: Schema.String,
}) {}

const sha256File = (filePath: string): Promise<string> =>
  Effect.runPromise(
    Effect.callback<string, HashError>((resume) => {
      const hash = createHash("sha256");
      const stream = createReadStream(filePath);
      stream.on("data", (chunk) => {
        hash.update(chunk);
      });
      stream.on("error", (cause) => {
        resume(Effect.fail(HashError.make({ cause })));
      });
      stream.on("end", () => {
        resume(Effect.succeed(hash.digest("hex")));
      });
    })
  );

const sha256Text = (content: string): string =>
  createHash("sha256").update(content, "utf8").digest("hex");

const filesEqual = (left: string, right: string): boolean => {
  const leftSize = statSync(left).size;
  const rightSize = statSync(right).size;
  if (leftSize !== rightSize) return false;
  const leftBuf = readFileSync(left);
  const rightBuf = readFileSync(right);
  return leftBuf.equals(rightBuf);
};

const encodeJsonPretty = Schema.encodeSync(
  Schema.fromJsonString(Schema.Unknown, { space: 2 })
);

export const resolveBuildPaths = (options: {
  readonly repoFlag: string;
  readonly outDirFlag: string;
  readonly defaultRoot?: string;
}): {
  readonly repoDir: string;
  readonly rustDir: string;
  readonly outDir: string;
} => {
  const baseRoot = options.defaultRoot ?? root;
  const repoDir = resolve(
    options.repoFlag === "" ? baseRoot : options.repoFlag
  );
  const rustDir = join(repoDir, "rust");
  const outDir =
    options.outDirFlag === ""
      ? join(rustDir, "target", "arena")
      : resolve(options.outDirFlag);
  return { repoDir, rustDir, outDir };
};

export const buildPairSchedule = (
  pairs: number
): ReadonlyArray<readonly [RunLabel, RunLabel]> => {
  const schedule: Array<readonly [RunLabel, RunLabel]> = [];
  for (let i = 0; i < pairs; i += 1) {
    schedule.push(i % 2 === 0 ? ["ref", "cand"] : ["cand", "ref"]);
  }
  return schedule;
};

export const computeStats = (values: ReadonlyArray<number>): MetricStats => {
  if (values.length === 0) {
    return { min: 0, max: 0, median: 0, spread: 0 };
  }
  const sorted = Arr.sort(
    values,
    Order.make((a: number, b: number) => {
      if (a < b) return -1;
      if (a > b) return 1;
      return 0;
    })
  );
  const min = sorted[0] ?? 0;
  const max = sorted[sorted.length - 1] ?? 0;
  const mid = Math.floor(sorted.length / 2);
  const median =
    sorted.length % 2 === 1
      ? (sorted[mid] ?? 0)
      : ((sorted[mid - 1] ?? 0) + (sorted[mid] ?? 0)) / 2;
  return { min, max, median, spread: max - min };
};

export const computePairedComparison = (
  samples: ReadonlyArray<PairSample>
): PairComparisonSummary => {
  const refStats = computeStats(Arr.map(samples, (s) => s.ref));
  const candStats = computeStats(Arr.map(samples, (s) => s.cand));
  const deltaStats = computeStats(Arr.map(samples, (s) => s.cand - s.ref));
  const pctMedian =
    refStats.median === 0
      ? 0
      : ((candStats.median - refStats.median) / refStats.median) * 100;
  return { ref: refStats, cand: candStats, delta: deltaStats, pctMedian };
};

export const countProfileWarnings = (stderr: string): number =>
  Arr.filter(Str.split("\n")(stderr), (line) =>
    profileWarningPattern.test(line)
  ).length;

export const parseSha256Sums = (
  content: string
): ReadonlyMap<string, string> => {
  const map = new Map<string, string>();
  for (const rawLine of Str.split("\n")(content)) {
    const line = Str.trim(rawLine);
    if (line === "") continue;
    const match = /^([0-9a-fA-F]{64})\s+\*?(.+)$/u.exec(line);
    if (match === null) continue;
    const digest = Str.toLowerCase(match[1] ?? "");
    const fileName = Str.trim(match[2] ?? "");
    if (sha256Pattern.test(digest) && fileName !== "") {
      map.set(fileName, digest);
    }
  }
  return map;
};

export const classifyParityExit = (options: {
  readonly exitCode: number | null;
  readonly timedOut: boolean;
}): ParityOutcome => {
  if (options.timedOut) return "timeout";
  if (options.exitCode === null) return "signal";
  if (options.exitCode === 0) return "accept";
  if (options.exitCode === 1) return "reject";
  if (options.exitCode === 2) return "io";
  if (options.exitCode === 3) return "policy";
  return "error";
};

export const diffParityCase = (options: {
  readonly expected: ParityExpected;
  readonly refResult: ParityCaseOutcome;
  readonly candResult: ParityCaseOutcome;
}): ParityDiffKind => {
  const { expected, refResult, candResult } = options;
  if (expected === "reject" && candResult.outcome === "accept") {
    return "wrong_accept";
  }
  if (refResult.outcome === candResult.outcome) {
    if (
      candResult.outcome === "accept" &&
      refResult.stdoutSha256 !== candResult.stdoutSha256
    ) {
      return "accept_stdout_mismatch";
    }
    if (refResult.exitCode !== candResult.exitCode) {
      return "other_diff";
    }
    return "match";
  }
  if (expected === "accept") {
    if (refResult.outcome !== "accept" && candResult.outcome === "accept") {
      return "gain";
    }
    if (refResult.outcome === "accept" && candResult.outcome !== "accept") {
      return "regression";
    }
    return "other_diff";
  }
  if (refResult.outcome !== "reject" && candResult.outcome === "reject") {
    return "gain";
  }
  if (refResult.outcome === "reject" && candResult.outcome !== "reject") {
    return "regression";
  }
  return "other_diff";
};

export const evaluateParityVerdict = (options: {
  readonly wrongAccepts: ReadonlyArray<string>;
  readonly diffs: ReadonlyArray<{
    readonly kind: Exclude<ParityDiffKind, "match">;
  }>;
  readonly failOnDiff: boolean;
}): { readonly ok: boolean; readonly reasons: ReadonlyArray<string> } => {
  const { wrongAccepts, diffs, failOnDiff } = options;
  const reasons: Array<string> = [];
  if (wrongAccepts.length > 0) {
    reasons.push(`wrong_accepts=${String(wrongAccepts.length)}`);
  }
  const regressions = Arr.filter(diffs, (d) => d.kind === "regression").length;
  if (regressions > 0) reasons.push(`regressions=${String(regressions)}`);
  const stdoutMismatches = Arr.filter(
    diffs,
    (d) => d.kind === "accept_stdout_mismatch"
  ).length;
  if (stdoutMismatches > 0) {
    reasons.push(`accept_stdout_mismatches=${String(stdoutMismatches)}`);
  }
  const otherDiffs = Arr.filter(diffs, (d) => d.kind === "other_diff").length;
  if (otherDiffs > 0) reasons.push(`other_diffs=${String(otherDiffs)}`);
  const gains = Arr.filter(diffs, (d) => d.kind === "gain").length;
  if (failOnDiff && gains > 0) reasons.push(`gains=${String(gains)}`);
  return { ok: reasons.length === 0, reasons };
};

const parseTargetCpu = (raw: string): TargetCpu => {
  if (raw === "portable" || raw === "x86-64-v3" || raw === "native") return raw;
  return fail(
    `invalid --target-cpu value: ${raw} (expected portable, x86-64-v3, or native)`,
    2
  );
};

const requireValue = (
  args: ReadonlyArray<string>,
  index: number,
  flag: string
): string => {
  const value = args[index + 1];
  if (value === undefined || value === "")
    return fail(`${flag} requires a value`, 2);
  return value;
};

const readHostFromArena = (arenaDir: string): string => {
  const hostFile = join(arenaDir, "host");
  if (!isReadableNonEmptyFile(hostFile))
    return fail(`missing arena host file: ${hostFile}`);
  const host = Str.trim(
    Option.getOrElse(
      Arr.head(Str.split("\n")(readFileSync(hostFile, "utf8"))),
      () => ""
    )
  );
  if (host === "" || !hostPattern.test(host))
    return fail(`invalid arena host value in ${hostFile}`);
  return host;
};

const capture = (
  cmd: string,
  args: ReadonlyArray<string>,
  cwd = root,
  env?: NodeJS.ProcessEnv
): {
  readonly status: number;
  readonly stdout: string;
  readonly stderr: string;
} => {
  const res = spawnSync(cmd, [...args], {
    cwd,
    env: env ?? process.env,
    encoding: "utf8",
    stdio: ["ignore", "pipe", "pipe"],
    maxBuffer: 64 * 1024 * 1024,
  });
  if (res.error) return fail(`failed to execute ${cmd}: ${res.error.message}`);
  return {
    status: res.status ?? 1,
    stdout: res.stdout,
    stderr: res.stderr,
  };
};

const buildUsage = (): string =>
  "usage: arena-kcheck build [--repo <dir>] [--out-dir <dir>] [--init <path>] [--std <path>] [--target-cpu <portable|x86-64-v3|native>] [--parallel-train|--serial-train] [--allow-axiom <name>]... [--strict-axioms] [init.ndjson] [std.ndjson]\n";

const runUsage = (): string =>
  "usage: arena-kcheck run [--repo <dir>] [--out-dir <dir>] [--] [kcheck-args...]\n";

const measureUsage = (): string =>
  "usage: arena-kcheck measure [--bin <path>] [--ref <path>] [--repo <dir>] [--out-dir <dir>] [--cache-dir <dir>] [--corpuses <init,std,mathlib>] [--input <name>=<path>]... [--jobs <1,8>] [--runs <n>] [--pairs <n>] [--allow-axiom <name>]... [--strict-axioms] [--parse-only] [--extra-arg <arg>]...\n";

const compareUsage = (): string =>
  "usage: arena-kcheck compare --ref <path> [--bin <path>] [--repo <dir>] [--out-dir <dir>] [--pairs <n>] [--cache-dir <dir>] [--corpuses <init,std,mathlib>] [--input <name>=<path>]... [--jobs <1,8>] [--allow-axiom <name>]... [--strict-axioms] [--parse-only] [--extra-arg <arg>]...\n";

const parityUsage = (): string =>
  "usage: arena-kcheck parity [--bin <path>] [--ref <path>] [--repo <dir>] [--out-dir <dir>] [--cache-dir <dir>] [--corpus-dir <dir>] [--round-dir <dir>] [--round-archive <path>] [--require-round] [--jobs <n>] [--concurrency <n>] [--timeout-ms <n>] [--allow-axiom <name>]... [--strict-axioms] [--max-steps <n>] [--max-depth <n>] [--max-nodes <n>] [--parse-only] [--extra-arg <arg>]... [--json <path>] [--fail-on-diff] [--dry-run]\n";

const diffUsage = (): string =>
  "usage: arena-kcheck diff --ref <path> [--bin <path>] [--repo <dir>] [--out-dir <dir>] [--cache-dir <dir>] [--corpuses <init,std,mathlib>] [--corpus <name|path>] [--input <name>=<path>]... [--period <n>] [--event <perf-event>] [--top <n>] [--jobs <n>] [--allow-axiom <name>]... [--strict-axioms] [--parse-only] [--extra-arg <arg>]... [--] [kcheck-args...]\n";

const limitsUsage = (): string =>
  "usage: arena-kcheck limits --ref <path> [--bin <path>] [--repo <dir>] [--out-dir <dir>] [--cache-dir <dir>] [--corpus <arena|round-2026-12|all|path>] [--corpus-dir <dir>] [--round-dir <dir>] [--round-archive <path>] [--files <path>...] [--sample <n>] [--flags <steps,depth,nodes>] [--max-cap <n>] [--timeout-ms <n>] [--file-timeout-ms <n>] [--jobs <1,64>] [--allow-axiom <name>]... [--strict-axioms] [--extra-arg <arg>]... [--fail-on-regression|--no-fail-on-regression]\n";

const resolveProfdata = (
  host: string,
  expectedLlvm: string,
  cwd: string
): {
  readonly path: string;
  readonly version: string;
} => {
  const override = readEnv("LLVM_PROFDATA");
  let candidate: string | undefined;
  if (override !== "") {
    if (!isExecutable(override))
      return fail(`LLVM_PROFDATA is not executable: ${override}`);
    candidate = override;
  } else {
    const sysrootRes = capture("rustc", ["--print", "sysroot"], cwd);
    if (sysrootRes.status !== 0)
      return fail(`rustc --print sysroot failed: ${sysrootRes.stderr}`);
    const sysroot = Str.trim(sysrootRes.stdout);
    const sysrootProfdata = join(
      sysroot,
      "lib",
      "rustlib",
      host,
      "bin",
      "llvm-profdata"
    );
    candidate = isExecutable(sysrootProfdata)
      ? sysrootProfdata
      : findOnPath("llvm-profdata");
  }
  if (candidate === undefined)
    return fail(
      "llvm-profdata not found (install rustup component llvm-tools or set LLVM_PROFDATA)"
    );
  const versionRes = capture(candidate, ["--version"], cwd);
  if (versionRes.status !== 0)
    return fail(`llvm-profdata --version failed: ${versionRes.stderr}`);
  const version = Str.trim(versionRes.stdout);
  if (!Str.includes(`LLVM version ${expectedLlvm}`)(version))
    return fail(
      `llvm-profdata version does not match rustc LLVM version ${expectedLlvm}:\n${version}`
    );
  return { path: candidate, version };
};

const collectProfrawFiles = (
  dir: string,
  prefix: string
): ReadonlyArray<string> =>
  Arr.sort(
    Arr.filter(readdirSync(dir), (entry) => {
      if (!Str.startsWith(prefix)(entry) || !Str.endsWith(".profraw")(entry))
        return false;
      return statSync(join(dir, entry)).size > 0;
    }),
    Str.Order
  );

const joinFlags = (base: string, extra: string): string =>
  base === "" ? extra : `${base} ${extra}`;

const readGitHead = (repoDir: string): string => {
  const res = spawnSync("git", ["-C", repoDir, "rev-parse", "HEAD"], {
    encoding: "utf8",
    stdio: ["ignore", "pipe", "ignore"],
  });
  if (res.error || res.status !== 0) return "unknown";
  return Str.trim(res.stdout);
};

interface TrainerResult {
  readonly label: "init" | "std";
  readonly status: number;
  readonly stdout: string;
  readonly stderr: string;
  readonly durationMs: number;
  readonly errorMessage: string;
}

const LIVE_CLOCK = Clock.Clock.defaultValue();
const readMonotonicNanos = (): bigint => LIVE_CLOCK.monotonicTimeNanosUnsafe();

const elapsedMs = (startNanos: bigint, endNanos: bigint): number =>
  Math.round(Number(endNanos - startNanos) / 1e6);

const killChildProcess = (
  child: ReturnType<typeof spawn>,
  signal: NodeJS.Signals = "SIGKILL",
  detached = false
): void => {
  const pid = child.pid;
  if (
    detached &&
    process.platform !== "win32" &&
    pid !== undefined &&
    pid > 0
  ) {
    try {
      process.kill(-pid, signal);
      return;
    } catch {
      try {
        child.kill(signal);
      } catch {
        return;
      }
      return;
    }
  }
  try {
    child.kill(signal);
  } catch {
    return;
  }
};

interface ChildTracker {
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

const createChildTracker = (): ChildTracker => {
  const active = new Map<ReturnType<typeof spawn>, boolean>();
  const listeners = new Set<() => void>();
  let aborted = false;
  let abortReason: string | null = null;
  return {
    register: (child, detached = false) => {
      active.set(child, detached);
      if (aborted) {
        killChildProcess(child, "SIGKILL", detached);
      }
    },
    unregister: (child) => {
      active.delete(child);
    },
    onAbort: (fn) => {
      if (aborted) {
        fn();
        return () => undefined;
      }
      listeners.add(fn);
      return () => {
        listeners.delete(fn);
      };
    },
    isAborted: () => aborted,
    reason: () => abortReason,
    abort: (reason) => {
      if (aborted) return;
      aborted = true;
      abortReason = reason;
      for (const [child, detached] of active) {
        killChildProcess(child, "SIGKILL", detached);
      }
      for (const fn of listeners) {
        fn();
      }
      listeners.clear();
    },
  };
};

const runTrainer = (options: {
  readonly label: "init" | "std";
  readonly trainer: string;
  readonly trainArgs: ReadonlyArray<string>;
  readonly inputPath: string;
  readonly rawDir: string;
  readonly prefix: string;
}): Promise<TrainerResult> => {
  const baseEnv = { ...process.env };
  return Effect.runPromise(
    Effect.gen(function* () {
      const started = readMonotonicNanos();
      const result = yield* Effect.callback<{
        readonly status: number;
        readonly stdout: string;
        readonly stderr: string;
        readonly errorMessage: string;
      }>((resume) => {
        const stdoutChunks: Array<Buffer> = [];
        const stderrChunks: Array<Buffer> = [];
        const child = spawn(
          options.trainer,
          ["--jobs", "1", ...options.trainArgs, options.inputPath],
          {
            env: {
              ...baseEnv,
              LLVM_PROFILE_FILE: join(
                options.rawDir,
                `${options.prefix}%p-%m.profraw`
              ),
            },
            stdio: ["ignore", "pipe", "pipe"],
          }
        );
        child.stdout.on("data", (chunk: Buffer) => {
          stdoutChunks.push(chunk);
        });
        child.stderr.on("data", (chunk: Buffer) => {
          stderrChunks.push(chunk);
        });
        child.on("error", (err) => {
          resume(
            Effect.succeed({
              status: 1,
              stdout: Buffer.concat(stdoutChunks).toString("utf8"),
              stderr: Buffer.concat(stderrChunks).toString("utf8"),
              errorMessage: err.message,
            })
          );
        });
        child.on("close", (code, signal) => {
          resume(
            Effect.succeed({
              status: code ?? 1,
              stdout: Buffer.concat(stdoutChunks).toString("utf8"),
              stderr: Buffer.concat(stderrChunks).toString("utf8"),
              errorMessage:
                signal === null ? "" : `terminated by signal ${signal}`,
            })
          );
        });
        return Effect.sync(() => {
          child.kill("SIGKILL");
        });
      });
      const finished = readMonotonicNanos();
      return {
        label: options.label,
        ...result,
        durationMs: elapsedMs(started, finished),
      };
    })
  );
};
const emitTrainerOutput = (res: TrainerResult): void => {
  const tag = `[${res.label}]`;
  for (const line of Str.split("\n")(Str.trim(res.stdout))) {
    if (line !== "") process.stdout.write(`${tag} ${line}\n`);
  }
  for (const line of Str.split("\n")(Str.trim(res.stderr))) {
    if (line !== "") process.stderr.write(`${tag} ${line}\n`);
  }
  if (res.errorMessage !== "") {
    process.stderr.write(`${tag} error: ${res.errorMessage}\n`);
  }
};

const runBuild = async (args: ReadonlyArray<string>): Promise<void> => {
  let repoFlag = "";
  let outDirFlag = "";
  let initPath = "";
  let stdPath = "";
  let targetCpu: TargetCpu = defaultTargetCpu;
  let parallelTrain = true;
  const trainArgs: Array<string> = [];
  const positional: Array<string> = [];

  for (let i = 0; i < args.length; i += 1) {
    const arg = args[i] ?? "";
    if (arg === "--repo") {
      repoFlag = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--out-dir") {
      outDirFlag = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--init") {
      initPath = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--std") {
      stdPath = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--target-cpu") {
      targetCpu = parseTargetCpu(requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--parallel-train") {
      parallelTrain = true;
    } else if (arg === "--serial-train") {
      parallelTrain = false;
    } else if (arg === "--allow-axiom") {
      trainArgs.push("--allow-axiom", requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--strict-axioms") {
      trainArgs.push("--strict-axioms");
    } else if (arg === "-h" || arg === "--help") {
      process.stdout.write(buildUsage());
      return;
    } else if (arg === "--") {
      for (let j = i + 1; j < args.length; j += 1) {
        const item = args[j];
        if (item !== undefined) positional.push(item);
      }
      break;
    } else if (Str.startsWith("-")(arg)) {
      process.stderr.write(`error: unknown option: ${arg}\n${buildUsage()}`);
      process.exit(2);
    } else {
      positional.push(arg);
    }
  }

  if (positional.length > 2) {
    process.stderr.write(buildUsage());
    process.exit(2);
  }

  const paths = resolveBuildPaths({ repoFlag, outDirFlag, defaultRoot: root });
  if (!isReadableFile(join(paths.rustDir, "Cargo.toml")))
    return fail(`missing Rust workspace Cargo.toml in ${paths.rustDir}`);

  const defaultCache = join(homedir(), "kcheck-bench-cache");
  if (initPath === "")
    initPath =
      positional[0] ?? readEnv("INIT", join(defaultCache, "init.ndjson"));
  if (stdPath === "")
    stdPath = positional[1] ?? readEnv("STD", join(defaultCache, "std.ndjson"));

  if (!isReadableNonEmptyFile(initPath))
    return fail(`INIT input must be a readable non-empty file: ${initPath}`);
  if (!isReadableNonEmptyFile(stdPath))
    return fail(`STD input must be a readable non-empty file: ${stdPath}`);

  const initReal = realpathSync(initPath);
  const stdReal = realpathSync(stdPath);
  if (initReal === stdReal)
    return fail(`INIT and STD must be distinct files: ${initReal}`);

  const rustcVvRes = capture("rustc", ["-vV"], paths.repoDir);
  if (rustcVvRes.status !== 0)
    return fail(`rustc -vV failed: ${rustcVvRes.stderr}`);
  const rustcVv = Str.trim(rustcVvRes.stdout);
  const lines = Str.split("\n")(rustcVv);
  const hostLine = Arr.findFirst(lines, Str.startsWith("host: "));
  const host = Option.isSome(hostLine)
    ? Str.trim(Str.slice("host: ".length)(hostLine.value))
    : "";
  if (host === "" || !hostPattern.test(host))
    return fail("unable to determine valid rustc host triple");

  const llvmLine = Arr.findFirst(lines, Str.startsWith("LLVM version: "));
  const llvm = Option.isSome(llvmLine)
    ? Str.trim(Str.slice("LLVM version: ".length)(llvmLine.value))
    : "";
  if (llvm === "") return fail("unable to determine rustc LLVM version");

  const profdata = resolveProfdata(host, llvm, paths.repoDir);
  const work = mkdtempSync(join(tmpdir(), "arena-kcheck-"));
  try {
    if (/\s/u.test(work))
      return fail(`temporary directory path contains whitespace: ${work}`);

    const rawDir = join(work, "raw");
    const genDir = join(work, "gen");
    mkdirSync(rawDir, { recursive: true });
    mkdirSync(paths.outDir, { recursive: true });

    const profileEnv: NodeJS.ProcessEnv = {
      ...process.env,
      CARGO_PROFILE_RELEASE_PANIC: "abort",
      CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS: "false",
      CARGO_PROFILE_RELEASE_LTO: "fat",
      CARGO_PROFILE_RELEASE_CODEGEN_UNITS: "1",
      CARGO_PROFILE_RELEASE_OPT_LEVEL: "3",
    };

    const cpuFlags = targetCpuFlags[targetCpu];
    const buildArgs = [
      "build",
      "--locked",
      "--release",
      "--target",
      host,
      "-p",
      "proofseam-kcheck",
    ];

    const genRes = spawnSync("cargo", buildArgs, {
      cwd: paths.rustDir,
      env: {
        ...profileEnv,
        CARGO_TARGET_DIR: genDir,
        RUSTFLAGS: joinFlags(cpuFlags, `-C profile-generate=${rawDir}`),
      },
      stdio: "inherit",
    });
    if (genRes.error || genRes.status !== 0)
      return fail("PGO instrumentation build failed");

    const trainer = join(genDir, host, "release", "proofseam-kcheck");
    if (!isExecutable(trainer))
      return fail(`instrumented trainer binary missing: ${trainer}`);

    const trainStarted = readMonotonicNanos();
    let trainInit: TrainerResult;
    let trainStd: TrainerResult;
    if (parallelTrain) {
      [trainInit, trainStd] = await Promise.all([
        runTrainer({
          label: "init",
          trainer,
          trainArgs,
          inputPath: initReal,
          rawDir,
          prefix: "init-",
        }),
        runTrainer({
          label: "std",
          trainer,
          trainArgs,
          inputPath: stdReal,
          rawDir,
          prefix: "std-",
        }),
      ]);
    } else {
      trainInit = await runTrainer({
        label: "init",
        trainer,
        trainArgs,
        inputPath: initReal,
        rawDir,
        prefix: "init-",
      });
      trainStd = await runTrainer({
        label: "std",
        trainer,
        trainArgs,
        inputPath: stdReal,
        rawDir,
        prefix: "std-",
      });
    }
    const trainFinished = readMonotonicNanos();
    const trainTotalMs = elapsedMs(trainStarted, trainFinished);

    emitTrainerOutput(trainInit);
    emitTrainerOutput(trainStd);

    if (trainInit.status !== 0 || trainInit.errorMessage !== "")
      return fail("INIT PGO training run failed");
    if (trainStd.status !== 0 || trainStd.errorMessage !== "")
      return fail("STD PGO training run failed");

    const initRaw = collectProfrawFiles(rawDir, "init-");
    if (initRaw.length === 0)
      return fail("no non-empty INIT profile data generated");

    const stdRaw = collectProfrawFiles(rawDir, "std-");
    if (stdRaw.length === 0)
      return fail("no non-empty STD profile data generated");

    const allRaw = Arr.map(
      Arr.sort(
        Arr.filter(readdirSync(rawDir), Str.endsWith(".profraw")),
        Str.Order
      ),
      (entry) => join(rawDir, entry)
    );
    const mergedPath = join(work, "merged.profdata");
    const mergeRes = capture(
      profdata.path,
      ["merge", "-o", mergedPath, ...allRaw],
      paths.repoDir
    );
    if (mergeRes.stderr !== "") process.stderr.write(mergeRes.stderr);
    if (mergeRes.status !== 0)
      return fail(`llvm-profdata merge failed: ${mergeRes.stderr}`);
    if (!isReadableNonEmptyFile(mergedPath))
      return fail("merged profdata is empty");

    const mergeWarnings = countProfileWarnings(mergeRes.stderr);

    const [profdataSha256, initSha256, stdSha256] = await Promise.all([
      sha256File(mergedPath),
      sha256File(initReal),
      sha256File(stdReal),
    ]);

    const useRes = capture("cargo", buildArgs, paths.rustDir, {
      ...profileEnv,
      CARGO_TARGET_DIR: paths.outDir,
      RUSTFLAGS: joinFlags(cpuFlags, `-C profile-use=${mergedPath}`),
    });
    if (useRes.stderr !== "") process.stderr.write(useRes.stderr);
    if (useRes.stdout !== "") process.stdout.write(useRes.stdout);
    if (useRes.status !== 0) return fail("PGO profile-use build failed");

    const profileWarnings = countProfileWarnings(useRes.stderr);

    const bin = join(paths.outDir, host, "release", "proofseam-kcheck");
    if (!isExecutable(bin)) return fail(`arena binary missing: ${bin}`);

    const binarySha256 = await sha256File(bin);
    const cpuModel = cpus()[0]?.model ?? "unknown";
    const gitHead = readGitHead(paths.repoDir);

    writeFileSync(join(paths.outDir, "host"), `${host}\n`, "utf8");
    const infoLines = [
      `repo_dir=${paths.repoDir}`,
      `git_head=${gitHead}`,
      `out_dir=${paths.outDir}`,
      `host=${host}`,
      `cpu_model=${cpuModel}`,
      `target_cpu=${targetCpu}`,
      `rustflags=${cpuFlags}`,
      `train_mode=${parallelTrain ? "parallel" : "serial"}`,
      `train_init_ms=${String(trainInit.durationMs)}`,
      `train_std_ms=${String(trainStd.durationMs)}`,
      `train_total_ms=${String(trainTotalMs)}`,
      `train_args=${Arr.join(trainArgs, " ")}`,
      `profraw_init_count=${String(initRaw.length)}`,
      `profraw_std_count=${String(stdRaw.length)}`,
      "profile_panic=abort",
      "profile_overflow_checks=false",
      "profile_lto=fat",
      "profile_codegen_units=1",
      "profile_opt_level=3",
      `llvm_profdata=${profdata.path}`,
      `llvm_profdata_version=${Str.trim(Str.replaceAll(/\n/gu, " ")(profdata.version))}`,
      `init_path=${initReal}`,
      `init_sha256=${initSha256}`,
      `std_path=${stdReal}`,
      `std_sha256=${stdSha256}`,
      `profdata_sha256=${profdataSha256}`,
      `merge_warnings=${String(mergeWarnings)}`,
      `profile_warnings=${String(profileWarnings)}`,
      `binary_path=${bin}`,
      `binary_sha256=${binarySha256}`,
      "rustc_vv_begin",
      rustcVv,
      "rustc_vv_end",
      "",
    ];
    const info = Arr.join(infoLines, "\n");
    writeFileSync(join(paths.outDir, "build-info.txt"), info, "utf8");
    process.stdout.write(info);
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
};

const runArena = (args: ReadonlyArray<string>): void => {
  let repoFlag = "";
  let outDirFlag = "";
  const kcheckArgs: Array<string> = [];
  let sawSeparator = false;

  for (let i = 0; i < args.length; i += 1) {
    const arg = args[i] ?? "";
    if (!sawSeparator && arg === "--repo") {
      repoFlag = requireValue(args, i, arg);
      i += 1;
    } else if (!sawSeparator && arg === "--out-dir") {
      outDirFlag = requireValue(args, i, arg);
      i += 1;
    } else if (!sawSeparator && (arg === "-h" || arg === "--help")) {
      process.stdout.write(runUsage());
      return;
    } else if (!sawSeparator && arg === "--") {
      sawSeparator = true;
    } else {
      kcheckArgs.push(arg);
    }
  }

  const paths = resolveBuildPaths({ repoFlag, outDirFlag, defaultRoot: root });
  const host = readHostFromArena(paths.outDir);
  const bin = join(paths.outDir, host, "release", "proofseam-kcheck");
  if (!isExecutable(bin))
    return fail(`missing executable arena binary: ${bin}`);

  const hasJobs = Arr.some(
    kcheckArgs,
    (arg) => arg === "--jobs" || Str.startsWith("--jobs=")(arg)
  );
  const finalArgs = hasJobs ? kcheckArgs : ["--jobs", "1", ...kcheckArgs];
  const res = spawnSync(bin, finalArgs, { stdio: "inherit" });
  if (res.error) return fail(`failed to execute ${bin}: ${res.error.message}`);
  process.exit(res.status ?? 1);
};

const compareVersionsDesc: Order.Order<string> = Order.make(
  (left: string, right: string) => {
    const splitParts = (value: string): ReadonlyArray<string> =>
      Str.split(/[^0-9]+/u)(value);
    const lp = splitParts(left);
    const rp = splitParts(right);
    const len = Math.max(lp.length, rp.length);
    for (let i = 0; i < len; i += 1) {
      const ln = Number(lp[i] ?? "0");
      const rn = Number(rp[i] ?? "0");
      if (ln < rn) return 1;
      if (ln > rn) return -1;
    }
    return Str.Order(right, left);
  }
);

const tryPerf = (
  candidate: string,
  eventSpec: string
): ReadonlyArray<string> | undefined => {
  if (!isExecutable(candidate)) return undefined;
  const direct = spawnSync(candidate, ["stat", "-e", eventSpec, "--", "true"], {
    stdio: "ignore",
  });
  if (!direct.error && direct.status === 0) return [candidate];
  const sudo = findOnPath("sudo");
  if (sudo !== undefined) {
    const elevated = spawnSync(
      sudo,
      ["-n", candidate, "stat", "-e", eventSpec, "--", "true"],
      { stdio: "ignore" }
    );
    if (!elevated.error && elevated.status === 0)
      return [sudo, "-n", candidate];
  }
  return undefined;
};

const resolvePerfCmd = (eventSpec: string = events): ReadonlyArray<string> => {
  const perfOverride = readEnv("PERF");
  if (perfOverride !== "") {
    const resolved = tryPerf(perfOverride, eventSpec);
    if (resolved === undefined)
      return fail(
        `PERF candidate cannot run perf stat (${eventSpec}): ${perfOverride}`
      );
    return resolved;
  }
  const onPath = findOnPath("perf");
  if (onPath !== undefined) {
    const resolved = tryPerf(onPath, eventSpec);
    if (resolved !== undefined) return resolved;
  }
  const toolsRoot = "/usr/lib/linux-tools";
  if (existsSync(toolsRoot)) {
    const dirs = Arr.sort(readdirSync(toolsRoot), compareVersionsDesc);
    for (const entry of dirs) {
      const candidate = join(toolsRoot, entry, "perf");
      const resolved = tryPerf(candidate, eventSpec);
      if (resolved !== undefined) return resolved;
    }
  }
  return fail(
    `no working perf binary found for events ${eventSpec} (without modifying sysctl)`
  );
};

const parsePerfMetric = (content: string, event: string): string => {
  for (const line of Str.split("\n")(content)) {
    const parts = Str.split(",")(line);
    if (parts[2] === event) return parts[0];
  }
  return "";
};

const parseWallSeconds = (raw: string): number => {
  const parts = Str.split(":")(Str.trim(raw));
  if (parts.length === 2) return Number(parts[0]) * 60 + Number(parts[1]);
  if (parts.length === 3)
    return Number(parts[0]) * 3600 + Number(parts[1]) * 60 + Number(parts[2]);
  return Number(raw);
};

const runOneMeasurement = async (options: {
  readonly perfCmd: ReadonlyArray<string>;
  readonly label: RunLabel;
  readonly targetBin: string;
  readonly corpus: string;
  readonly inputPath: string;
  readonly jobs: string;
  readonly runIdx: number;
  readonly pairIdx: number;
  readonly extraArgs: ReadonlyArray<string>;
  readonly outFile: string;
  readonly errFile: string;
  readonly work: string;
}): Promise<MeasurementSample> => {
  const tag = `${options.label}_${options.corpus}_j${options.jobs}_r${String(options.runIdx)}`;
  const perfLog = join(options.work, `${tag}.perf`);
  const timeLog = join(options.work, `${tag}.time`);
  writeFileSync(perfLog, "");
  writeFileSync(timeLog, "");
  writeFileSync(options.outFile, "");
  writeFileSync(options.errFile, "");

  const perfExe = options.perfCmd[0] ?? "";
  const perfPrefix = options.perfCmd.slice(1);
  const fullArgs = [
    ...perfPrefix,
    "stat",
    "-x,",
    "-e",
    events,
    "-o",
    perfLog,
    "--",
    "/usr/bin/time",
    "-v",
    "-o",
    timeLog,
    "--",
    options.targetBin,
    "--jobs",
    options.jobs,
    ...options.extraArgs,
    options.inputPath,
  ];

  const outFd = openSync(options.outFile, "w");
  const errFd = openSync(options.errFile, "w");
  let rc = 0;
  try {
    const res = spawnSync(perfExe, fullArgs, {
      stdio: ["ignore", outFd, errFd],
    });
    if (res.error)
      return fail(`failed to execute perf for ${tag}: ${res.error.message}`);
    rc = res.status ?? 1;
  } finally {
    closeSync(outFd);
    closeSync(errFd);
  }

  const perfContent = readFileSync(perfLog, "utf8");
  const timeContent = readFileSync(timeLog, "utf8");
  const insnRaw = parsePerfMetric(perfContent, "instructions:u");
  const cycRaw = parsePerfMetric(perfContent, "cycles:u");
  const cacheRaw = parsePerfMetric(perfContent, "cache-misses:u");
  const branchRaw = parsePerfMetric(perfContent, "branch-misses:u");

  const rssMatch = /Maximum resident set size \(kbytes\):\s*([0-9]+)/u.exec(
    timeContent
  );
  const wallMatch =
    /Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*([^\n]+)/u.exec(
      timeContent
    );
  const rssRaw = rssMatch?.[1] ?? "";
  const wallRaw = wallMatch?.[1] ?? "";

  if (!unsignedIntPattern.test(insnRaw) || !unsignedIntPattern.test(cycRaw)) {
    process.stderr.write(
      `error: failed to parse perf counters for ${tag}\n${perfContent}`
    );
    process.exit(1);
  }
  if (!unsignedIntPattern.test(rssRaw)) {
    process.stderr.write(
      `error: failed to parse peak RSS for ${tag}\n${timeContent}`
    );
    process.exit(1);
  }

  const insn = Number(insnRaw);
  const cyc = Number(cycRaw);
  const cache = unsignedIntPattern.test(cacheRaw) ? Number(cacheRaw) : 0;
  const branch = unsignedIntPattern.test(branchRaw) ? Number(branchRaw) : 0;
  const ipc = cyc > 0 ? insn / cyc : 0;
  const secs = parseWallSeconds(wallRaw);
  const rssMib = Number(rssRaw) / 1024;
  const outSha = await sha256File(options.outFile);

  const row = [
    options.label,
    options.corpus,
    options.jobs,
    String(options.runIdx),
    String(rc),
    (insn / 1e9).toFixed(3),
    (cyc / 1e9).toFixed(3),
    (cache / 1e6).toFixed(3),
    (branch / 1e6).toFixed(3),
    ipc.toFixed(3),
    secs.toFixed(2),
    rssMib.toFixed(1),
    outSha,
  ];
  process.stdout.write(`${Arr.join(row, "\t")}\n`);

  return {
    label: options.label,
    corpus: options.corpus,
    jobs: options.jobs,
    runIdx: options.runIdx,
    pairIdx: options.pairIdx,
    rc,
    insn,
    cyc,
    cache,
    branch,
    ipc,
    secs,
    rssMib,
    outSha,
  };
};

const metricExtractors: ReadonlyArray<{
  readonly name: string;
  readonly scale: number;
  readonly digits: number;
  readonly pick: (s: MeasurementSample) => number;
}> = [
  { name: "insn_G", scale: 1e9, digits: 3, pick: (s) => s.insn },
  { name: "cyc_G", scale: 1e9, digits: 3, pick: (s) => s.cyc },
  { name: "cache_miss_M", scale: 1e6, digits: 3, pick: (s) => s.cache },
  { name: "branch_miss_M", scale: 1e6, digits: 3, pick: (s) => s.branch },
  { name: "ipc", scale: 1, digits: 3, pick: (s) => s.ipc },
  { name: "wall_s", scale: 1, digits: 2, pick: (s) => s.secs },
  { name: "rss_MiB", scale: 1, digits: 1, pick: (s) => s.rssMib },
];

const formatSigned = (value: number, digits: number): string => {
  const fixed = value.toFixed(digits);
  return value > 0 ? `+${fixed}` : fixed;
};

const runMeasureOrCompare = async (
  mode: "measure" | "compare",
  args: ReadonlyArray<string>
): Promise<void> => {
  let bin = "";
  let refBin = "";
  let repoFlag = "";
  let outDirFlag = "";
  let cacheDir = join(homedir(), "kcheck-bench-cache");
  let corpuses = "init,std,mathlib";
  let jobsSpec = "1";
  let runsRaw = "";
  let pairsRaw = "";
  const extraArgs: Array<string> = [];
  const explicitInputs: Array<{
    readonly name: string;
    readonly path: string;
  }> = [];

  const usageText = mode === "compare" ? compareUsage() : measureUsage();

  for (let i = 0; i < args.length; i += 1) {
    const arg = args[i] ?? "";
    if (arg === "--bin") {
      bin = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--ref") {
      refBin = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--repo") {
      repoFlag = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--out-dir") {
      outDirFlag = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--cache-dir") {
      cacheDir = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--corpuses") {
      corpuses = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--input") {
      const spec = requireValue(args, i, arg);
      const eqIdx = Str.indexOf("=")(spec);
      if (
        Option.isNone(eqIdx) ||
        eqIdx.value <= 0 ||
        eqIdx.value >= spec.length - 1
      )
        return fail(`invalid --input (expected name=path): ${spec}`, 2);
      explicitInputs.push({
        name: Str.slice(0, eqIdx.value)(spec),
        path: Str.slice(eqIdx.value + 1)(spec),
      });
      i += 1;
    } else if (arg === "--jobs") {
      jobsSpec = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--runs") {
      runsRaw = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--pairs") {
      pairsRaw = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--allow-axiom") {
      extraArgs.push("--allow-axiom", requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--strict-axioms") {
      extraArgs.push("--strict-axioms");
    } else if (arg === "--parse-only") {
      extraArgs.push("--parse-only");
    } else if (arg === "--extra-arg") {
      extraArgs.push(requireValue(args, i, arg));
      i += 1;
    } else if (arg === "-h" || arg === "--help") {
      process.stdout.write(usageText);
      return;
    } else {
      process.stderr.write(`error: unknown option: ${arg}\n${usageText}`);
      process.exit(2);
    }
  }

  if (mode === "compare" && refBin === "") {
    process.stderr.write(`error: compare requires --ref <path>\n${usageText}`);
    process.exit(2);
  }
  if (runsRaw !== "" && pairsRaw !== "") {
    return fail("specify only one of --runs or --pairs", 2);
  }

  let countRaw = mode === "compare" ? "3" : "1";
  if (pairsRaw !== "") {
    countRaw = pairsRaw;
  } else if (runsRaw !== "") {
    countRaw = runsRaw;
  }
  if (!positiveIntPattern.test(countRaw))
    return fail(
      `${pairsRaw !== "" || mode === "compare" ? "--pairs" : "--runs"} must be a positive integer: ${countRaw}`,
      2
    );
  const runs = Number(countRaw);

  if (bin === "") {
    const paths = resolveBuildPaths({
      repoFlag,
      outDirFlag,
      defaultRoot: root,
    });
    const host = readHostFromArena(paths.outDir);
    bin = join(paths.outDir, host, "release", "proofseam-kcheck");
  }
  bin = resolve(bin);
  if (!isExecutable(bin))
    return fail(`candidate binary is not executable: ${bin}`);

  if (refBin !== "") {
    refBin = resolve(refBin);
    if (!isExecutable(refBin))
      return fail(`reference binary is not executable: ${refBin}`);
  }

  if (!isExecutable("/usr/bin/time"))
    return fail("/usr/bin/time is required but not executable");

  const perfCmd = resolvePerfCmd();

  const jobsList = Arr.filter(Str.split(/[,\s]+/u)(jobsSpec), (j) => j !== "");
  if (jobsList.length === 0) return fail("no --jobs specified", 2);
  for (const job of jobsList) {
    if (!positiveIntPattern.test(job))
      return fail(`invalid --jobs entry: ${job}`, 2);
  }

  const inputs: Array<{ readonly name: string; readonly path: string }> = [];
  if (explicitInputs.length > 0) {
    for (const entry of explicitInputs) {
      if (!isReadableFile(entry.path))
        return fail(`missing corpus input ${entry.name}=${entry.path}`);
      inputs.push(entry);
    }
  } else {
    for (const name of Str.split(/[,\s]+/u)(corpuses)) {
      if (name === "") continue;
      const inputPath = join(cacheDir, `${name}.ndjson`);
      if (!isReadableFile(inputPath))
        return fail(`missing corpus file: ${inputPath}`);
      inputs.push({ name, path: inputPath });
    }
  }
  if (inputs.length === 0) return fail("no corpora selected", 2);

  const [binSha, refSha] = await Promise.all([
    sha256File(bin),
    refBin === "" ? Promise.resolve("") : sha256File(refBin),
  ]);
  const schedule = buildPairSchedule(runs);

  const work = mkdtempSync(join(tmpdir(), "arena-measure-"));
  try {
    process.stdout.write(`perf_cmd=${Arr.join(perfCmd, " ")}\n`);
    process.stdout.write(`bin=${bin}\n`);
    process.stdout.write(`bin_sha256=${binSha}\n`);
    if (refBin !== "") {
      process.stdout.write(`ref=${refBin}\n`);
      process.stdout.write(`ref_sha256=${refSha}\n`);
      process.stdout.write(`pairs=${String(runs)}\n`);
      process.stdout.write(
        `schedule=${Arr.join(
          Arr.map(schedule, ([first]) => (first === "ref" ? "AB" : "BA")),
          ","
        )}\n`
      );
    } else {
      process.stdout.write(`runs=${String(runs)}\n`);
    }
    if (extraArgs.length > 0) {
      process.stdout.write(`extra_args=${Arr.join(extraArgs, " ")}\n`);
    }
    process.stdout.write(
      "label\tcorpus\tjobs\trun\texit\tinsn_G\tcyc_G\tcache_miss_M\tbranch_miss_M\tipc\twall_s\trss_MiB\tstdout_sha256\n"
    );

    const allSamples: Array<MeasurementSample> = [];

    for (const entry of inputs) {
      let baselineOut = "";
      let baselineRc: number | undefined;
      for (const jobs of jobsList) {
        if (refBin === "") {
          for (let r = 1; r <= runs; r += 1) {
            const candOut = join(
              work,
              `cand_${entry.name}_j${jobs}_r${String(r)}.out`
            );
            const candErr = join(
              work,
              `cand_${entry.name}_j${jobs}_r${String(r)}.err`
            );
            const sample = await runOneMeasurement({
              perfCmd,
              label: "cand",
              targetBin: bin,
              corpus: entry.name,
              inputPath: entry.path,
              jobs,
              runIdx: r,
              pairIdx: r,
              extraArgs,
              outFile: candOut,
              errFile: candErr,
              work,
            });
            allSamples.push(sample);
            if (sample.rc !== 0) {
              const errTail = Arr.takeRight(
                Str.split("\n")(readFileSync(candErr, "utf8")),
                20
              );
              process.stderr.write(
                `error: cand_${entry.name}_j${jobs}_r${String(r)} exited with ${String(sample.rc)}\n${Arr.join(errTail, "\n")}\n`
              );
              process.exit(sample.rc);
            }
            if (baselineOut === "") {
              baselineOut = candOut;
              baselineRc = sample.rc;
            } else if (!filesEqual(baselineOut, candOut)) {
              return fail(
                `stdout mismatch across jobs/runs for cand on ${entry.name} --jobs ${jobs} run ${String(r)}`
              );
            } else if (baselineRc !== sample.rc) {
              return fail(
                `exit code mismatch across jobs/runs for cand on ${entry.name} --jobs ${jobs} run ${String(r)}`
              );
            }
          }
          continue;
        }

        for (let p = 0; p < schedule.length; p += 1) {
          const r = p + 1;
          const pair = schedule[p] ?? ["ref", "cand"];
          const outFiles: Record<RunLabel, string> = {
            ref: join(work, `ref_${entry.name}_j${jobs}_r${String(r)}.out`),
            cand: join(work, `cand_${entry.name}_j${jobs}_r${String(r)}.out`),
          };
          const errFiles: Record<RunLabel, string> = {
            ref: join(work, `ref_${entry.name}_j${jobs}_r${String(r)}.err`),
            cand: join(work, `cand_${entry.name}_j${jobs}_r${String(r)}.err`),
          };
          const pairSamples: Partial<Record<RunLabel, MeasurementSample>> = {};

          for (const label of pair) {
            const sample = await runOneMeasurement({
              perfCmd,
              label,
              targetBin: label === "ref" ? refBin : bin,
              corpus: entry.name,
              inputPath: entry.path,
              jobs,
              runIdx: r,
              pairIdx: r,
              extraArgs,
              outFile: outFiles[label],
              errFile: errFiles[label],
              work,
            });
            allSamples.push(sample);
            pairSamples[label] = sample;
          }

          const refSample = pairSamples.ref;
          const candSample = pairSamples.cand;
          if (refSample === undefined || candSample === undefined) {
            return fail(
              `missing pair sample for ${entry.name} --jobs ${jobs} pair ${String(r)}`
            );
          }

          if (refSample.rc !== candSample.rc) {
            return fail(
              `exit code mismatch between ref (${String(refSample.rc)}) and cand (${String(candSample.rc)}) on ${entry.name} --jobs ${jobs} pair ${String(r)}`
            );
          }
          if (refSample.rc !== 0) {
            const errTail = Arr.takeRight(
              Str.split("\n")(readFileSync(errFiles.cand, "utf8")),
              20
            );
            process.stderr.write(
              `error: ${entry.name} --jobs ${jobs} pair ${String(r)} exited with ${String(refSample.rc)}\n${Arr.join(errTail, "\n")}\n`
            );
            process.exit(refSample.rc);
          }
          if (!filesEqual(outFiles.ref, outFiles.cand)) {
            return fail(
              `stdout mismatch between ref and cand on ${entry.name} --jobs ${jobs} pair ${String(r)}`
            );
          }
          if (baselineOut === "") {
            baselineOut = outFiles.cand;
            baselineRc = candSample.rc;
          } else if (!filesEqual(baselineOut, outFiles.cand)) {
            return fail(
              `stdout mismatch across jobs/runs for cand on ${entry.name} --jobs ${jobs} pair ${String(r)}`
            );
          } else if (baselineRc !== candSample.rc) {
            return fail(
              `exit code mismatch across jobs/runs for cand on ${entry.name} --jobs ${jobs} pair ${String(r)}`
            );
          }
        }
      }
    }

    process.stdout.write(
      "\nsummary_kind\tlabel\tcorpus\tjobs\tn\tmetric\tmedian\tmin\tmax\tspread\n"
    );
    for (const entry of inputs) {
      for (const jobs of jobsList) {
        const labels: ReadonlyArray<RunLabel> =
          refBin === "" ? ["cand"] : ["ref", "cand"];
        for (const label of labels) {
          const subset = Arr.filter(
            allSamples,
            (s) =>
              s.corpus === entry.name && s.jobs === jobs && s.label === label
          );
          for (const metric of metricExtractors) {
            const stats = computeStats(
              Arr.map(subset, (s) => metric.pick(s) / metric.scale)
            );
            process.stdout.write(
              Arr.join(
                [
                  "summary",
                  label,
                  entry.name,
                  jobs,
                  String(subset.length),
                  metric.name,
                  stats.median.toFixed(metric.digits),
                  stats.min.toFixed(metric.digits),
                  stats.max.toFixed(metric.digits),
                  stats.spread.toFixed(metric.digits),
                ],
                "\t"
              ) + "\n"
            );
          }
        }
        if (refBin !== "") {
          const refSamples = Arr.filter(
            allSamples,
            (s) =>
              s.corpus === entry.name && s.jobs === jobs && s.label === "ref"
          );
          const candSamples = Arr.filter(
            allSamples,
            (s) =>
              s.corpus === entry.name && s.jobs === jobs && s.label === "cand"
          );
          const refByPair = new Map<number, MeasurementSample>();
          for (const s of refSamples) refByPair.set(s.pairIdx, s);
          const paired: Array<{
            readonly ref: MeasurementSample;
            readonly cand: MeasurementSample;
          }> = [];
          for (const cand of candSamples) {
            const ref = refByPair.get(cand.pairIdx);
            if (ref !== undefined) paired.push({ ref, cand });
          }
          for (const metric of metricExtractors) {
            const comp = computePairedComparison(
              Arr.map(paired, ({ ref, cand }) => ({
                ref: metric.pick(ref) / metric.scale,
                cand: metric.pick(cand) / metric.scale,
              }))
            );
            process.stdout.write(
              Arr.join(
                [
                  "delta",
                  "cand-ref",
                  entry.name,
                  jobs,
                  String(paired.length),
                  metric.name,
                  formatSigned(comp.delta.median, metric.digits),
                  `${formatSigned(comp.pctMedian, 2)}%`,
                  formatSigned(comp.delta.min, metric.digits),
                  formatSigned(comp.delta.max, metric.digits),
                  comp.delta.spread.toFixed(metric.digits),
                ],
                "\t"
              ) + "\n"
            );
          }
          process.stdout.write(
            `parity_check\t${entry.name}\t${jobs}\tstdout_identical=true\texit_codes_identical=true\tpairs=${String(paired.length)}\n`
          );
        }
      }
    }
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
};

const walkFiles = (
  baseDir: string,
  currentDir: string = baseDir
): ReadonlyArray<string> => {
  const collected: Array<string> = [];
  for (const entry of readdirSync(currentDir, { withFileTypes: true })) {
    const full = join(currentDir, entry.name);
    if (entry.isDirectory()) {
      for (const child of walkFiles(baseDir, full)) collected.push(child);
    } else if (entry.isFile()) {
      collected.push(Str.replaceAll("\\", "/")(relative(baseDir, full)));
    }
  }
  return Arr.sort(collected, Str.Order);
};

const extractTarArchive = (
  archivePath: string,
  targetDir: string,
  onError: (message: string) => never = fail
): void => {
  mkdirSync(targetDir, { recursive: true });
  const res = spawnSync("tar", ["-xzf", archivePath, "-C", targetDir], {
    encoding: "utf8",
    stdio: ["ignore", "pipe", "pipe"],
  });
  if (res.error || res.status !== 0) {
    return onError(
      `failed to extract archive ${archivePath}: ${res.error?.message ?? res.stderr}`
    );
  }
};

const verifyArchiveDigest = async (
  archivePath: string,
  expectedMap: ReadonlyMap<string, string>,
  pinnedSha256: string | undefined,
  label: string,
  onError: (message: string) => never = fail
): Promise<string> => {
  if (archivePath === "") return "";
  if (!isReadableNonEmptyFile(archivePath))
    return onError(`corpus archive is missing or empty: ${archivePath}`);
  const actual = await sha256File(archivePath);
  if (pinnedSha256 !== undefined && actual !== pinnedSha256) {
    return onError(
      `${label} archive sha256 mismatch: expected pinned ${pinnedSha256}, got ${actual}`
    );
  }
  const expectedFromFile = expectedMap.get(basename(archivePath));
  if (expectedFromFile !== undefined && actual !== expectedFromFile) {
    return onError(
      `${label} archive sha256 mismatch vs SHA256SUMS: expected ${expectedFromFile}, got ${actual}`
    );
  }
  return actual;
};

const runOneParityCase = (options: {
  readonly bin: string;
  readonly casePath: string;
  readonly fullPath: string;
  readonly expected: ParityExpected;
  readonly flags: ReadonlyArray<string>;
  readonly timeoutMs: number;
  readonly tracker?: ChildTracker;
}): Promise<ParityCaseResult> =>
  Effect.runPromise(
    Effect.gen(function* () {
      const started = readMonotonicNanos();
      if (options.tracker?.isAborted() === true) {
        return {
          path: options.casePath,
          expected: options.expected,
          outcome: "signal" as const,
          exitCode: null,
          stdoutSha256: sha256Text(""),
          stderrTail: `aborted by ${options.tracker.reason() ?? "signal"}`,
          durationMs: 0,
        };
      }
      const runChild = Effect.callback<Omit<ParityCaseResult, "durationMs">>(
        (resume) => {
          const stdoutHash = createHash("sha256");
          const stderrChunks: Array<Buffer> = [];
          let settled = false;
          let unsubscribeAbort: (() => void) | undefined;

          const detached =
            process.platform !== "win32" && options.tracker !== undefined;
          const child = spawn(
            options.bin,
            [...options.flags, options.fullPath],
            {
              stdio: ["ignore", "pipe", "pipe"],
              detached,
            }
          );

          const cleanup = (): void => {
            if (unsubscribeAbort !== undefined) {
              unsubscribeAbort();
              unsubscribeAbort = undefined;
            }
            options.tracker?.unregister(child);
          };

          const finish = (exitCode: number | null, errText: string): void => {
            if (settled) return;
            settled = true;
            cleanup();
            const stderrAll =
              errText !== ""
                ? errText
                : Buffer.concat(stderrChunks).toString("utf8");
            const stderrLines = Arr.takeRight(
              Str.split("\n")(Str.trim(stderrAll)),
              3
            );
            resume(
              Effect.succeed({
                path: options.casePath,
                expected: options.expected,
                outcome: classifyParityExit({ exitCode, timedOut: false }),
                exitCode,
                stdoutSha256: stdoutHash.digest("hex"),
                stderrTail: Arr.join(stderrLines, " | "),
              })
            );
          };

          child.stdout.on("data", (chunk: Buffer) => {
            stdoutHash.update(chunk);
          });
          child.stderr.on("data", (chunk: Buffer) => {
            stderrChunks.push(chunk);
          });
          child.on("error", (err) => {
            finish(null, err.message);
          });
          child.on("close", (code) => {
            finish(code, "");
          });
          child.on("exit", (code) => {
            if (options.tracker?.isAborted() === true) {
              finish(
                code,
                `aborted by ${options.tracker.reason() ?? "signal"}`
              );
            }
          });

          options.tracker?.register(child, detached);
          if (options.tracker !== undefined) {
            unsubscribeAbort = options.tracker.onAbort(() => {
              killChildProcess(child, "SIGKILL", detached);
            });
          }

          return Effect.sync(() => {
            if (!settled) {
              settled = true;
              cleanup();
              killChildProcess(child, "SIGKILL", detached);
            }
          });
        }
      );

      const trackedChild =
        options.tracker === undefined
          ? runChild
          : Effect.raceFirst(
              runChild,
              Effect.callback<void>((resume) => {
                const unsub = options.tracker?.onAbort(() => {
                  resume(Effect.void);
                });
                return Effect.sync(() => {
                  unsub?.();
                });
              }).pipe(
                Effect.andThen(Effect.sleep(250)),
                Effect.map(() => ({
                  path: options.casePath,
                  expected: options.expected,
                  outcome: "signal" as const,
                  exitCode: null,
                  stdoutSha256: sha256Text(""),
                  stderrTail: `aborted by ${options.tracker?.reason() ?? "signal"}`,
                }))
              )
            );

      const maybeResult = yield* trackedChild.pipe(
        Effect.timeoutOption(options.timeoutMs)
      );
      const finished = readMonotonicNanos();
      const durationMs = elapsedMs(started, finished);
      return Option.match(maybeResult, {
        onNone: () => ({
          path: options.casePath,
          expected: options.expected,
          outcome: classifyParityExit({ exitCode: null, timedOut: true }),
          exitCode: null,
          stdoutSha256: sha256Text(""),
          stderrTail: `timed out after ${String(options.timeoutMs)}ms`,
          durationMs,
        }),
        onSome: (result) => ({
          ...result,
          durationMs,
        }),
      });
    })
  );

const mapWithConcurrency = async <T, R>(
  items: ReadonlyArray<T>,
  concurrency: number,
  worker: (item: T) => Promise<R>
): Promise<ReadonlyArray<R>> => {
  const results = Array.from<R>({ length: items.length });
  let nextIndex = 0;
  const runWorker = async (): Promise<void> => {
    for (;;) {
      const idx = nextIndex;
      if (idx >= items.length) return;
      nextIndex += 1;
      const item = items[idx];
      if (item !== undefined) {
        results[idx] = await worker(item);
      }
    }
  };
  const count = Num.clamp(concurrency, {
    minimum: 1,
    maximum: Math.max(1, items.length),
  });
  await Promise.all(Array.from({ length: count }, () => runWorker()));
  return results;
};

const loadCorpusCases = async (
  corpusDir: string,
  name: string,
  pinnedCounts:
    | { readonly total: number; readonly good: number; readonly bad: number }
    | undefined,
  onError: (message: string) => never = fail
): Promise<{
  readonly cases: ReadonlyArray<{
    readonly path: string;
    readonly fullPath: string;
    readonly expected: ParityExpected;
  }>;
  readonly goodCount: number;
  readonly badCount: number;
  readonly manifestSha256: string;
}> => {
  const files = Arr.filter(walkFiles(corpusDir), Str.endsWith(".ndjson"));
  if (files.length === 0) {
    return onError(`no .ndjson files found in corpus ${name}: ${corpusDir}`);
  }
  const cases: Array<{
    readonly path: string;
    readonly fullPath: string;
    readonly expected: ParityExpected;
  }> = [];
  let goodCount = 0;
  let badCount = 0;
  for (const rel of files) {
    let expected: ParityExpected;
    if (Str.startsWith("good/")(rel)) {
      expected = "accept";
      goodCount += 1;
    } else if (Str.startsWith("bad/")(rel)) {
      expected = "reject";
      badCount += 1;
    } else {
      return onError(
        `unexpected .ndjson outside good/ or bad/ in corpus ${name}: ${rel}`
      );
    }
    cases.push({ path: rel, fullPath: join(corpusDir, rel), expected });
  }
  if (
    pinnedCounts !== undefined &&
    (cases.length !== pinnedCounts.total ||
      goodCount !== pinnedCounts.good ||
      badCount !== pinnedCounts.bad)
  ) {
    return onError(
      `corpus ${name} count mismatch: expected ${String(pinnedCounts.total)} (${String(pinnedCounts.good)} good, ${String(pinnedCounts.bad)} bad), got ${String(cases.length)} (${String(goodCount)} good, ${String(badCount)} bad)`
    );
  }
  const manifestLines: Array<string> = [];
  for (const item of cases) {
    const digest = await sha256File(item.fullPath);
    manifestLines.push(`${item.path}\t${digest}`);
  }
  const manifestSha256 = sha256Text(`${Arr.join(manifestLines, "\n")}\n`);
  return { cases, goodCount, badCount, manifestSha256 };
};

const runParity = async (args: ReadonlyArray<string>): Promise<void> => {
  let bin = "";
  let refBin = "";
  let repoFlag = "";
  let outDirFlag = "";
  let cacheDir = join(homedir(), "kcheck-bench-cache");
  let corpusDirFlag = "";
  let roundDirFlag = "";
  let roundArchiveFlag = "";
  let requireRound = false;
  let jobsRaw = "1";
  let concurrencyRaw = String(
    Num.clamp(cpus().length, { minimum: 1, maximum: 8 })
  );
  let timeoutMsRaw = String(DEFAULT_TIMEOUT_MS);
  let jsonOutPath = "";
  let failOnDiff = false;
  let dryRun = false;
  const extraFlags: Array<string> = [];

  for (let i = 0; i < args.length; i += 1) {
    const arg = args[i] ?? "";
    if (arg === "--bin") {
      bin = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--ref") {
      refBin = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--repo") {
      repoFlag = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--out-dir") {
      outDirFlag = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--cache-dir") {
      cacheDir = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--corpus-dir") {
      corpusDirFlag = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--round-dir") {
      roundDirFlag = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--round-archive") {
      roundArchiveFlag = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--require-round") {
      requireRound = true;
    } else if (arg === "--jobs") {
      jobsRaw = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--concurrency") {
      concurrencyRaw = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--timeout-ms") {
      timeoutMsRaw = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--allow-axiom") {
      extraFlags.push("--allow-axiom", requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--strict-axioms") {
      extraFlags.push("--strict-axioms");
    } else if (arg === "--parse-only") {
      extraFlags.push("--parse-only");
    } else if (arg === "--max-steps") {
      extraFlags.push("--max-steps", requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--max-depth") {
      extraFlags.push("--max-depth", requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--max-nodes") {
      extraFlags.push("--max-nodes", requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--extra-arg") {
      extraFlags.push(requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--json") {
      jsonOutPath = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--fail-on-diff") {
      failOnDiff = true;
    } else if (arg === "--dry-run") {
      dryRun = true;
    } else if (arg === "-h" || arg === "--help") {
      process.stdout.write(parityUsage());
      return;
    } else {
      process.stderr.write(`error: unknown option: ${arg}\n${parityUsage()}`);
      process.exit(2);
    }
  }

  if (!positiveIntPattern.test(jobsRaw))
    return fail(`--jobs must be a positive integer: ${jobsRaw}`, 2);
  if (!positiveIntPattern.test(concurrencyRaw))
    return fail(
      `--concurrency must be a positive integer: ${concurrencyRaw}`,
      2
    );
  if (!positiveIntPattern.test(timeoutMsRaw))
    return fail(`--timeout-ms must be a positive integer: ${timeoutMsRaw}`, 2);

  const concurrency = Number(concurrencyRaw);
  const timeoutMs = Number(timeoutMsRaw);
  const kcheckFlags = ["--jobs", jobsRaw, ...extraFlags];

  if (bin === "") {
    const paths = resolveBuildPaths({
      repoFlag,
      outDirFlag,
      defaultRoot: root,
    });
    const host = readHostFromArena(paths.outDir);
    bin = join(paths.outDir, host, "release", "proofseam-kcheck");
  }
  bin = resolve(bin);
  if (!isExecutable(bin))
    return fail(`candidate binary is not executable: ${bin}`);

  if (refBin !== "") {
    refBin = resolve(refBin);
    if (!isExecutable(refBin))
      return fail(`reference binary is not executable: ${refBin}`);
  }

  const shaSumsPath = join(cacheDir, "SHA256SUMS");
  const expectedSums = isReadableNonEmptyFile(shaSumsPath)
    ? parseSha256Sums(readFileSync(shaSumsPath, "utf8"))
    : new Map<string, string>();

  const work = mkdtempSync(join(tmpdir(), "arena-parity-"));
  try {
    const corpora: Array<ParityCorpusSpec> = [];

    if (corpusDirFlag !== "") {
      const resolvedCorpus = resolve(corpusDirFlag);
      if (!isReadableDir(resolvedCorpus)) {
        return fail(`--corpus-dir is not readable: ${resolvedCorpus}`);
      }
      corpora.push({
        name: basename(resolvedCorpus),
        dirPath: resolvedCorpus,
        archivePath: "",
        archiveSha256: "",
        pinnedCounts: undefined,
        pinnedArchiveSha256: undefined,
        tempRoot: "",
      });
    } else {
      const arenaArchive = join(cacheDir, PINNED_ARENA_TARBALL);
      const arenaDir = join(cacheDir, "arena");
      const hasArchive = isReadableNonEmptyFile(arenaArchive);
      const hasDir = isReadableDir(arenaDir);
      if (!hasArchive && !hasDir) {
        return fail(
          `neither ${arenaDir} nor ${arenaArchive} found in cache dir ${cacheDir}`
        );
      }
      const archiveSha = hasArchive
        ? await verifyArchiveDigest(
            arenaArchive,
            expectedSums,
            PINNED_ARENA_TARBALL_SHA256,
            "arena"
          )
        : "";
      let dirPath = arenaDir;
      let tempRoot = "";
      if (!hasDir) {
        tempRoot = join(work, "arena");
        extractTarArchive(arenaArchive, tempRoot);
        dirPath = tempRoot;
      }
      corpora.push({
        name: "arena",
        dirPath,
        archivePath: hasArchive ? arenaArchive : "",
        archiveSha256: archiveSha,
        pinnedCounts: PINNED_ARENA_COUNTS,
        pinnedArchiveSha256: PINNED_ARENA_TARBALL_SHA256,
        tempRoot,
      });

      const defaultRoundDir = join(cacheDir, DEFAULT_ROUND_NAME);
      const defaultRoundArchive = join(
        cacheDir,
        `${DEFAULT_ROUND_NAME}.tar.gz`
      );
      const roundDir =
        roundDirFlag !== "" ? resolve(roundDirFlag) : defaultRoundDir;
      const roundArchive =
        roundArchiveFlag !== ""
          ? resolve(roundArchiveFlag)
          : defaultRoundArchive;
      const hasRoundDir = isReadableDir(roundDir);
      const hasRoundArchive = isReadableNonEmptyFile(roundArchive);

      if (roundDirFlag !== "" && !hasRoundDir) {
        return fail(`--round-dir is not readable: ${roundDir}`);
      }
      if (roundArchiveFlag !== "" && !hasRoundArchive) {
        return fail(`--round-archive is missing or empty: ${roundArchive}`);
      }

      if (hasRoundDir || hasRoundArchive) {
        const roundSha = hasRoundArchive
          ? await verifyArchiveDigest(
              roundArchive,
              expectedSums,
              undefined,
              DEFAULT_ROUND_NAME
            )
          : "";
        let roundTargetDir = roundDir;
        let roundTemp = "";
        if (!hasRoundDir) {
          roundTemp = join(work, DEFAULT_ROUND_NAME);
          extractTarArchive(roundArchive, roundTemp);
          roundTargetDir = roundTemp;
        }
        corpora.push({
          name: DEFAULT_ROUND_NAME,
          dirPath: roundTargetDir,
          archivePath: hasRoundArchive ? roundArchive : "",
          archiveSha256: roundSha,
          pinnedCounts: undefined,
          pinnedArchiveSha256: undefined,
          tempRoot: roundTemp,
        });
      } else if (requireRound) {
        return fail(
          `${DEFAULT_ROUND_NAME} corpus not found (checked ${roundDir} and ${roundArchive})`
        );
      }
    }

    const [binSha, refSha] = await Promise.all([
      sha256File(bin),
      refBin === "" ? Promise.resolve("") : sha256File(refBin),
    ]);

    process.stdout.write(`bin=${bin}\n`);
    process.stdout.write(`bin_sha256=${binSha}\n`);
    if (refBin !== "") {
      process.stdout.write(`ref=${refBin}\n`);
      process.stdout.write(`ref_sha256=${refSha}\n`);
    }
    process.stdout.write(`flags=${Arr.join(kcheckFlags, " ")}\n`);
    process.stdout.write(`concurrency=${String(concurrency)}\n`);
    process.stdout.write(`timeout_ms=${String(timeoutMs)}\n`);
    if (
      corpusDirFlag === "" &&
      !Arr.some(corpora, (c) => c.name === DEFAULT_ROUND_NAME)
    ) {
      process.stdout.write(`round_2026_12=absent\n`);
    }

    type ReportVal =
      | undefined
      | null
      | boolean
      | number
      | string
      | ParityCaseDiff
      | ReadonlyArray<ReportVal>
      | { readonly [key: string]: ReportVal };
    const jsonReports: Array<Readonly<Record<string, ReportVal>>> = [];
    let overallOk = true;

    for (const corpus of corpora) {
      const loaded = await loadCorpusCases(
        corpus.dirPath,
        corpus.name,
        corpus.pinnedCounts
      );

      process.stdout.write(`\n[corpus:${corpus.name}]\n`);
      process.stdout.write(`corpus_dir=${corpus.dirPath}\n`);
      if (corpus.archivePath !== "") {
        process.stdout.write(`archive_path=${corpus.archivePath}\n`);
        process.stdout.write(`archive_sha256=${corpus.archiveSha256}\n`);
      }
      process.stdout.write(`manifest_sha256=${loaded.manifestSha256}\n`);
      process.stdout.write(
        `cases_total=${String(loaded.cases.length)} good=${String(loaded.goodCount)} bad=${String(loaded.badCount)}\n`
      );

      if (dryRun) {
        process.stdout.write("status=dry-run\n");
        jsonReports.push({
          name: corpus.name,
          dir: corpus.dirPath,
          archivePath: corpus.archivePath || null,
          archiveSha256: corpus.archiveSha256 || null,
          manifestSha256: loaded.manifestSha256,
          counts: {
            total: loaded.cases.length,
            good: loaded.goodCount,
            bad: loaded.badCount,
          },
          dryRun: true,
        });
        continue;
      }

      const candResults = await mapWithConcurrency(
        loaded.cases,
        concurrency,
        (item) =>
          runOneParityCase({
            bin,
            casePath: item.path,
            fullPath: item.fullPath,
            expected: item.expected,
            flags: kcheckFlags,
            timeoutMs,
          })
      );

      const refResults =
        refBin === ""
          ? []
          : await mapWithConcurrency(loaded.cases, concurrency, (item) =>
              runOneParityCase({
                bin: refBin,
                casePath: item.path,
                fullPath: item.fullPath,
                expected: item.expected,
                flags: kcheckFlags,
                timeoutMs,
              })
            );

      const goodAccept = Arr.filter(
        candResults,
        (r) => r.expected === "accept" && r.outcome === "accept"
      ).length;
      const goodReject = Arr.filter(
        candResults,
        (r) => r.expected === "accept" && r.outcome === "reject"
      ).length;
      const goodOther = loaded.goodCount - goodAccept - goodReject;

      const badReject = Arr.filter(
        candResults,
        (r) => r.expected === "reject" && r.outcome === "reject"
      ).length;
      const wrongAccepts = Arr.filter(
        candResults,
        (r) => r.expected === "reject" && r.outcome === "accept"
      );
      const badOther = loaded.badCount - badReject - wrongAccepts.length;

      const goodNonAccepts = Arr.filter(
        candResults,
        (r) => r.expected === "accept" && r.outcome !== "accept"
      );
      const badNonRejects = Arr.filter(
        candResults,
        (r) => r.expected === "reject" && r.outcome !== "reject"
      );

      const diffs: Array<ParityCaseDiff> = [];
      if (refBin !== "") {
        for (let i = 0; i < candResults.length; i += 1) {
          const candRes = candResults[i];
          const refRes = refResults[i];
          if (candRes === undefined || refRes === undefined) continue;
          const kind = diffParityCase({
            expected: candRes.expected,
            refResult: refRes,
            candResult: candRes,
          });
          if (kind !== "match") {
            diffs.push({
              path: candRes.path,
              expected: candRes.expected,
              kind,
              refOutcome: refRes.outcome,
              refExitCode: refRes.exitCode,
              candOutcome: candRes.outcome,
              candExitCode: candRes.exitCode,
            });
          }
        }
      }

      const verdict = evaluateParityVerdict({
        wrongAccepts: Arr.map(wrongAccepts, (r) => r.path),
        diffs,
        failOnDiff,
      });
      if (!verdict.ok) overallOk = false;

      process.stdout.write(
        `good_accept=${String(goodAccept)}/${String(loaded.goodCount)} good_reject=${String(goodReject)} good_other=${String(goodOther)}\n`
      );
      process.stdout.write(
        `bad_reject=${String(badReject)}/${String(loaded.badCount)} wrong_accept=${String(wrongAccepts.length)} bad_other=${String(badOther)}\n`
      );

      if (wrongAccepts.length > 0) {
        process.stdout.write("wrong_accepts:\n");
        for (const item of wrongAccepts) {
          process.stdout.write(`  - ${item.path}\n`);
        }
      }
      if (goodNonAccepts.length > 0) {
        process.stdout.write(
          `good_non_accepts=${String(goodNonAccepts.length)}:\n`
        );
        for (const item of goodNonAccepts) {
          process.stdout.write(
            `  - ${item.path}\t${item.outcome}\texit=${String(item.exitCode)}\n`
          );
        }
      }
      if (badNonRejects.length > 0) {
        process.stdout.write(
          `bad_non_rejects=${String(badNonRejects.length)}:\n`
        );
        for (const item of badNonRejects) {
          process.stdout.write(
            `  - ${item.path}\t${item.outcome}\texit=${String(item.exitCode)}\n`
          );
        }
      }
      if (refBin !== "") {
        process.stdout.write(`diff_count=${String(diffs.length)}\n`);
        for (const diff of diffs) {
          process.stdout.write(
            `  - ${diff.kind}\t${diff.path}\tref=${diff.refOutcome}(${String(diff.refExitCode)})\tcand=${diff.candOutcome}(${String(diff.candExitCode)})\n`
          );
        }
      }
      process.stdout.write(
        `status=${verdict.ok ? "ok" : `fail (${Arr.join(verdict.reasons, ",")})`}\n`
      );

      jsonReports.push({
        name: corpus.name,
        dir: corpus.dirPath,
        archivePath: corpus.archivePath || null,
        archiveSha256: corpus.archiveSha256 || null,
        manifestSha256: loaded.manifestSha256,
        counts: {
          total: loaded.cases.length,
          good: loaded.goodCount,
          goodAccept,
          goodReject,
          goodOther,
          bad: loaded.badCount,
          badReject,
          wrongAccept: wrongAccepts.length,
          badOther,
        },
        wrongAccepts: Arr.map(wrongAccepts, (r) => r.path),
        goodNonAccepts: Arr.map(goodNonAccepts, (r) => ({
          path: r.path,
          outcome: r.outcome,
          exitCode: r.exitCode,
        })),
        badNonRejects: Arr.map(badNonRejects, (r) => ({
          path: r.path,
          outcome: r.outcome,
          exitCode: r.exitCode,
        })),
        diffs,
        ok: verdict.ok,
        reasons: verdict.reasons,
      });
    }

    if (jsonOutPath !== "") {
      const resolvedJson = resolve(jsonOutPath);
      const payload = encodeJsonPretty({
        bin,
        binSha256: binSha,
        ref: refBin === "" ? null : refBin,
        refSha256: refSha === "" ? null : refSha,
        flags: kcheckFlags,
        concurrency,
        timeoutMs,
        dryRun,
        ok: overallOk,
        corpora: jsonReports,
      });
      writeFileSync(resolvedJson, `${payload}\n`, "utf8");
      process.stdout.write(`json_receipt=${resolvedJson}\n`);
    }

    if (!overallOk) {
      process.exit(1);
    }
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
};

export const DEFAULT_DIFF_PERIOD = 1_000_000;
export const DEFAULT_DIFF_EVENT = "instructions:u";
export const DEFAULT_DIFF_TOP = 30;
export const DEFAULT_SAMPLE_FILE_TIMEOUT_MS = 60_000;
export const MAX_LIMITS_JOBS = 64;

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

const rustHashPattern = /::h[0-9a-f]{16}(?=$|::|[>,\s)])/gu;
const perfReportDataPattern =
  /^\s*[0-9]+(?:\.[0-9]+)?%\s+([0-9]+)\s+([0-9]+)\s+(.+?)\s*$/u;
const perfReportSymbolPattern = /^(?:.+?\s+)?\[[k.Hgu!?]\]\s+(.+)$/u;

const readArgValue = (
  args: ReadonlyArray<string>,
  index: number,
  flag: string
):
  | { readonly ok: true; readonly value: string }
  | { readonly ok: false; readonly error: string } => {
  const value = args[index + 1];
  if (value === undefined || value === "") {
    return { ok: false, error: `${flag} requires a value` };
  }
  return { ok: true, value };
};

const parseLimitFlagName = (raw: string): LimitFlag | undefined => {
  const normalized = Str.toLowerCase(Str.trim(raw));
  if (normalized === "steps" || normalized === "max-steps") return "max-steps";
  if (normalized === "depth" || normalized === "max-depth") return "max-depth";
  if (normalized === "nodes" || normalized === "max-nodes") return "max-nodes";
  return undefined;
};

const parseLimitFlagsList = (
  raw: string
):
  | { readonly ok: true; readonly value: ReadonlyArray<LimitFlag> }
  | { readonly ok: false; readonly error: string } => {
  const parts = Arr.filter(Str.split(/[,\s]+/u)(raw), (p) => p !== "");
  if (parts.length === 0) {
    return { ok: false, error: "--flags requires at least one flag name" };
  }
  const seen = new Set<LimitFlag>();
  const out: Array<LimitFlag> = [];
  for (const part of parts) {
    const parsed = parseLimitFlagName(part);
    if (parsed === undefined) {
      return {
        ok: false,
        error: `invalid --flags entry: ${part} (expected steps, depth, or nodes)`,
      };
    }
    if (!seen.has(parsed)) {
      seen.add(parsed);
      out.push(parsed);
    }
  }
  return { ok: true, value: out };
};

export const normalizeRustSymbol = (raw: string): string =>
  Str.replaceAll(rustHashPattern, "")(Str.trim(raw));

export const parsePerfReport = (stdout: string): PerfReportParseResult => {
  const lines = Str.split("\n")(stdout);
  const samples: Array<PerfSymbolSample> = [];
  for (let i = 0; i < lines.length; i += 1) {
    const trimmed = Str.trim(lines[i] ?? "");
    if (trimmed === "" || Str.startsWith("#")(trimmed)) continue;
    const match = perfReportDataPattern.exec(trimmed);
    if (match === null) {
      return {
        ok: false,
        error: `malformed perf report line ${String(i + 1)}: ${trimmed}`,
      };
    }
    const periodRaw = match[1] ?? "";
    const samplesRaw = match[2] ?? "";
    const rest = match[3] ?? "";
    const period = Number(periodRaw);
    const sampleCount = Number(samplesRaw);
    if (!Number.isSafeInteger(period) || !Number.isSafeInteger(sampleCount)) {
      return {
        ok: false,
        error: `out-of-range perf report counters on line ${String(i + 1)}: ${trimmed}`,
      };
    }
    const symMatch = perfReportSymbolPattern.exec(rest);
    if (symMatch === null) {
      return {
        ok: false,
        error: `missing symbol marker in perf report line ${String(i + 1)}: ${trimmed}`,
      };
    }
    const symbol = normalizeRustSymbol(symMatch[1] ?? "");
    if (symbol === "") {
      return {
        ok: false,
        error: `empty symbol in perf report line ${String(i + 1)}: ${trimmed}`,
      };
    }
    samples.push({ symbol, period, samples: sampleCount });
  }
  return { ok: true, samples };
};

export const diffPerfSamples = (options: {
  readonly refSamples: ReadonlyArray<PerfSymbolSample>;
  readonly candSamples: ReadonlyArray<PerfSymbolSample>;
  readonly top?: number;
}): InstructionDiffSummary => {
  const refMap = new Map<string, number>();
  const candMap = new Map<string, number>();
  let refTotal = 0;
  let candTotal = 0;

  for (const sample of options.refSamples) {
    const sym = normalizeRustSymbol(sample.symbol);
    refMap.set(sym, (refMap.get(sym) ?? 0) + sample.period);
    refTotal += sample.period;
  }
  for (const sample of options.candSamples) {
    const sym = normalizeRustSymbol(sample.symbol);
    candMap.set(sym, (candMap.get(sym) ?? 0) + sample.period);
    candTotal += sample.period;
  }

  const allSymbols = new Set<string>([...refMap.keys(), ...candMap.keys()]);
  const rows: Array<SymbolDiffRow> = [];
  for (const symbol of allSymbols) {
    const refVal = refMap.get(symbol) ?? 0;
    const candVal = candMap.get(symbol) ?? 0;
    const delta = candVal - refVal;
    const deltaPct = refVal === 0 ? null : (delta / refVal) * 100;
    const sharePct = refTotal === 0 ? 0 : (delta / refTotal) * 100;
    rows.push({
      symbol,
      ref: refVal,
      cand: candVal,
      delta,
      deltaPct,
      sharePct,
    });
  }

  const sorted = Arr.sort(
    rows,
    Order.make((left: SymbolDiffRow, right: SymbolDiffRow) => {
      const absLeft = Math.abs(left.delta);
      const absRight = Math.abs(right.delta);
      if (absLeft > absRight) return -1;
      if (absLeft < absRight) return 1;
      return Str.Order(left.symbol, right.symbol);
    })
  );

  const deltaTotal = candTotal - refTotal;
  const deltaPctTotal = refTotal === 0 ? null : (deltaTotal / refTotal) * 100;
  const limit =
    options.top === undefined ? sorted.length : Math.max(0, options.top);

  return {
    refTotal,
    candTotal,
    deltaTotal,
    deltaPctTotal,
    totalSymbols: sorted.length,
    rows: sorted.slice(0, limit),
  };
};

export const parseDiffArgs = (
  args: ReadonlyArray<string>
): ParseResult<DiffCliOptions> => {
  let refBin = "";
  let bin = "";
  let repoFlag = "";
  let outDirFlag = "";
  let cacheDir = join(homedir(), "kcheck-bench-cache");
  let corpuses = "init,std,mathlib";
  let corpus = "";
  let periodRaw = String(DEFAULT_DIFF_PERIOD);
  let event = DEFAULT_DIFF_EVENT;
  let topRaw = String(DEFAULT_DIFF_TOP);
  let jobsRaw = "1";
  const explicitInputs: Array<{
    readonly name: string;
    readonly path: string;
  }> = [];
  const extraArgs: Array<string> = [];

  for (let i = 0; i < args.length; i += 1) {
    const arg = args[i] ?? "";
    if (arg === "-h" || arg === "--help") {
      return { ok: true, help: true };
    }
    if (arg === "--") {
      for (let j = i + 1; j < args.length; j += 1) {
        const item = args[j];
        if (item !== undefined) extraArgs.push(item);
      }
      break;
    }
    if (arg === "--ref") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      refBin = val.value;
      i += 1;
    } else if (arg === "--bin") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      bin = val.value;
      i += 1;
    } else if (arg === "--repo") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      repoFlag = val.value;
      i += 1;
    } else if (arg === "--out-dir") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      outDirFlag = val.value;
      i += 1;
    } else if (arg === "--cache-dir") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      cacheDir = val.value;
      i += 1;
    } else if (arg === "--corpuses") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      corpuses = val.value;
      i += 1;
    } else if (arg === "--corpus") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      corpus = val.value;
      i += 1;
    } else if (arg === "--input") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      const spec = val.value;
      const eqIdx = Str.indexOf("=")(spec);
      if (
        Option.isNone(eqIdx) ||
        eqIdx.value <= 0 ||
        eqIdx.value >= spec.length - 1
      ) {
        return {
          ok: false,
          error: `invalid --input (expected name=path): ${spec}`,
        };
      }
      explicitInputs.push({
        name: Str.slice(0, eqIdx.value)(spec),
        path: Str.slice(eqIdx.value + 1)(spec),
      });
      i += 1;
    } else if (arg === "--period") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      periodRaw = val.value;
      i += 1;
    } else if (arg === "--event") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      event = val.value;
      i += 1;
    } else if (arg === "--top") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      topRaw = val.value;
      i += 1;
    } else if (arg === "--jobs") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      jobsRaw = val.value;
      i += 1;
    } else if (arg === "--allow-axiom") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      extraArgs.push("--allow-axiom", val.value);
      i += 1;
    } else if (arg === "--strict-axioms") {
      extraArgs.push("--strict-axioms");
    } else if (arg === "--parse-only") {
      extraArgs.push("--parse-only");
    } else if (arg === "--extra-arg") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      extraArgs.push(val.value);
      i += 1;
    } else {
      return { ok: false, error: `unknown option: ${arg}` };
    }
  }

  if (refBin === "") {
    return { ok: false, error: "diff requires --ref <path>" };
  }
  if (!positiveIntPattern.test(periodRaw)) {
    return {
      ok: false,
      error: `--period must be a positive integer: ${periodRaw}`,
    };
  }
  const period = Number(periodRaw);
  if (!Number.isSafeInteger(period)) {
    return {
      ok: false,
      error: `--period exceeds safe integer range: ${periodRaw}`,
    };
  }
  if (Str.trim(event) === "") {
    return { ok: false, error: "--event must be non-empty" };
  }
  if (!positiveIntPattern.test(topRaw)) {
    return { ok: false, error: `--top must be a positive integer: ${topRaw}` };
  }
  const top = Number(topRaw);
  if (!Number.isSafeInteger(top)) {
    return { ok: false, error: `--top exceeds safe integer range: ${topRaw}` };
  }
  if (!positiveIntPattern.test(jobsRaw)) {
    return {
      ok: false,
      error: `--jobs must be a positive integer: ${jobsRaw}`,
    };
  }

  return {
    ok: true,
    help: false,
    value: {
      refBin,
      bin,
      repoFlag,
      outDirFlag,
      cacheDir,
      corpuses,
      corpus,
      explicitInputs,
      period,
      event: Str.trim(event),
      top,
      jobs: jobsRaw,
      extraArgs,
    },
  };
};

const isForwardedJobsArg = (arg: string): boolean =>
  arg === "-j" ||
  arg === "--jobs" ||
  Str.startsWith("-j")(arg) ||
  Str.startsWith("--jobs=")(arg);

export const parseLimitsArgs = (
  args: ReadonlyArray<string>
): ParseResult<LimitsCliOptions> => {
  let refBin = "";
  let bin = "";
  let repoFlag = "";
  let outDirFlag = "";
  let cacheDir = join(homedir(), "kcheck-bench-cache");
  let corpus = "";
  let corpusDirFlag = "";
  let roundDirFlag = "";
  let roundArchiveFlag = "";
  let sampleRaw = "";
  let flags: ReadonlyArray<LimitFlag> = DEFAULT_LIMIT_FLAGS;
  let sawFlags = false;
  let maxCapRaw = "";
  let timeoutMsRaw = String(DEFAULT_TIMEOUT_MS);
  let fileTimeoutMsRaw = "";
  let jobsRaw = "1";
  let failOnRegression = true;
  const files: Array<string> = [];
  const extraArgs: Array<string> = [];

  for (let i = 0; i < args.length; i += 1) {
    const arg = args[i] ?? "";
    if (arg === "-h" || arg === "--help") {
      return { ok: true, help: true };
    }
    if (arg === "--ref") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      refBin = val.value;
      i += 1;
    } else if (arg === "--bin") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      bin = val.value;
      i += 1;
    } else if (arg === "--repo") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      repoFlag = val.value;
      i += 1;
    } else if (arg === "--out-dir") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      outDirFlag = val.value;
      i += 1;
    } else if (arg === "--cache-dir") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      cacheDir = val.value;
      i += 1;
    } else if (arg === "--corpus") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      corpus = val.value;
      i += 1;
    } else if (arg === "--corpus-dir") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      corpusDirFlag = val.value;
      i += 1;
    } else if (arg === "--round-dir") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      roundDirFlag = val.value;
      i += 1;
    } else if (arg === "--round-archive") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      roundArchiveFlag = val.value;
      i += 1;
    } else if (arg === "--files") {
      const first = readArgValue(args, i, arg);
      if (!first.ok) return first;
      const collect = (raw: string): void => {
        for (const piece of Str.split(",")(raw)) {
          const trimmed = Str.trim(piece);
          if (trimmed !== "") files.push(trimmed);
        }
      };
      collect(first.value);
      i += 1;
      while (i + 1 < args.length) {
        const next = args[i + 1] ?? "";
        if (next === "" || Str.startsWith("-")(next)) break;
        collect(next);
        i += 1;
      }
    } else if (arg === "--sample") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      sampleRaw = val.value;
      i += 1;
    } else if (arg === "--flags") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      const parsed = parseLimitFlagsList(val.value);
      if (!parsed.ok) return parsed;
      if (!sawFlags) {
        flags = parsed.value;
        sawFlags = true;
      } else {
        const merged = new Set<LimitFlag>([...flags, ...parsed.value]);
        flags = [...merged];
      }
      i += 1;
    } else if (arg === "--max-cap") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      maxCapRaw = val.value;
      i += 1;
    } else if (arg === "--timeout-ms") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      timeoutMsRaw = val.value;
      i += 1;
    } else if (arg === "--file-timeout-ms") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      fileTimeoutMsRaw = val.value;
      i += 1;
    } else if (arg === "--jobs") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      jobsRaw = val.value;
      i += 1;
    } else if (arg === "--allow-axiom") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      extraArgs.push("--allow-axiom", val.value);
      i += 1;
    } else if (arg === "--strict-axioms") {
      extraArgs.push("--strict-axioms");
    } else if (arg === "--extra-arg") {
      const val = readArgValue(args, i, arg);
      if (!val.ok) return val;
      if (isForwardedJobsArg(val.value)) {
        return {
          ok: false,
          error: `--extra-arg cannot override child concurrency (${val.value}); use --jobs instead`,
        };
      }
      extraArgs.push(val.value);
      i += 1;
    } else if (arg === "--fail-on-regression") {
      failOnRegression = true;
    } else if (arg === "--no-fail-on-regression") {
      failOnRegression = false;
    } else {
      return { ok: false, error: `unknown option: ${arg}` };
    }
  }

  if (refBin === "") {
    return { ok: false, error: "limits requires --ref <path>" };
  }
  if (!positiveIntPattern.test(timeoutMsRaw)) {
    return {
      ok: false,
      error: `--timeout-ms must be a positive integer: ${timeoutMsRaw}`,
    };
  }
  const timeoutMs = Number(timeoutMsRaw);
  if (!Number.isSafeInteger(timeoutMs)) {
    return {
      ok: false,
      error: `--timeout-ms exceeds safe integer range: ${timeoutMsRaw}`,
    };
  }
  if (!positiveIntPattern.test(jobsRaw)) {
    return {
      ok: false,
      error: `--jobs must be a positive integer: ${jobsRaw}`,
    };
  }
  const jobsCount = Number(jobsRaw);
  if (!Number.isSafeInteger(jobsCount) || jobsCount > MAX_LIMITS_JOBS) {
    return {
      ok: false,
      error: `--jobs must be between 1 and ${String(MAX_LIMITS_JOBS)}: ${jobsRaw}`,
    };
  }

  let fileTimeoutMs: number | undefined;
  if (fileTimeoutMsRaw !== "") {
    if (!positiveIntPattern.test(fileTimeoutMsRaw)) {
      return {
        ok: false,
        error: `--file-timeout-ms must be a positive integer: ${fileTimeoutMsRaw}`,
      };
    }
    const parsedFileTimeoutMs = Number(fileTimeoutMsRaw);
    if (!Number.isSafeInteger(parsedFileTimeoutMs)) {
      return {
        ok: false,
        error: `--file-timeout-ms exceeds safe integer range: ${fileTimeoutMsRaw}`,
      };
    }
    fileTimeoutMs = parsedFileTimeoutMs;
  }

  let sample: number | undefined;
  if (sampleRaw !== "") {
    if (!positiveIntPattern.test(sampleRaw)) {
      return {
        ok: false,
        error: `--sample must be a positive integer: ${sampleRaw}`,
      };
    }
    const parsedSample = Number(sampleRaw);
    if (!Number.isSafeInteger(parsedSample)) {
      return {
        ok: false,
        error: `--sample exceeds safe integer range: ${sampleRaw}`,
      };
    }
    sample = parsedSample;
  }

  let maxCap: number | undefined;
  if (maxCapRaw !== "") {
    if (!positiveIntPattern.test(maxCapRaw)) {
      return {
        ok: false,
        error: `--max-cap must be a positive integer: ${maxCapRaw}`,
      };
    }
    const parsedCap = Number(maxCapRaw);
    if (!Number.isSafeInteger(parsedCap)) {
      return {
        ok: false,
        error: `--max-cap exceeds safe integer range: ${maxCapRaw}`,
      };
    }
    maxCap = parsedCap;
  }

  return {
    ok: true,
    help: false,
    value: {
      refBin,
      bin,
      repoFlag,
      outDirFlag,
      cacheDir,
      corpus,
      corpusDirFlag,
      roundDirFlag,
      roundArchiveFlag,
      files,
      sample,
      flags,
      maxCap,
      timeoutMs,
      fileTimeoutMs,
      jobs: jobsRaw,
      extraArgs,
      failOnRegression,
    },
  };
};

export const classifyLimitProbe = (options: {
  readonly exitCode: number | null;
  readonly timedOut: boolean;
  readonly stdoutSha256: string;
}): LimitProbeResult => {
  const outcome = classifyParityExit({
    exitCode: options.exitCode,
    timedOut: options.timedOut,
  });
  if (outcome === "accept") {
    return { status: "accept", stdoutSha256: options.stdoutSha256 };
  }
  if (outcome === "reject") {
    return { status: "limit_reject" };
  }
  return {
    status: "error",
    reason:
      outcome === "error" ? `exit_code_${String(options.exitCode)}` : outcome,
  };
};

const searchErrorResult = (
  limit: number,
  reason: string,
  probes: number
): LimitSearchResult => {
  if (reason === "budget_exceeded") {
    return {
      ok: false,
      reason: "budget_exceeded",
      detail: `limit ${String(limit)}: ${reason}`,
      probes,
    };
  }
  if (reason === "aborted") {
    return {
      ok: false,
      reason: "aborted",
      detail: `limit ${String(limit)}: ${reason}`,
      probes,
    };
  }
  return {
    ok: false,
    reason: "probe_error",
    detail: `limit ${String(limit)}: ${reason}`,
    probes,
  };
};

export const findMinAcceptedLimit = async (options: {
  readonly cap: number;
  readonly probe: (limit: number) => Promise<LimitProbeResult>;
}): Promise<LimitSearchResult> => {
  const { cap, probe } = options;
  if (!Number.isSafeInteger(cap) || cap < 1) {
    return {
      ok: false,
      reason: "invalid_cap",
      detail: `cap must be a positive safe integer, got ${String(cap)}`,
      probes: 0,
    };
  }

  let probes = 0;
  let lastReject = 0;
  let current = 1;
  let firstAccept: number | undefined;
  let acceptSha = "";

  for (;;) {
    const res = await probe(current);
    probes += 1;
    if (res.status === "error") {
      return searchErrorResult(current, res.reason, probes);
    }
    if (res.status === "accept") {
      firstAccept = current;
      acceptSha = res.stdoutSha256;
      break;
    }
    lastReject = current;
    if (current >= cap) {
      return {
        ok: false,
        reason: "cap_exceeded",
        detail: `rejected at cap ${String(cap)}`,
        probes,
      };
    }
    current = current > Math.floor(cap / 2) ? cap : current * 2;
  }

  let lo = lastReject;
  let hi = firstAccept;

  while (lo + 1 < hi) {
    const mid = lo + Math.floor((hi - lo) / 2);
    const res = await probe(mid);
    probes += 1;
    if (res.status === "error") {
      return searchErrorResult(mid, res.reason, probes);
    }
    if (res.status === "accept") {
      if (res.stdoutSha256 !== acceptSha) {
        return {
          ok: false,
          reason: "non_monotonic",
          detail: `stdout mismatch between limit ${String(hi)} and ${String(mid)}`,
          probes,
        };
      }
      hi = mid;
      acceptSha = res.stdoutSha256;
    } else {
      lo = mid;
    }
  }

  if (hi < cap) {
    const nextRes = await probe(hi + 1);
    probes += 1;
    if (nextRes.status === "error") {
      return searchErrorResult(hi + 1, nextRes.reason, probes);
    }
    if (nextRes.status === "limit_reject") {
      return {
        ok: false,
        reason: "non_monotonic",
        detail: `accepted at ${String(hi)} but rejected at ${String(hi + 1)}`,
        probes,
      };
    }
    if (nextRes.stdoutSha256 !== acceptSha) {
      return {
        ok: false,
        reason: "non_monotonic",
        detail: `stdout mismatch between limit ${String(hi)} and ${String(hi + 1)}`,
        probes,
      };
    }
  }

  return {
    ok: true,
    minAccepted: hi,
    stdoutSha256: acceptSha,
    probes,
  };
};

export const formatLimitRow = (row: LimitComparisonRow): string => {
  const refText = row.refMin === null ? "-" : String(row.refMin);
  const candText = row.candMin === null ? "-" : String(row.candMin);
  const deltaText = row.delta === null ? "-" : formatSigned(row.delta, 0);
  const statusText =
    row.detail === undefined || row.detail === ""
      ? row.status
      : `${row.status} (${row.detail})`;
  return Arr.join(
    [row.file, row.flag, refText, candText, deltaText, statusText],
    "\t"
  );
};

const failureStatusForSearch = (
  res: Extract<LimitSearchResult, { readonly ok: false }>
): "TIMEOUT" | "BUDGET" | "ERROR" => {
  if (res.reason === "budget_exceeded") return "BUDGET";
  if (res.reason === "probe_error" && Str.endsWith(": timeout")(res.detail)) {
    return "TIMEOUT";
  }
  return "ERROR";
};

export const compareLimits = async (options: {
  readonly files: ReadonlyArray<string>;
  readonly flags: ReadonlyArray<LimitFlag>;
  readonly caps?: Partial<Record<LimitFlag, number>>;
  readonly failOnRegression?: boolean;
  readonly jobs?: number;
  readonly fileTimeoutMs?: number;
  readonly isAborted?: () => boolean;
  readonly abortReason?: () => string | null;
  readonly onRow?: (row: LimitComparisonRow) => void;
  readonly probe: (req: {
    readonly side: RunLabel;
    readonly file: string;
    readonly flag: LimitFlag;
    readonly limit: number;
    readonly remainingFileMs?: number;
  }) => Promise<LimitProbeResult>;
}): Promise<LimitComparisonSummary> => {
  const failOnRegression = options.failOnRegression ?? true;
  const requestedJobs = options.jobs ?? 1;
  const workerCount = Num.clamp(requestedJobs, {
    minimum: 1,
    maximum: Math.max(1, options.files.length),
  });
  const fileTimeoutMs = options.fileTimeoutMs;
  const taggedRows: Array<{
    readonly fileIdx: number;
    readonly flagIdx: number;
    readonly row: LimitComparisonRow;
  }> = [];
  interface LimitRunState {
    checked: number;
    improved: number;
    same: number;
    regressed: number;
    timedOut: number;
    budgeted: number;
    errored: number;
    maxRegression: number;
    firstFailure: string | null;
    nextFileIndex: number;
    sawAborted: boolean;
  }
  const state: LimitRunState = {
    checked: 0,
    improved: 0,
    same: 0,
    regressed: 0,
    timedOut: 0,
    budgeted: 0,
    errored: 0,
    maxRegression: 0,
    firstFailure: null,
    nextFileIndex: 0,
    sawAborted: false,
  };
  const isRunAborted = (): boolean =>
    state.sawAborted || options.isAborted?.() === true;

  const recordRow = (
    fileIdx: number,
    flagIdx: number,
    row: LimitComparisonRow
  ): void => {
    taggedRows.push({ fileIdx, flagIdx, row });
    if (row.status === "IMPROVED") {
      state.checked += 1;
      state.improved += 1;
    } else if (row.status === "SAME") {
      state.checked += 1;
      state.same += 1;
    } else if (row.status === "REGRESSED") {
      state.checked += 1;
      state.regressed += 1;
      if (row.delta !== null && row.delta > state.maxRegression) {
        state.maxRegression = row.delta;
      }
    } else if (row.status === "TIMEOUT") {
      state.timedOut += 1;
      state.firstFailure ??= row.detail ?? `timeout ${row.file} --${row.flag}`;
    } else if (row.status === "BUDGET") {
      state.budgeted += 1;
      state.firstFailure ??= row.detail ?? `budget ${row.file} --${row.flag}`;
    } else {
      state.errored += 1;
      state.firstFailure ??= row.detail ?? `error ${row.file} --${row.flag}`;
    }
    options.onRow?.(row);
  };

  const runFile = async (fileIdx: number, file: string): Promise<void> => {
    const fileStarted = readMonotonicNanos();
    const deadlineNanos =
      fileTimeoutMs === undefined
        ? undefined
        : fileStarted + BigInt(fileTimeoutMs) * 1_000_000n;
    const isFileBudgetExpired = (): boolean =>
      deadlineNanos !== undefined && readMonotonicNanos() >= deadlineNanos;
    const getRemainingFileMs = (): number | undefined => {
      if (fileTimeoutMs === undefined) return undefined;
      const usedMs = elapsedMs(fileStarted, readMonotonicNanos());
      return Math.max(0, fileTimeoutMs - usedMs);
    };

    const guardedProbe = async (
      side: RunLabel,
      flag: LimitFlag,
      limit: number
    ): Promise<LimitProbeResult> => {
      if (isRunAborted()) {
        state.sawAborted = true;
        return { status: "error", reason: "aborted" };
      }
      const remainingFileMs = getRemainingFileMs();
      if (
        (remainingFileMs !== undefined && remainingFileMs <= 0) ||
        isFileBudgetExpired()
      ) {
        return { status: "error", reason: "budget_exceeded" };
      }
      const probeReq =
        remainingFileMs === undefined
          ? { side, file, flag, limit }
          : { side, file, flag, limit, remainingFileMs };
      const res = await options.probe(probeReq);
      if (
        isRunAborted() ||
        (res.status === "error" && res.reason === "aborted")
      ) {
        state.sawAborted = true;
        return { status: "error", reason: "aborted" };
      }
      if (isFileBudgetExpired()) {
        return { status: "error", reason: "budget_exceeded" };
      }
      return res;
    };

    for (let flagIdx = 0; flagIdx < options.flags.length; flagIdx += 1) {
      if (isRunAborted()) return;
      const flag = options.flags[flagIdx];
      if (flag === undefined) continue;
      const remainingBeforeFlag = getRemainingFileMs();
      if (
        (remainingBeforeFlag !== undefined && remainingBeforeFlag <= 0) ||
        isFileBudgetExpired()
      ) {
        recordRow(fileIdx, flagIdx, {
          file,
          flag,
          refMin: null,
          candMin: null,
          delta: null,
          status: "BUDGET",
          refProbes: 0,
          candProbes: 0,
          detail: `exceeded file_timeout_ms=${String(fileTimeoutMs)}`,
        });
        return;
      }

      const cap = options.caps?.[flag] ?? DEFAULT_LIMIT_CAPS[flag];
      const refRes = await findMinAcceptedLimit({
        cap,
        probe: (limit) => guardedProbe("ref", flag, limit),
      });
      if (!refRes.ok) {
        if (refRes.reason === "aborted" || isRunAborted()) {
          state.sawAborted = true;
          return;
        }
        const status = failureStatusForSearch(refRes);
        const detail =
          status === "BUDGET" && fileTimeoutMs !== undefined
            ? `ref ${file} --${flag}: exceeded file_timeout_ms=${String(fileTimeoutMs)}`
            : `ref ${file} --${flag}: ${refRes.reason} (${refRes.detail})`;
        recordRow(fileIdx, flagIdx, {
          file,
          flag,
          refMin: null,
          candMin: null,
          delta: null,
          status,
          refProbes: refRes.probes,
          candProbes: 0,
          detail,
        });
        if (status === "BUDGET" || status === "TIMEOUT") return;
        continue;
      }

      const candRes = await findMinAcceptedLimit({
        cap,
        probe: (limit) => guardedProbe("cand", flag, limit),
      });
      if (!candRes.ok) {
        if (candRes.reason === "aborted" || isRunAborted()) {
          state.sawAborted = true;
          return;
        }
        const status = failureStatusForSearch(candRes);
        const detail =
          status === "BUDGET" && fileTimeoutMs !== undefined
            ? `cand ${file} --${flag}: exceeded file_timeout_ms=${String(fileTimeoutMs)}`
            : `cand ${file} --${flag}: ${candRes.reason} (${candRes.detail})`;
        recordRow(fileIdx, flagIdx, {
          file,
          flag,
          refMin: refRes.minAccepted,
          candMin: null,
          delta: null,
          status,
          refProbes: refRes.probes,
          candProbes: candRes.probes,
          detail,
        });
        if (status === "BUDGET" || status === "TIMEOUT") return;
        continue;
      }

      if (candRes.minAccepted > refRes.minAccepted) {
        const refAtCand = await guardedProbe("ref", flag, candRes.minAccepted);
        if (isRunAborted()) return;
        if (refAtCand.status === "error") {
          if (refAtCand.reason === "aborted") {
            state.sawAborted = true;
            return;
          }
          let status: "TIMEOUT" | "BUDGET" | "ERROR" = "ERROR";
          if (refAtCand.reason === "budget_exceeded") {
            status = "BUDGET";
          } else if (refAtCand.reason === "timeout") {
            status = "TIMEOUT";
          }
          const detail =
            status === "BUDGET" && fileTimeoutMs !== undefined
              ? `ref ${file} --${flag}: exceeded file_timeout_ms=${String(fileTimeoutMs)}`
              : `ref ${file} --${flag}: probe_error (limit ${String(candRes.minAccepted)}: ${refAtCand.reason})`;
          recordRow(fileIdx, flagIdx, {
            file,
            flag,
            refMin: refRes.minAccepted,
            candMin: candRes.minAccepted,
            delta: candRes.minAccepted - refRes.minAccepted,
            status,
            refProbes: refRes.probes + 1,
            candProbes: candRes.probes,
            detail,
          });
          if (status === "BUDGET" || status === "TIMEOUT") return;
          continue;
        }
        if (refAtCand.status !== "accept") {
          recordRow(fileIdx, flagIdx, {
            file,
            flag,
            refMin: refRes.minAccepted,
            candMin: candRes.minAccepted,
            delta: candRes.minAccepted - refRes.minAccepted,
            status: "ERROR",
            refProbes: refRes.probes + 1,
            candProbes: candRes.probes,
            detail: `ref ${file} --${flag}: non_monotonic at cand_min=${String(candRes.minAccepted)}`,
          });
          continue;
        }
        if (refAtCand.stdoutSha256 !== candRes.stdoutSha256) {
          recordRow(fileIdx, flagIdx, {
            file,
            flag,
            refMin: refRes.minAccepted,
            candMin: candRes.minAccepted,
            delta: candRes.minAccepted - refRes.minAccepted,
            status: "ERROR",
            refProbes: refRes.probes + 1,
            candProbes: candRes.probes,
            detail: `stdout_mismatch ${file} --${flag} at cand_min=${String(candRes.minAccepted)}`,
          });
          continue;
        }
      }

      if (refRes.stdoutSha256 !== candRes.stdoutSha256) {
        recordRow(fileIdx, flagIdx, {
          file,
          flag,
          refMin: refRes.minAccepted,
          candMin: candRes.minAccepted,
          delta: candRes.minAccepted - refRes.minAccepted,
          status: "ERROR",
          refProbes: refRes.probes,
          candProbes: candRes.probes,
          detail: `stdout_mismatch ${file} --${flag} (ref_min=${String(refRes.minAccepted)}, cand_min=${String(candRes.minAccepted)})`,
        });
        continue;
      }

      const delta = candRes.minAccepted - refRes.minAccepted;
      let status: "IMPROVED" | "SAME" | "REGRESSED" = "SAME";
      if (delta < 0) {
        status = "IMPROVED";
      } else if (delta > 0) {
        status = "REGRESSED";
      }

      recordRow(fileIdx, flagIdx, {
        file,
        flag,
        refMin: refRes.minAccepted,
        candMin: candRes.minAccepted,
        delta,
        status,
        refProbes: refRes.probes,
        candProbes: candRes.probes,
      });
    }
  };

  const runWorker = async (): Promise<void> => {
    for (;;) {
      if (isRunAborted()) return;
      const idx = state.nextFileIndex;
      if (idx >= options.files.length) return;
      state.nextFileIndex += 1;
      const file = options.files[idx];
      if (file !== undefined) {
        await runFile(idx, file);
      }
    }
  };

  await Promise.all(Array.from({ length: workerCount }, () => runWorker()));

  const sortedRows = Arr.map(
    Arr.sort(
      taggedRows,
      Order.make(
        (
          a: {
            readonly fileIdx: number;
            readonly flagIdx: number;
            readonly row: LimitComparisonRow;
          },
          b: {
            readonly fileIdx: number;
            readonly flagIdx: number;
            readonly row: LimitComparisonRow;
          }
        ) => {
          if (a.fileIdx < b.fileIdx) return -1;
          if (a.fileIdx > b.fileIdx) return 1;
          if (a.flagIdx < b.flagIdx) return -1;
          if (a.flagIdx > b.flagIdx) return 1;
          return 0;
        }
      )
    ),
    (entry) => entry.row
  );

  const aborted = isRunAborted();
  const abortReason = aborted ? (options.abortReason?.() ?? "signal") : null;
  const ok =
    !aborted &&
    state.timedOut === 0 &&
    state.budgeted === 0 &&
    state.errored === 0 &&
    (!failOnRegression || state.regressed === 0);

  let failureReason: string | null = null;
  if (!ok) {
    if (aborted) {
      failureReason = `interrupted by ${abortReason ?? "signal"}`;
    } else if (state.firstFailure !== null) {
      const extras: Array<string> = [];
      if (state.timedOut > 0) {
        extras.push(`timed_out=${String(state.timedOut)}`);
      }
      if (state.budgeted > 0) {
        extras.push(`budgeted=${String(state.budgeted)}`);
      }
      if (state.errored > 0) {
        extras.push(`errors=${String(state.errored)}`);
      }
      if (failOnRegression && state.regressed > 0) {
        extras.push(`regressions=${String(state.regressed)}`);
      }
      failureReason =
        extras.length === 0
          ? state.firstFailure
          : `${state.firstFailure}; ${Arr.join(extras, " ")}`;
    } else {
      failureReason = `regressions=${String(state.regressed)} max_regression=${String(state.maxRegression)}`;
    }
  }

  return {
    checked: state.checked,
    improved: state.improved,
    same: state.same,
    regressed: state.regressed,
    timedOut: state.timedOut,
    budgeted: state.budgeted,
    errored: state.errored,
    aborted,
    maxRegression: state.maxRegression,
    ok,
    failureReason,
    rows: sortedRows,
  };
};

const formatDeltaPct = (row: {
  readonly ref: number;
  readonly cand: number;
  readonly deltaPct: number | null;
}): string => {
  if (row.deltaPct === null) {
    return row.cand > 0 ? "new" : "0.00%";
  }
  return `${formatSigned(row.deltaPct, 2)}%`;
};

const recordAndReportPerf = (options: {
  readonly perfCmd: ReadonlyArray<string>;
  readonly label: RunLabel;
  readonly targetBin: string;
  readonly corpus: string;
  readonly inputPath: string;
  readonly period: number;
  readonly event: string;
  readonly jobs: string;
  readonly extraArgs: ReadonlyArray<string>;
  readonly outFile: string;
  readonly errFile: string;
  readonly dataFile: string;
}): {
  readonly rc: number;
  readonly samples: ReadonlyArray<PerfSymbolSample>;
} => {
  writeFileSync(options.outFile, "");
  writeFileSync(options.errFile, "");
  const perfExe = options.perfCmd[0] ?? "";
  const perfPrefix = options.perfCmd.slice(1);
  const recordArgs = [
    ...perfPrefix,
    "record",
    "-c",
    String(options.period),
    "-e",
    options.event,
    "-o",
    options.dataFile,
    "--",
    options.targetBin,
    "--jobs",
    options.jobs,
    ...options.extraArgs,
    options.inputPath,
  ];
  const outFd = openSync(options.outFile, "w");
  const errFd = openSync(options.errFile, "w");
  let rc = 0;
  try {
    const res = spawnSync(perfExe, recordArgs, {
      stdio: ["ignore", outFd, errFd],
    });
    if (res.error) {
      return fail(
        `failed to execute perf record for ${options.label}/${options.corpus}: ${res.error.message}`
      );
    }
    rc = res.status ?? 1;
  } finally {
    closeSync(outFd);
    closeSync(errFd);
  }
  if (rc !== 0) {
    const errTail = Arr.takeRight(
      Str.split("\n")(readFileSync(options.errFile, "utf8")),
      20
    );
    return fail(
      `perf record failed for ${options.label}/${options.corpus} (exit ${String(rc)}):\n${Arr.join(errTail, "\n")}`
    );
  }

  const reportArgs = [
    ...perfPrefix,
    "report",
    "--stdio",
    "--no-children",
    "--percent-limit",
    "0",
    "--show-total-period",
    "-n",
    "-g",
    "none",
    "-i",
    options.dataFile,
  ];
  const reportRes = spawnSync(perfExe, reportArgs, {
    encoding: "utf8",
    stdio: ["ignore", "pipe", "pipe"],
    maxBuffer: 64 * 1024 * 1024,
  });
  if (reportRes.error) {
    return fail(
      `failed to execute perf report for ${options.label}/${options.corpus}: ${reportRes.error.message}`
    );
  }
  if ((reportRes.status ?? 1) !== 0) {
    return fail(
      `perf report failed for ${options.label}/${options.corpus} (exit ${String(reportRes.status ?? 1)}): ${reportRes.stderr}`
    );
  }
  const parsed = parsePerfReport(reportRes.stdout);
  if (!parsed.ok) {
    return fail(
      `failed to parse perf report for ${options.label}/${options.corpus}: ${parsed.error}`
    );
  }
  if (parsed.samples.length === 0) {
    return fail(
      `no perf samples extracted for ${options.label}/${options.corpus}`
    );
  }
  return { rc, samples: parsed.samples };
};

const runDiff = async (args: ReadonlyArray<string>): Promise<void> => {
  const parsed = parseDiffArgs(args);
  if (!parsed.ok) {
    process.stderr.write(`error: ${parsed.error}\n${diffUsage()}`);
    process.exit(2);
  }
  if (parsed.help) {
    process.stdout.write(diffUsage());
    return;
  }
  const opts = parsed.value;

  let bin = opts.bin;
  if (bin === "") {
    const paths = resolveBuildPaths({
      repoFlag: opts.repoFlag,
      outDirFlag: opts.outDirFlag,
      defaultRoot: root,
    });
    const host = readHostFromArena(paths.outDir);
    bin = join(paths.outDir, host, "release", "proofseam-kcheck");
  }
  bin = resolve(bin);
  if (!isExecutable(bin)) {
    return fail(`candidate binary is not executable: ${bin}`);
  }
  const refBin = resolve(opts.refBin);
  if (!isExecutable(refBin)) {
    return fail(`reference binary is not executable: ${refBin}`);
  }

  const inputs: Array<{ readonly name: string; readonly path: string }> = [];
  if (opts.explicitInputs.length > 0) {
    for (const entry of opts.explicitInputs) {
      if (!isReadableFile(entry.path)) {
        return fail(`missing corpus input ${entry.name}=${entry.path}`);
      }
      inputs.push(entry);
    }
  } else if (opts.corpus !== "") {
    const direct = resolve(opts.corpus);
    if (isReadableFile(direct)) {
      inputs.push({ name: basename(direct), path: direct });
    } else {
      const fromCache = join(opts.cacheDir, `${opts.corpus}.ndjson`);
      if (!isReadableFile(fromCache)) {
        return fail(
          `missing corpus file: ${opts.corpus} (checked ${fromCache})`
        );
      }
      inputs.push({ name: opts.corpus, path: fromCache });
    }
  } else {
    for (const name of Str.split(/[,\s]+/u)(opts.corpuses)) {
      if (name === "") continue;
      const inputPath = join(opts.cacheDir, `${name}.ndjson`);
      if (!isReadableFile(inputPath)) {
        return fail(`missing corpus file: ${inputPath}`);
      }
      inputs.push({ name, path: inputPath });
    }
  }
  if (inputs.length === 0) return fail("no corpora selected", 2);

  const perfCmd = resolvePerfCmd(opts.event);
  const [binSha, refSha] = await Promise.all([
    sha256File(bin),
    sha256File(refBin),
  ]);

  const work = mkdtempSync(join(tmpdir(), "arena-diff-"));
  try {
    process.stdout.write(`perf_cmd=${Arr.join(perfCmd, " ")}\n`);
    process.stdout.write(`event=${opts.event}\n`);
    process.stdout.write(`period=${String(opts.period)}\n`);
    process.stdout.write(`top=${String(opts.top)}\n`);
    process.stdout.write(`jobs=${opts.jobs}\n`);
    process.stdout.write(`bin=${bin}\n`);
    process.stdout.write(`bin_sha256=${binSha}\n`);
    process.stdout.write(`ref=${refBin}\n`);
    process.stdout.write(`ref_sha256=${refSha}\n`);

    for (const entry of inputs) {
      const refOut = join(work, `ref_${entry.name}.out`);
      const refErr = join(work, `ref_${entry.name}.err`);
      const refData = join(work, `ref_${entry.name}.perf.data`);
      const candOut = join(work, `cand_${entry.name}.out`);
      const candErr = join(work, `cand_${entry.name}.err`);
      const candData = join(work, `cand_${entry.name}.perf.data`);

      const refRun = recordAndReportPerf({
        perfCmd,
        label: "ref",
        targetBin: refBin,
        corpus: entry.name,
        inputPath: entry.path,
        period: opts.period,
        event: opts.event,
        jobs: opts.jobs,
        extraArgs: opts.extraArgs,
        outFile: refOut,
        errFile: refErr,
        dataFile: refData,
      });
      const candRun = recordAndReportPerf({
        perfCmd,
        label: "cand",
        targetBin: bin,
        corpus: entry.name,
        inputPath: entry.path,
        period: opts.period,
        event: opts.event,
        jobs: opts.jobs,
        extraArgs: opts.extraArgs,
        outFile: candOut,
        errFile: candErr,
        dataFile: candData,
      });

      if (!filesEqual(refOut, candOut)) {
        return fail(
          `stdout mismatch between ref and cand on corpus ${entry.name}`
        );
      }

      const summary = diffPerfSamples({
        refSamples: refRun.samples,
        candSamples: candRun.samples,
        top: opts.top,
      });

      process.stdout.write(`\n[corpus:${entry.name}]\n`);
      process.stdout.write(
        `total_ref=${String(summary.refTotal)} total_cand=${String(summary.candTotal)} total_delta=${formatSigned(summary.deltaTotal, 0)} total_delta_pct=${formatDeltaPct({ ref: summary.refTotal, cand: summary.candTotal, deltaPct: summary.deltaPctTotal })} symbols=${String(summary.totalSymbols)}\n`
      );
      process.stdout.write(
        "rank\tref\tcand\tdelta\tdelta_pct\tshare_pct\tsymbol\n"
      );
      for (let i = 0; i < summary.rows.length; i += 1) {
        const row = summary.rows[i];
        if (row === undefined) continue;
        process.stdout.write(
          Arr.join(
            [
              String(i + 1),
              String(row.ref),
              String(row.cand),
              formatSigned(row.delta, 0),
              formatDeltaPct(row),
              `${formatSigned(row.sharePct, 2)}%`,
              row.symbol,
            ],
            "\t"
          ) + "\n"
        );
      }
      process.stdout.write(
        Arr.join(
          [
            "TOTAL",
            String(summary.refTotal),
            String(summary.candTotal),
            formatSigned(summary.deltaTotal, 0),
            formatDeltaPct({
              ref: summary.refTotal,
              cand: summary.candTotal,
              deltaPct: summary.deltaPctTotal,
            }),
            `${formatSigned(summary.deltaPctTotal ?? 0, 2)}%`,
            "(all symbols)",
          ],
          "\t"
        ) + "\n"
      );
    }
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
};

const runLimits = async (args: ReadonlyArray<string>): Promise<void> => {
  const parsed = parseLimitsArgs(args);
  if (!parsed.ok) {
    process.stderr.write(`error: ${parsed.error}\n${limitsUsage()}`);
    process.exit(2);
  }
  if (parsed.help) {
    process.stdout.write(limitsUsage());
    return;
  }
  const opts = parsed.value;

  let bin = opts.bin;
  if (bin === "") {
    const paths = resolveBuildPaths({
      repoFlag: opts.repoFlag,
      outDirFlag: opts.outDirFlag,
      defaultRoot: root,
    });
    const host = readHostFromArena(paths.outDir);
    bin = join(paths.outDir, host, "release", "proofseam-kcheck");
  }
  bin = resolve(bin);
  if (!isExecutable(bin)) {
    return fail(`candidate binary is not executable: ${bin}`);
  }
  const refBin = resolve(opts.refBin);
  if (!isExecutable(refBin)) {
    return fail(`reference binary is not executable: ${refBin}`);
  }

  const exitWithError = (message: string, code = 1): void => {
    process.stderr.write(`error: ${message}\n`);
    process.exitCode = code;
  };

  const throwCorpusError = (message: string): never => {
    throw CorpusError.make({ message });
  };

  let work: string | undefined;
  try {
    const selectedFiles: Array<string> = [];

    if (opts.files.length > 0) {
      for (const item of opts.files) {
        const resolved = resolve(item);
        if (!isReadableFile(resolved)) {
          exitWithError(`file is not readable: ${resolved}`);
          return;
        }
        selectedFiles.push(resolved);
      }
    } else if (opts.corpusDirFlag !== "") {
      const resolvedDir = resolve(opts.corpusDirFlag);
      if (!isReadableDir(resolvedDir)) {
        exitWithError(`--corpus-dir is not readable: ${resolvedDir}`);
        return;
      }
      const loaded = await loadCorpusCases(
        resolvedDir,
        basename(resolvedDir),
        undefined,
        throwCorpusError
      );
      for (const item of loaded.cases) {
        if (item.expected === "accept") selectedFiles.push(item.fullPath);
      }
    } else {
      const mode = opts.corpus === "" ? "all" : opts.corpus;
      const shaSumsPath = join(opts.cacheDir, "SHA256SUMS");
      const expectedSums = isReadableNonEmptyFile(shaSumsPath)
        ? parseSha256Sums(readFileSync(shaSumsPath, "utf8"))
        : new Map<string, string>();

      const addCorpusFromCache = async (
        name: "arena" | typeof DEFAULT_ROUND_NAME,
        required: boolean
      ): Promise<boolean> => {
        const dirFlag = name === DEFAULT_ROUND_NAME ? opts.roundDirFlag : "";
        const archiveFlag =
          name === DEFAULT_ROUND_NAME ? opts.roundArchiveFlag : "";
        const targetDir =
          dirFlag !== "" ? resolve(dirFlag) : join(opts.cacheDir, name);
        const archivePath =
          archiveFlag !== ""
            ? resolve(archiveFlag)
            : join(
                opts.cacheDir,
                name === "arena"
                  ? PINNED_ARENA_TARBALL
                  : `${DEFAULT_ROUND_NAME}.tar.gz`
              );
        const hasDir = isReadableDir(targetDir);
        const hasArchive = isReadableNonEmptyFile(archivePath);
        if (!hasDir && !hasArchive) {
          if (required) {
            exitWithError(
              `corpus ${name} not found (checked ${targetDir} and ${archivePath})`
            );
            return false;
          }
          return true;
        }
        if (hasArchive) {
          await verifyArchiveDigest(
            archivePath,
            expectedSums,
            name === "arena" ? PINNED_ARENA_TARBALL_SHA256 : undefined,
            name,
            throwCorpusError
          );
        }
        let dirPath = targetDir;
        if (!hasDir) {
          work ??= mkdtempSync(join(tmpdir(), "arena-limits-"));
          dirPath = join(work, name);
          extractTarArchive(archivePath, dirPath, throwCorpusError);
        }
        const loaded = await loadCorpusCases(
          dirPath,
          name,
          name === "arena" ? PINNED_ARENA_COUNTS : undefined,
          throwCorpusError
        );
        for (const item of loaded.cases) {
          if (item.expected === "accept") selectedFiles.push(item.fullPath);
        }
        return true;
      };

      if (mode === "arena") {
        if (!(await addCorpusFromCache("arena", true))) return;
      } else if (mode === DEFAULT_ROUND_NAME) {
        if (!(await addCorpusFromCache(DEFAULT_ROUND_NAME, true))) return;
      } else if (mode === "all") {
        if (!(await addCorpusFromCache("arena", true))) return;
        if (!(await addCorpusFromCache(DEFAULT_ROUND_NAME, false))) return;
      } else {
        const resolved = resolve(mode);
        if (isReadableFile(resolved)) {
          selectedFiles.push(resolved);
        } else if (isReadableDir(resolved)) {
          const loaded = await loadCorpusCases(
            resolved,
            basename(resolved),
            undefined,
            throwCorpusError
          );
          for (const item of loaded.cases) {
            if (item.expected === "accept") selectedFiles.push(item.fullPath);
          }
        } else {
          exitWithError(
            `unknown --corpus value (expected arena, ${DEFAULT_ROUND_NAME}, all, or readable path): ${mode}`,
            2
          );
          return;
        }
      }
    }

    const sortedUnique = Arr.sort([...new Set(selectedFiles)], Str.Order);
    if (sortedUnique.length === 0) {
      exitWithError("no files selected for limits check", 2);
      return;
    }
    const finalFiles =
      opts.sample === undefined || opts.sample >= sortedUnique.length
        ? sortedUnique
        : sortedUnique.slice(0, opts.sample);

    const caps: Partial<Record<LimitFlag, number>> =
      opts.maxCap === undefined
        ? {}
        : {
            "max-steps": opts.maxCap,
            "max-depth": opts.maxCap,
            "max-nodes": opts.maxCap,
          };

    const jobsCount = Number(opts.jobs);
    const effectiveFileTimeoutMs =
      opts.fileTimeoutMs ??
      (opts.sample !== undefined ? DEFAULT_SAMPLE_FILE_TIMEOUT_MS : undefined);

    process.stdout.write(`bin=${bin}\n`);
    process.stdout.write(`ref=${refBin}\n`);
    process.stdout.write(`files=${String(finalFiles.length)}\n`);
    process.stdout.write(`flags=${Arr.join(opts.flags, ",")}\n`);
    process.stdout.write(`jobs=${opts.jobs}\n`);
    process.stdout.write(`timeout_ms=${String(opts.timeoutMs)}\n`);
    process.stdout.write(
      `file_timeout_ms=${effectiveFileTimeoutMs === undefined ? "none" : String(effectiveFileTimeoutMs)}\n`
    );
    process.stdout.write(
      `fail_on_regression=${String(opts.failOnRegression)}\n`
    );
    process.stdout.write("file\tflag\tref\tcand\tdelta\tstatus\n");

    const tracker = createChildTracker();
    const onSigint = (): void => {
      tracker.abort("SIGINT");
    };
    const onSigterm = (): void => {
      tracker.abort("SIGTERM");
    };
    process.on("SIGINT", onSigint);
    process.on("SIGTERM", onSigterm);

    let summary: LimitComparisonSummary;
    try {
      summary = await compareLimits({
        files: finalFiles,
        flags: opts.flags,
        caps,
        failOnRegression: opts.failOnRegression,
        jobs: jobsCount,
        ...(effectiveFileTimeoutMs === undefined
          ? {}
          : { fileTimeoutMs: effectiveFileTimeoutMs }),
        isAborted: tracker.isAborted,
        abortReason: tracker.reason,
        onRow: (row) => {
          process.stdout.write(`${formatLimitRow(row)}\n`);
        },
        probe: async ({ side, file, flag, limit, remainingFileMs }) => {
          if (tracker.isAborted()) {
            return { status: "error", reason: "aborted" };
          }
          if (remainingFileMs !== undefined && remainingFileMs <= 0) {
            return { status: "error", reason: "budget_exceeded" };
          }
          const hitFileBudget =
            remainingFileMs !== undefined && remainingFileMs < opts.timeoutMs;
          const effectiveTimeoutMs =
            remainingFileMs === undefined
              ? opts.timeoutMs
              : Math.min(opts.timeoutMs, remainingFileMs);
          const targetBin = side === "ref" ? refBin : bin;
          const result = await runOneParityCase({
            bin: targetBin,
            casePath: basename(file),
            fullPath: file,
            expected: "accept",
            flags: [
              ...opts.extraArgs,
              "--jobs",
              "1",
              `--${flag}`,
              String(limit),
            ],
            timeoutMs: effectiveTimeoutMs,
            tracker,
          });
          if (tracker.isAborted()) {
            return { status: "error", reason: "aborted" };
          }
          if (result.outcome === "timeout" && hitFileBudget) {
            return { status: "error", reason: "budget_exceeded" };
          }
          return classifyLimitProbe({
            exitCode: result.exitCode,
            timedOut: result.outcome === "timeout",
            stdoutSha256: result.stdoutSha256,
          });
        },
      });
    } finally {
      process.off("SIGINT", onSigint);
      process.off("SIGTERM", onSigterm);
    }

    process.stdout.write(
      `checked=${String(summary.checked)} improved=${String(summary.improved)} same=${String(summary.same)} regressed=${String(summary.regressed)} max_regression=${String(summary.maxRegression)} timed_out=${String(summary.timedOut)} budgeted=${String(summary.budgeted)} errors=${String(summary.errored)}\n`
    );
    process.stdout.write(
      `status=${summary.ok ? "ok" : `fail (${summary.failureReason ?? "unknown"})`}\n`
    );

    if (summary.aborted) {
      const reason = tracker.reason();
      process.exitCode = reason === "SIGTERM" ? 143 : 130;
      return;
    }
    if (!summary.ok) {
      process.exitCode = 1;
      return;
    }
  } catch (err) {
    if (Schema.is(CorpusError)(err)) {
      exitWithError(err.message);
      return;
    }
    throw err;
  } finally {
    if (work !== undefined) {
      rmSync(work, { recursive: true, force: true });
    }
  }
};

const usage = (): string =>
  "usage: arena-kcheck <build|run|measure|compare|parity|diff|limits> [options...]\n";

const main = async (): Promise<void> => {
  const argv = process.argv.slice(2);
  const command = argv[0];
  const rest = argv.slice(1);

  if (command === "build") {
    await runBuild(rest);
  } else if (command === "run") {
    runArena(rest);
  } else if (command === "measure") {
    await runMeasureOrCompare("measure", rest);
  } else if (command === "compare") {
    await runMeasureOrCompare("compare", rest);
  } else if (command === "parity") {
    await runParity(rest);
  } else if (command === "diff") {
    await runDiff(rest);
  } else if (command === "limits") {
    await runLimits(rest);
  } else if (command === "-h" || command === "--help") {
    process.stdout.write(usage());
  } else {
    process.stderr.write(usage());
    process.exit(2);
  }
};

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
  await main();
}
