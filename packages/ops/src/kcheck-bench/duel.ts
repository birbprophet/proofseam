import { spawnSync } from "node:child_process";
import {
  closeSync,
  existsSync,
  mkdtempSync,
  openSync,
  readdirSync,
  readFileSync,
  rmSync,
  statSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import * as Arr from "effect/Array";
import * as Clock from "effect/Clock";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { kcheckBenchFsArgsOps } from "./fs-args.ts";
import { kcheckBenchMetricsOps } from "./metrics.ts";
import {
  type ActiveProfiler,
  type DuelOptions,
  type DuelPairMeasurement,
  type DuelRole,
  type DuelRunnerDeps,
  type DuelSummary,
  PERF_EVENTS,
  type ProfilerKind,
  type TrialMeasurement,
} from "./schemas.ts";

const tryPerfBinary = (candidate: string): boolean => {
  if (!kcheckBenchFsArgsOps.isExecutableFile(candidate)) return false;
  const res = spawnSync(
    candidate,
    ["stat", "-x,", "-e", PERF_EVENTS, "--", "/bin/true"],
    { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"], timeout: 10_000 }
  );
  if (res.error || res.status !== 0) return false;
  return Result.isSuccess(
    kcheckBenchMetricsOps.parsePerfStatOutput(res.stderr)
  );
};

const resolvePerfExecutable = (): string | undefined => {
  const override = kcheckBenchFsArgsOps.readEnv("PERF");
  if (override !== "") {
    return tryPerfBinary(override) ? override : undefined;
  }
  const onPath = kcheckBenchFsArgsOps.findOnPath("perf");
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
  const override = kcheckBenchFsArgsOps.readEnv("VALGRIND");
  if (override !== "") {
    return kcheckBenchFsArgsOps.isExecutableFile(override)
      ? override
      : undefined;
  }
  return kcheckBenchFsArgsOps.findOnPath("valgrind");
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

    const hasUsrBinTime =
      kcheckBenchFsArgsOps.isExecutableFile("/usr/bin/time");
    const pythonExe = kcheckBenchFsArgsOps.findOnPath("python3");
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
    const stdoutSha256 = kcheckBenchFsArgsOps.sha256Bytes(stdoutBuf);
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

    const profText = kcheckBenchFsArgsOps.readUtf8File(profFile);
    if (Result.isFailure(profText)) return Result.fail(profText.failure);

    const counters: Result.Result<
      { readonly instructions: number; readonly cycles: number | null },
      string
    > =
      input.profiler === "perf"
        ? kcheckBenchMetricsOps.parsePerfStatOutput(profText.success)
        : kcheckBenchMetricsOps.parseCachegrindOutput(profText.success);
    if (Result.isFailure(counters)) return Result.fail(counters.failure);

    const rusage =
      rusageMode === "time"
        ? Result.flatMap(
            kcheckBenchFsArgsOps.readUtf8File(timeFile),
            kcheckBenchMetricsOps.parseTimeVerboseOutput
          )
        : Result.flatMap(
            kcheckBenchFsArgsOps.readUtf8File(rusageFile),
            kcheckBenchMetricsOps.parseRusageOutput
          );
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

const runDuel = (input: {
  readonly options: DuelOptions;
  readonly deps?: DuelRunnerDeps;
}): Effect.Effect<DuelSummary, string> =>
  Effect.suspend(() => {
    const { options } = input;
    const deps = input.deps ?? {};
    const result = Result.gen(function* () {
      const bins = yield* kcheckBenchMetricsOps.validateDuelBinaries({
        baselinePath: options.baselinePath,
        candidatePath: options.candidatePath,
      });
      yield* kcheckBenchFsArgsOps.rejectPathTraversal(options.inputPath);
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
        deps.readMeminfo ??
        (() => kcheckBenchFsArgsOps.readUtf8File("/proc/meminfo"));
      let availableMemMib = options.minAvailableMemMib;
      if (options.minAvailableMemMib > 0) {
        const memText = yield* readMeminfo();
        const memKib =
          yield* kcheckBenchMetricsOps.parseMemAvailableKib(memText);
        availableMemMib = memKib / 1024;
      }

      yield* kcheckBenchMetricsOps.checkDuelSafetyPolicy({
        concurrency: options.concurrency,
        inputSizeBytes,
        largeInputThresholdBytes: options.largeInputThresholdBytes,
        availableMemMib,
        minAvailableMemMib: options.minAvailableMemMib,
      });

      const probeProfiler = deps.probeProfiler ?? defaultProbeProfiler;
      const profiler = yield* probeProfiler(options.profiler);
      const schedule = yield* kcheckBenchMetricsOps.buildInterleavedSchedule(
        options.pairs
      );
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
          const validTrial =
            yield* kcheckBenchMetricsOps.validateTrialMeasurement({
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

      const summary =
        yield* kcheckBenchMetricsOps.summarizeDuelPairs(pairResults);
      if (!summary.stdoutMatchedAllPairs) {
        return yield* Result.fail(
          "baseline and candidate produced different stdout digests across duel pairs"
        );
      }
      return summary;
    });
    return Effect.fromResult(result);
  });

const formatSignedPct = (pct: number): string =>
  `${pct >= 0 ? "+" : ""}${pct.toFixed(2)}%`;

const formatDuelSummary = (summary: DuelSummary): string => {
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

export const kcheckBenchDuelOps = {
  formatDuelSummary,
  runDuel,
};
