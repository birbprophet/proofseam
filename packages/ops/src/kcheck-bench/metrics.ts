import { realpathSync } from "node:fs";
import { resolve } from "node:path";

import { parseStrictJson } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { kcheckBenchFsArgsOps } from "./fs-args.ts";
import {
  type CachegrindCounters,
  type DuelPairMeasurement,
  type DuelRole,
  type DuelSummary,
  kcheckBenchSchemaOps,
  type MetricDeltaSummary,
  type PerfStatCounters,
  type RusageMetrics,
  type TrialMeasurement,
} from "./schemas.ts";

const parseMemAvailableKib = (
  meminfo: string
): Result.Result<number, string> => {
  const match = kcheckBenchSchemaOps.MEM_AVAILABLE_RE.exec(meminfo);
  const raw = match?.[1];
  if (raw === undefined || !kcheckBenchSchemaOps.UNSIGNED_INT_RE.test(raw)) {
    return Result.fail("MemAvailable not found in /proc/meminfo");
  }
  const value = Number(raw);
  if (!Number.isSafeInteger(value) || value < 0) {
    return Result.fail(`invalid MemAvailable value: ${raw}`);
  }
  return Result.succeed(value);
};

const checkDuelSafetyPolicy = (input: {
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

const validateDuelBinaries = (input: {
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
    yield* kcheckBenchFsArgsOps.rejectPathTraversal(input.baselinePath);
    yield* kcheckBenchFsArgsOps.rejectPathTraversal(input.candidatePath);
    if (!kcheckBenchFsArgsOps.isExecutableFile(input.baselinePath)) {
      return yield* Result.fail(
        `baseline binary is missing or not executable: ${input.baselinePath}`
      );
    }
    if (!kcheckBenchFsArgsOps.isExecutableFile(input.candidatePath)) {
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
    const baselineSha256 =
      yield* kcheckBenchFsArgsOps.sha256File(baselineRealPath);
    const candidateSha256 =
      yield* kcheckBenchFsArgsOps.sha256File(candidateRealPath);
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

const buildInterleavedSchedule = (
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

const parsePerfStatOutput = (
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
    if (!kcheckBenchSchemaOps.UNSIGNED_INT_RE.test(rawValue)) {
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

const parseCachegrindOutput = (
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
      if (!kcheckBenchSchemaOps.UNSIGNED_INT_RE.test(first)) {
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
  const hms = kcheckBenchSchemaOps.WALL_HMS_RE.exec(trimmed);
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
  const ms = kcheckBenchSchemaOps.WALL_MS_RE.exec(trimmed);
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

const parseTimeVerboseOutput = (
  content: string
): Result.Result<RusageMetrics, string> =>
  Result.gen(function* () {
    const rssMatch = kcheckBenchSchemaOps.TIME_RSS_RE.exec(content);
    const rssRaw = rssMatch?.[1];
    if (
      rssRaw === undefined ||
      !kcheckBenchSchemaOps.UNSIGNED_INT_RE.test(rssRaw)
    ) {
      return yield* Result.fail(
        "missing Maximum resident set size in time -v output"
      );
    }
    const peakRssKib = Number(rssRaw);
    if (!Number.isSafeInteger(peakRssKib) || peakRssKib < 0) {
      return yield* Result.fail(`invalid peak RSS value: ${rssRaw}`);
    }
    const wallMatch = kcheckBenchSchemaOps.TIME_WALL_RE.exec(content);
    const wallRaw = wallMatch?.[1];
    if (wallRaw === undefined) {
      return yield* Result.fail(
        "missing Elapsed wall clock time in time -v output"
      );
    }
    const wallSeconds = yield* parseWallClockString(wallRaw);
    return { wallSeconds, peakRssKib };
  });

const parseRusageOutput = (
  rawJson: string
): Result.Result<RusageMetrics, string> =>
  Result.gen(function* () {
    const parsed = yield* Result.mapError(
      parseStrictJson(rawJson),
      ({ message }) => `invalid rusage JSON: ${message}`
    );
    return yield* Result.mapError(
      kcheckBenchSchemaOps.decodeRusageMetrics(parsed),
      ({ message }) => `invalid rusage metrics: ${message}`
    );
  });

const validateTrialMeasurement = (input: {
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

const computeMedian = (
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
  const sorted = Arr.sort(values, kcheckBenchFsArgsOps.numberOrder);
  const mid = Math.floor(sorted.length / 2);
  const median =
    sorted.length % 2 === 1
      ? (sorted[mid] ?? 0)
      : ((sorted[mid - 1] ?? 0) + (sorted[mid] ?? 0)) / 2;
  return Result.succeed(median);
};

const computeMetricDelta = (input: {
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
    const baseSorted = Arr.sort(baseline, kcheckBenchFsArgsOps.numberOrder);
    const candSorted = Arr.sort(candidate, kcheckBenchFsArgsOps.numberOrder);
    const deltaSorted = Arr.sort(deltas, kcheckBenchFsArgsOps.numberOrder);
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

const summarizeDuelPairs = (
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

export const kcheckBenchMetricsOps = {
  buildInterleavedSchedule,
  checkDuelSafetyPolicy,
  computeMedian,
  computeMetricDelta,
  parseCachegrindOutput,
  parseMemAvailableKib,
  parsePerfStatOutput,
  parseRusageOutput,
  parseTimeVerboseOutput,
  summarizeDuelPairs,
  validateDuelBinaries,
  validateTrialMeasurement,
};
