import { homedir } from "node:os";
import { join } from "node:path";

import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { runtimeOps } from "./runtime.ts";
import {
  DEFAULT_LIMIT_FLAGS,
  DEFAULT_SAMPLE_FILE_TIMEOUT_MS,
  DEFAULT_TIMEOUT_MS,
  type LimitFlag,
  type LimitsCliOptions,
  MAX_LIMITS_JOBS,
  type ParseResult,
  POSITIVE_INT_PATTERN,
} from "./types.ts";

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

const isForwardedJobsArg = (arg: string): boolean =>
  arg === "-j" ||
  arg === "--jobs" ||
  Str.startsWith("-j")(arg) ||
  Str.startsWith("--jobs=")(arg);

export const resolveLimitsFileTimeoutMs = (options: {
  readonly fileTimeoutMs: number | undefined;
  readonly sample: number | undefined;
  readonly timeoutMs: number;
}): number | undefined => {
  if (options.fileTimeoutMs !== undefined) {
    return options.fileTimeoutMs;
  }
  if (options.sample === undefined) {
    return undefined;
  }
  return Math.max(DEFAULT_SAMPLE_FILE_TIMEOUT_MS, options.timeoutMs);
};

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
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      refBin = val.value;
      i += 1;
    } else if (arg === "--bin") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      bin = val.value;
      i += 1;
    } else if (arg === "--repo") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      repoFlag = val.value;
      i += 1;
    } else if (arg === "--out-dir") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      outDirFlag = val.value;
      i += 1;
    } else if (arg === "--cache-dir") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      cacheDir = val.value;
      i += 1;
    } else if (arg === "--corpus") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      corpus = val.value;
      i += 1;
    } else if (arg === "--corpus-dir") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      corpusDirFlag = val.value;
      i += 1;
    } else if (arg === "--round-dir") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      roundDirFlag = val.value;
      i += 1;
    } else if (arg === "--round-archive") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      roundArchiveFlag = val.value;
      i += 1;
    } else if (arg === "--files") {
      const first = runtimeOps.readArgValue(args, i, arg);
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
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      sampleRaw = val.value;
      i += 1;
    } else if (arg === "--flags") {
      const val = runtimeOps.readArgValue(args, i, arg);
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
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      maxCapRaw = val.value;
      i += 1;
    } else if (arg === "--timeout-ms") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      timeoutMsRaw = val.value;
      i += 1;
    } else if (arg === "--file-timeout-ms") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      fileTimeoutMsRaw = val.value;
      i += 1;
    } else if (arg === "--jobs") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      jobsRaw = val.value;
      i += 1;
    } else if (arg === "--allow-axiom") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      extraArgs.push("--allow-axiom", val.value);
      i += 1;
    } else if (arg === "--strict-axioms") {
      extraArgs.push("--strict-axioms");
    } else if (arg === "--extra-arg") {
      const val = runtimeOps.readArgValue(args, i, arg);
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
  if (!POSITIVE_INT_PATTERN.test(timeoutMsRaw)) {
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
  if (!POSITIVE_INT_PATTERN.test(jobsRaw)) {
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
    if (!POSITIVE_INT_PATTERN.test(fileTimeoutMsRaw)) {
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
    if (!POSITIVE_INT_PATTERN.test(sampleRaw)) {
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
    if (!POSITIVE_INT_PATTERN.test(maxCapRaw)) {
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
