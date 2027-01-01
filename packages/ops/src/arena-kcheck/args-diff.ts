import { homedir } from "node:os";
import { join } from "node:path";

import * as Option from "effect/Option";
import * as Str from "effect/String";

import { runtimeOps } from "./runtime.ts";
import {
  DEFAULT_DIFF_EVENT,
  DEFAULT_DIFF_PERIOD,
  DEFAULT_DIFF_TOP,
  type DiffCliOptions,
  type ParseResult,
  POSITIVE_INT_PATTERN,
} from "./types.ts";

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
    } else if (arg === "--corpuses") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      corpuses = val.value;
      i += 1;
    } else if (arg === "--corpus") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      corpus = val.value;
      i += 1;
    } else if (arg === "--input") {
      const val = runtimeOps.readArgValue(args, i, arg);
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
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      periodRaw = val.value;
      i += 1;
    } else if (arg === "--event") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      event = val.value;
      i += 1;
    } else if (arg === "--top") {
      const val = runtimeOps.readArgValue(args, i, arg);
      if (!val.ok) return val;
      topRaw = val.value;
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
    } else if (arg === "--parse-only") {
      extraArgs.push("--parse-only");
    } else if (arg === "--extra-arg") {
      const val = runtimeOps.readArgValue(args, i, arg);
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
  if (!POSITIVE_INT_PATTERN.test(periodRaw)) {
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
  if (!POSITIVE_INT_PATTERN.test(topRaw)) {
    return { ok: false, error: `--top must be a positive integer: ${topRaw}` };
  }
  const top = Number(topRaw);
  if (!Number.isSafeInteger(top)) {
    return { ok: false, error: `--top exceeds safe integer range: ${topRaw}` };
  }
  if (!POSITIVE_INT_PATTERN.test(jobsRaw)) {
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
