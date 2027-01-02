import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { runtimeOps } from "./runtime.ts";
import type { BuildCliOptions, ParseResult, TargetCpu } from "./types.ts";

const DEFAULT_TARGET_CPU: TargetCpu = "native";

export const buildUsage = (): string =>
  "usage: arena-kcheck build [--repo <dir>] [--out-dir <dir>] [--init <path>] [--std <path>] [--corpus <path>]... [--rustflags <flags>]... [--reuse-instrumented[=<path>]] [--target-cpu <portable|x86-64-v3|native>] [--parallel-train|--serial-train] [--allow-axiom <name>]... [--strict-axioms] [init.ndjson] [std.ndjson]\n";

const parseTargetCpuResult = (
  raw: string
):
  | { readonly ok: true; readonly value: TargetCpu }
  | { readonly ok: false; readonly error: string } => {
  if (raw === "portable" || raw === "x86-64-v3" || raw === "native") {
    return { ok: true, value: raw };
  }
  return {
    ok: false,
    error: `invalid --target-cpu value: ${raw} (expected portable, x86-64-v3, or native)`,
  };
};

const CONTROL_CHAR_PATTERN = /[\0\r\n]/u;

const validateRustflagsFragment = (
  raw: string
):
  | { readonly ok: true; readonly value: string }
  | { readonly ok: false; readonly error: string } => {
  if (CONTROL_CHAR_PATTERN.test(raw)) {
    return {
      ok: false,
      error: "--rustflags must not contain NUL or newline characters",
    };
  }
  const trimmed = Str.trim(raw);
  if (trimmed === "") {
    return { ok: false, error: "--rustflags must be non-empty" };
  }
  return { ok: true, value: trimmed };
};

const validateCorpusValue = (
  raw: string
):
  | { readonly ok: true; readonly value: string }
  | { readonly ok: false; readonly error: string } => {
  if (CONTROL_CHAR_PATTERN.test(raw)) {
    return {
      ok: false,
      error: "--corpus must not contain NUL or newline characters",
    };
  }
  const trimmed = Str.trim(raw);
  if (trimmed === "") {
    return { ok: false, error: "--corpus must be non-empty" };
  }
  return { ok: true, value: raw };
};

const BUILD_CLI_OPTIONS = new Set<string>([
  "-h",
  "--help",
  "--",
  "--repo",
  "--out-dir",
  "--init",
  "--std",
  "--corpus",
  "--rustflags",
  "--reuse-instrumented",
  "--target-cpu",
  "--parallel-train",
  "--serial-train",
  "--allow-axiom",
  "--strict-axioms",
]);

const BUILD_CLI_OPTION_PREFIXES: ReadonlyArray<string> = [
  "--corpus=",
  "--rustflags=",
  "--reuse-instrumented=",
];

const isBuildCliOption = (raw: string): boolean => {
  const trimmed = Str.trim(raw);
  if (BUILD_CLI_OPTIONS.has(trimmed)) return true;
  return Arr.some(BUILD_CLI_OPTION_PREFIXES, (prefix) =>
    Str.startsWith(prefix)(trimmed)
  );
};

const readBuildArgValue = (
  args: ReadonlyArray<string>,
  index: number,
  flag: string
):
  | { readonly ok: true; readonly value: string }
  | { readonly ok: false; readonly error: string } => {
  const val = runtimeOps.readArgValue(args, index, flag);
  if (!val.ok) return val;
  if (isBuildCliOption(val.value)) {
    return {
      ok: false,
      error: `${flag} requires a value before option ${val.value}`,
    };
  }
  return val;
};

export const parseBuildArgs = (
  args: ReadonlyArray<string>
): ParseResult<BuildCliOptions> => {
  let repoFlag = "";
  let outDirFlag = "";
  let initPath = "";
  let stdPath = "";
  const corpora: Array<string> = [];
  const rustflagsParts: Array<string> = [];
  let targetCpu: TargetCpu = DEFAULT_TARGET_CPU;
  let reuseInstrumented = false;
  let reuseInstrumentedPath = "";
  let parallelTrain = true;
  const trainArgs: Array<string> = [];
  const positional: Array<string> = [];

  for (let i = 0; i < args.length; i += 1) {
    const arg = args[i] ?? "";
    if (arg === "-h" || arg === "--help") {
      return { ok: true, help: true };
    }
    if (arg === "--") {
      for (let j = i + 1; j < args.length; j += 1) {
        const item = args[j];
        if (item !== undefined) positional.push(item);
      }
      break;
    }
    if (arg === "--repo") {
      const val = readBuildArgValue(args, i, arg);
      if (!val.ok) return val;
      repoFlag = val.value;
      i += 1;
    } else if (arg === "--out-dir") {
      const val = readBuildArgValue(args, i, arg);
      if (!val.ok) return val;
      outDirFlag = val.value;
      i += 1;
    } else if (arg === "--init") {
      const val = readBuildArgValue(args, i, arg);
      if (!val.ok) return val;
      initPath = val.value;
      i += 1;
    } else if (arg === "--std") {
      const val = readBuildArgValue(args, i, arg);
      if (!val.ok) return val;
      stdPath = val.value;
      i += 1;
    } else if (arg === "--corpus") {
      const val = readBuildArgValue(args, i, arg);
      if (!val.ok) return val;
      const checked = validateCorpusValue(val.value);
      if (!checked.ok) return checked;
      corpora.push(checked.value);
      i += 1;
    } else if (Str.startsWith("--corpus=")(arg)) {
      const checked = validateCorpusValue(Str.slice("--corpus=".length)(arg));
      if (!checked.ok) return checked;
      corpora.push(checked.value);
    } else if (arg === "--rustflags") {
      const val = readBuildArgValue(args, i, arg);
      if (!val.ok) return val;
      const checked = validateRustflagsFragment(val.value);
      if (!checked.ok) return checked;
      rustflagsParts.push(checked.value);
      i += 1;
    } else if (Str.startsWith("--rustflags=")(arg)) {
      const checked = validateRustflagsFragment(
        Str.slice("--rustflags=".length)(arg)
      );
      if (!checked.ok) return checked;
      rustflagsParts.push(checked.value);
    } else if (arg === "--reuse-instrumented") {
      reuseInstrumented = true;
    } else if (Str.startsWith("--reuse-instrumented=")(arg)) {
      const rawPath = Str.slice("--reuse-instrumented=".length)(arg);
      if (CONTROL_CHAR_PATTERN.test(rawPath) || Str.trim(rawPath) === "") {
        return {
          ok: false,
          error: "--reuse-instrumented= requires a valid non-empty path",
        };
      }
      if (reuseInstrumentedPath !== "" && reuseInstrumentedPath !== rawPath) {
        return {
          ok: false,
          error: `conflicting --reuse-instrumented paths: ${reuseInstrumentedPath} vs ${rawPath}`,
        };
      }
      reuseInstrumented = true;
      reuseInstrumentedPath = rawPath;
    } else if (arg === "--target-cpu") {
      const val = readBuildArgValue(args, i, arg);
      if (!val.ok) return val;
      const parsedCpu = parseTargetCpuResult(val.value);
      if (!parsedCpu.ok) return parsedCpu;
      targetCpu = parsedCpu.value;
      i += 1;
    } else if (arg === "--parallel-train") {
      parallelTrain = true;
    } else if (arg === "--serial-train") {
      parallelTrain = false;
    } else if (arg === "--allow-axiom") {
      const val = readBuildArgValue(args, i, arg);
      if (!val.ok) return val;
      trainArgs.push("--allow-axiom", val.value);
      i += 1;
    } else if (arg === "--strict-axioms") {
      trainArgs.push("--strict-axioms");
    } else if (Str.startsWith("-")(arg)) {
      return { ok: false, error: `unknown option: ${arg}` };
    } else {
      positional.push(arg);
    }
  }

  if (positional.length > 2) {
    return {
      ok: false,
      error:
        "too many positional arguments (expected at most [init.ndjson] [std.ndjson])",
    };
  }
  if (
    corpora.length > 0 &&
    (initPath !== "" || stdPath !== "" || positional.length > 0)
  ) {
    return {
      ok: false,
      error:
        "cannot combine --corpus with --init, --std, or positional corpus arguments",
    };
  }

  return {
    ok: true,
    help: false,
    value: {
      repoFlag,
      outDirFlag,
      initPath,
      stdPath,
      corpora,
      targetCpu,
      extraRustflags: Arr.join(rustflagsParts, " "),
      reuseInstrumented,
      reuseInstrumentedPath,
      parallelTrain,
      trainArgs,
      positional,
    },
  };
};
