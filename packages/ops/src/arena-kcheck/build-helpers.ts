import { spawn, spawnSync } from "node:child_process";
import { readdirSync, realpathSync, statSync } from "node:fs";
import { join, relative } from "node:path";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { resolveBuildPaths, ROOT, runtimeOps } from "./runtime.ts";
import type { TargetCpu, TrainerResult, TrainTask } from "./types.ts";

const targetCpuFlags: Record<TargetCpu, string> = {
  portable: "",
  "x86-64-v3": "-C target-cpu=x86-64-v3",
  native: "-C target-cpu=native",
};

const runUsage = (): string =>
  "usage: arena-kcheck run [--repo <dir>] [--out-dir <dir>] [--hugetlb] [--] [kcheck-args...]\n";

const LLVM_TOOLS_COMPONENT = "llvm-tools";
const LLVM_TOOLS_INSTALL_CMD = "rustup component add llvm-tools";

const formatMissingLlvmToolsError = (
  sysrootProfdata: string,
  detail = ""
): string => {
  const base = `missing Rust toolchain component '${LLVM_TOOLS_COMPONENT}' (${sysrootProfdata} not found); run \`${LLVM_TOOLS_INSTALL_CMD}\` or set LLVM_PROFDATA`;
  return detail === "" ? base : `${base}\n${detail}`;
};

const LLVM_VERSION_LINE_PATTERN = /\bLLVM version[ \t]+([^\s]+)/u;

const matchesExpectedLlvmVersion = (
  versionOutput: string,
  expectedLlvm: string
): boolean => {
  const expected = Str.trim(expectedLlvm);
  if (expected === "") return false;
  for (const line of Str.split("\n")(versionOutput)) {
    const match = LLVM_VERSION_LINE_PATTERN.exec(line);
    if (match === null) continue;
    const found = match[1] ?? "";
    if (found === expected || Str.startsWith(`${expected}-rust-`)(found)) {
      return true;
    }
  }
  return false;
};

const resolveProfdata = (
  host: string,
  expectedLlvm: string,
  cwd: string
): {
  readonly path: string;
  readonly version: string;
} => {
  const override = runtimeOps.readEnv("LLVM_PROFDATA");
  let candidate: string | undefined;
  let missingSysrootProfdata = "";
  if (override !== "") {
    if (!runtimeOps.isExecutable(override))
      return runtimeOps.fail(`LLVM_PROFDATA is not executable: ${override}`);
    candidate = override;
  } else {
    const sysrootRes = runtimeOps.capture("rustc", ["--print", "sysroot"], cwd);
    if (sysrootRes.status !== 0)
      return runtimeOps.fail(
        `rustc --print sysroot failed: ${sysrootRes.stderr}`
      );
    const sysroot = Str.trim(sysrootRes.stdout);
    if (sysroot === "")
      return runtimeOps.fail("rustc --print sysroot returned empty path");
    const sysrootProfdata = join(
      sysroot,
      "lib",
      "rustlib",
      host,
      "bin",
      "llvm-profdata"
    );
    if (runtimeOps.isExecutable(sysrootProfdata)) {
      candidate = sysrootProfdata;
    } else {
      missingSysrootProfdata = sysrootProfdata;
      candidate = runtimeOps.findOnPath("llvm-profdata");
    }
  }
  if (candidate === undefined) {
    return runtimeOps.fail(formatMissingLlvmToolsError(missingSysrootProfdata));
  }
  const versionRes = runtimeOps.capture(candidate, ["--version"], cwd);
  if (versionRes.status !== 0) {
    if (missingSysrootProfdata !== "") {
      return runtimeOps.fail(
        formatMissingLlvmToolsError(
          missingSysrootProfdata,
          `fallback llvm-profdata --version failed (${candidate}): ${versionRes.stderr}`
        )
      );
    }
    return runtimeOps.fail(
      `llvm-profdata --version failed: ${versionRes.stderr}`
    );
  }
  const version = Str.trim(versionRes.stdout);
  if (!matchesExpectedLlvmVersion(version, expectedLlvm)) {
    if (missingSysrootProfdata !== "") {
      return runtimeOps.fail(
        formatMissingLlvmToolsError(
          missingSysrootProfdata,
          `fallback llvm-profdata (${candidate}) version does not match rustc LLVM version ${expectedLlvm}: ${version}`
        )
      );
    }
    return runtimeOps.fail(
      `llvm-profdata version does not match rustc LLVM version ${expectedLlvm}:\n${version}`
    );
  }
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

const joinFlags = (base: string, extra: string): string => {
  const left = Str.trim(base);
  const right = Str.trim(extra);
  if (left === "") return right;
  if (right === "") return left;
  return `${left} ${right}`;
};

const PGO_SELECT_FLAG = "-C llvm-args=-pgo-instr-select=false";

const pgoCodegenFlags = (targetCpu: TargetCpu, extraRustflags = ""): string =>
  joinFlags(
    joinFlags(targetCpuFlags[targetCpu], PGO_SELECT_FLAG),
    extraRustflags
  );

const instrumentedBinaryPath = (outDir: string, host: string): string =>
  join(outDir, "instrumented", host, "release", "proofseam-kcheck");

const collectNdjsonInDir = (
  baseDir: string,
  currentDir = baseDir
): ReadonlyArray<string> => {
  const collected: Array<string> = [];
  for (const entry of readdirSync(currentDir, { withFileTypes: true })) {
    const full = join(currentDir, entry.name);
    if (entry.isDirectory()) {
      for (const child of collectNdjsonInDir(baseDir, full))
        collected.push(child);
    } else if (
      entry.isFile() &&
      Str.endsWith(".ndjson")(entry.name) &&
      runtimeOps.isReadableNonEmptyFile(full)
    ) {
      collected.push(Str.replaceAll("\\", "/")(relative(baseDir, full)));
    }
  }
  return Arr.sort(collected, Str.Order);
};

const resolveCustomCorpora = (
  corpora: ReadonlyArray<string>
): ReadonlyArray<string> => {
  const resolved: Array<string> = [];
  const seen = new Set<string>();
  const addReal = (real: string): void => {
    if (seen.has(real)) {
      return runtimeOps.fail(`duplicate corpus input: ${real}`);
    }
    seen.add(real);
    resolved.push(real);
  };
  for (const entry of corpora) {
    if (runtimeOps.isReadableNonEmptyFile(entry)) {
      addReal(realpathSync(entry));
    } else if (runtimeOps.isReadableDir(entry)) {
      const relFiles = collectNdjsonInDir(entry);
      if (relFiles.length === 0) {
        return runtimeOps.fail(
          `corpus directory contains no readable non-empty .ndjson files: ${entry}`
        );
      }
      for (const rel of relFiles) {
        addReal(realpathSync(join(entry, rel)));
      }
    } else {
      return runtimeOps.fail(
        `corpus input must be a readable non-empty file or directory: ${entry}`
      );
    }
  }
  return resolved;
};

const buildCustomTrainTasks = (
  corpusFiles: ReadonlyArray<string>
): ReadonlyArray<TrainTask> => {
  const tasks: Array<TrainTask> = [];
  for (const [idx, inputPath] of corpusFiles.entries()) {
    const tag = `corpus-${String(idx)}`;
    tasks.push(
      {
        label: `${tag}-serial`,
        jobs: "1",
        inputPath,
        prefix: `${tag}-serial-`,
      },
      {
        label: `${tag}-parallel`,
        jobs: "4",
        inputPath,
        prefix: `${tag}-parallel-`,
      }
    );
  }
  return tasks;
};

const HUGETLB_TUNABLE = "glibc.malloc.hugetlb";

const hugetlbTunables = (current: string): string =>
  Arr.join(
    [
      ...Arr.filter(
        Str.split(":")(current),
        (entry) => entry !== "" && !Str.startsWith(`${HUGETLB_TUNABLE}=`)(entry)
      ),
      `${HUGETLB_TUNABLE}=1`,
    ],
    ":"
  );

const readGitHead = (repoDir: string): string => {
  const res = spawnSync("git", ["-C", repoDir, "rev-parse", "HEAD"], {
    encoding: "utf8",
    stdio: ["ignore", "pipe", "ignore"],
  });
  if (res.error || res.status !== 0) return "unknown";
  return Str.trim(res.stdout);
};

const runTrainer = (options: {
  readonly task: TrainTask;
  readonly trainer: string;
  readonly trainArgs: ReadonlyArray<string>;
  readonly rawDir: string;
}): Promise<TrainerResult> => {
  const baseEnv = { ...process.env };
  return Effect.runPromise(
    Effect.gen(function* () {
      const started = runtimeOps.readMonotonicNanos();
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
          [
            "--jobs",
            options.task.jobs,
            ...options.trainArgs,
            options.task.inputPath,
          ],
          {
            env: {
              ...baseEnv,
              LLVM_PROFILE_FILE: join(
                options.rawDir,
                `${options.task.prefix}%p-%m.profraw`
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
              stdout: runtimeOps.decodeUtf8Strict(Buffer.concat(stdoutChunks)),
              stderr: runtimeOps.decodeUtf8Strict(Buffer.concat(stderrChunks)),
              errorMessage: err.message,
            })
          );
        });
        child.on("close", (code, signal) => {
          resume(
            Effect.succeed({
              status: code ?? 1,
              stdout: runtimeOps.decodeUtf8Strict(Buffer.concat(stdoutChunks)),
              stderr: runtimeOps.decodeUtf8Strict(Buffer.concat(stderrChunks)),
              errorMessage:
                signal === null ? "" : `terminated by signal ${signal}`,
            })
          );
        });
        return Effect.sync(() => {
          child.kill("SIGKILL");
        });
      });
      const finished = runtimeOps.readMonotonicNanos();
      return {
        label: options.task.label,
        ...result,
        durationMs: runtimeOps.elapsedMs(started, finished),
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

const runArena = (args: ReadonlyArray<string>): void => {
  let repoFlag = "";
  let outDirFlag = "";
  let hugetlb = false;
  const kcheckArgs: Array<string> = [];
  let sawSeparator = false;

  for (let i = 0; i < args.length; i += 1) {
    const arg = args[i] ?? "";
    if (!sawSeparator && arg === "--repo") {
      repoFlag = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (!sawSeparator && arg === "--out-dir") {
      outDirFlag = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (!sawSeparator && arg === "--hugetlb") {
      hugetlb = true;
    } else if (!sawSeparator && (arg === "-h" || arg === "--help")) {
      process.stdout.write(runUsage());
      return;
    } else if (!sawSeparator && arg === "--") {
      sawSeparator = true;
    } else {
      kcheckArgs.push(arg);
    }
  }

  const paths = resolveBuildPaths({ repoFlag, outDirFlag, defaultRoot: ROOT });
  const host = runtimeOps.readHostFromArena(paths.outDir);
  const bin = join(paths.outDir, host, "release", "proofseam-kcheck");
  if (!runtimeOps.isExecutable(bin))
    return runtimeOps.fail(`missing executable arena binary: ${bin}`);
  if (hugetlb && !Str.endsWith("-linux-gnu")(host))
    return runtimeOps.fail(
      `--hugetlb requires a Linux glibc host, found ${host}`,
      2
    );

  const hasJobs = Arr.some(
    kcheckArgs,
    (arg) => arg === "--jobs" || Str.startsWith("--jobs=")(arg)
  );
  const finalArgs = hasJobs ? kcheckArgs : ["--jobs", "1", ...kcheckArgs];
  const env = hugetlb
    ? {
        ...process.env,
        GLIBC_TUNABLES: hugetlbTunables(runtimeOps.readEnv("GLIBC_TUNABLES")),
      }
    : process.env;
  const res = spawnSync(bin, finalArgs, { env, stdio: "inherit" });
  if (res.error)
    return runtimeOps.fail(`failed to execute ${bin}: ${res.error.message}`);
  process.exit(res.status ?? 1);
};

export const buildHelperOps = {
  formatMissingLlvmToolsError,
  matchesExpectedLlvmVersion,
  pgoCodegenFlags,
  instrumentedBinaryPath,
  resolveProfdata,
  collectProfrawFiles,
  resolveCustomCorpora,
  buildCustomTrainTasks,
  joinFlags,
  readGitHead,
  runTrainer,
  emitTrainerOutput,
  runArena,
};
