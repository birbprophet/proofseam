import { spawn, spawnSync } from "node:child_process";
import { readdirSync, statSync } from "node:fs";
import { join } from "node:path";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { resolveBuildPaths, ROOT, runtimeOps } from "./runtime.ts";
import type { TargetCpu, TrainerResult } from "./types.ts";

const defaultTargetCpu: TargetCpu = "native";

const targetCpuFlags: Record<TargetCpu, string> = {
  portable: "",
  "x86-64-v3": "-C target-cpu=x86-64-v3",
  native: "-C target-cpu=native",
};

const parseTargetCpu = (raw: string): TargetCpu => {
  if (raw === "portable" || raw === "x86-64-v3" || raw === "native") return raw;
  return runtimeOps.fail(
    `invalid --target-cpu value: ${raw} (expected portable, x86-64-v3, or native)`,
    2
  );
};

const runUsage = (): string =>
  "usage: arena-kcheck run [--repo <dir>] [--out-dir <dir>] [--hugetlb] [--] [kcheck-args...]\n";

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
    const sysrootProfdata = join(
      sysroot,
      "lib",
      "rustlib",
      host,
      "bin",
      "llvm-profdata"
    );
    candidate = runtimeOps.isExecutable(sysrootProfdata)
      ? sysrootProfdata
      : runtimeOps.findOnPath("llvm-profdata");
  }
  if (candidate === undefined)
    return runtimeOps.fail(
      "llvm-profdata not found (install rustup component llvm-tools or set LLVM_PROFDATA)"
    );
  const versionRes = runtimeOps.capture(candidate, ["--version"], cwd);
  if (versionRes.status !== 0)
    return runtimeOps.fail(
      `llvm-profdata --version failed: ${versionRes.stderr}`
    );
  const version = Str.trim(versionRes.stdout);
  if (!Str.includes(`LLVM version ${expectedLlvm}`)(version))
    return runtimeOps.fail(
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

const PGO_SELECT_FLAG = "-C llvm-args=-pgo-instr-select=false";

const pgoCodegenFlags = (targetCpu: TargetCpu): string =>
  joinFlags(targetCpuFlags[targetCpu], PGO_SELECT_FLAG);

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

const TRAIN_JOBS = { init: "1", std: "1", parallel: "4" } as const;

const runTrainer = (options: {
  readonly label: keyof typeof TRAIN_JOBS;
  readonly trainer: string;
  readonly trainArgs: ReadonlyArray<string>;
  readonly inputPath: string;
  readonly rawDir: string;
  readonly prefix: string;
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
            TRAIN_JOBS[options.label],
            ...options.trainArgs,
            options.inputPath,
          ],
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
        label: options.label,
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
  defaultTargetCpu,
  pgoCodegenFlags,
  parseTargetCpu,
  resolveProfdata,
  collectProfrawFiles,
  joinFlags,
  readGitHead,
  runTrainer,
  emitTrainerOutput,
  runArena,
};
