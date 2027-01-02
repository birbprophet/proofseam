import { spawnSync } from "node:child_process";
import {
  copyFileSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  realpathSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { cpus, homedir, tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";

import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import { buildUsage, parseBuildArgs } from "./args-build.ts";
import { buildHelperOps } from "./build-helpers.ts";
import { resolveBuildPaths, ROOT, runtimeOps } from "./runtime.ts";
import { countProfileWarnings } from "./stats-parity.ts";
import { HOST_PATTERN, type TrainerResult, type TrainTask } from "./types.ts";

interface ResolvedTrainingPlan {
  readonly mode: "default" | "custom";
  readonly tasks: ReadonlyArray<TrainTask>;
  readonly initReal: string;
  readonly stdReal: string;
  readonly corpusFiles: ReadonlyArray<string>;
}

const resolveTrainingPlan = (options: {
  readonly corpora: ReadonlyArray<string>;
  readonly initPath: string;
  readonly stdPath: string;
  readonly positional: ReadonlyArray<string>;
}): ResolvedTrainingPlan => {
  if (options.corpora.length > 0) {
    const corpusFiles = buildHelperOps.resolveCustomCorpora(options.corpora);
    return {
      mode: "custom",
      tasks: buildHelperOps.buildCustomTrainTasks(corpusFiles),
      initReal: "",
      stdReal: "",
      corpusFiles,
    };
  }
  const defaultCache = join(homedir(), "kcheck-bench-cache");
  const initPath =
    options.initPath !== ""
      ? options.initPath
      : (options.positional[0] ??
        runtimeOps.readEnv("INIT", join(defaultCache, "init.ndjson")));
  const stdPath =
    options.stdPath !== ""
      ? options.stdPath
      : (options.positional[1] ??
        runtimeOps.readEnv("STD", join(defaultCache, "std.ndjson")));

  if (!runtimeOps.isReadableNonEmptyFile(initPath))
    return runtimeOps.fail(
      `INIT input must be a readable non-empty file: ${initPath}`
    );
  if (!runtimeOps.isReadableNonEmptyFile(stdPath))
    return runtimeOps.fail(
      `STD input must be a readable non-empty file: ${stdPath}`
    );

  const initReal = realpathSync(initPath);
  const stdReal = realpathSync(stdPath);
  if (initReal === stdReal)
    return runtimeOps.fail(`INIT and STD must be distinct files: ${initReal}`);

  return {
    mode: "default",
    tasks: [
      { label: "init", jobs: "1", inputPath: initReal, prefix: "init-" },
      { label: "std", jobs: "1", inputPath: stdReal, prefix: "std-" },
      { label: "parallel", jobs: "4", inputPath: stdReal, prefix: "parallel-" },
    ],
    initReal,
    stdReal,
    corpusFiles: [initReal, stdReal],
  };
};

const runTrainTasks = async (options: {
  readonly parallelTrain: boolean;
  readonly tasks: ReadonlyArray<TrainTask>;
  readonly trainer: string;
  readonly trainArgs: ReadonlyArray<string>;
  readonly rawDir: string;
}): Promise<ReadonlyArray<TrainerResult>> => {
  if (options.parallelTrain) {
    return Promise.all(
      Arr.map(options.tasks, (task) =>
        buildHelperOps.runTrainer({
          task,
          trainer: options.trainer,
          trainArgs: options.trainArgs,
          rawDir: options.rawDir,
        })
      )
    );
  }
  const results: Array<TrainerResult> = [];
  for (const task of options.tasks) {
    results.push(
      await buildHelperOps.runTrainer({
        task,
        trainer: options.trainer,
        trainArgs: options.trainArgs,
        rawDir: options.rawDir,
      })
    );
  }
  return results;
};

const prepareInstrumentedTrainer = (options: {
  readonly reuseInstrumented: boolean;
  readonly reuseInstrumentedPath: string;
  readonly outDir: string;
  readonly host: string;
  readonly rustDir: string;
  readonly genDir: string;
  readonly rawDir: string;
  readonly buildArgs: ReadonlyArray<string>;
  readonly profileEnv: NodeJS.ProcessEnv;
  readonly codegenFlags: string;
}): {
  readonly trainer: string;
  readonly instrumentedBinary: string;
} => {
  const persistedTrainer = buildHelperOps.instrumentedBinaryPath(
    options.outDir,
    options.host
  );
  if (options.reuseInstrumented) {
    const candidate =
      options.reuseInstrumentedPath !== ""
        ? resolve(options.reuseInstrumentedPath)
        : persistedTrainer;
    if (!runtimeOps.isExecutable(candidate)) {
      return runtimeOps.fail(
        `cannot reuse instrumented binary (not found or not executable): ${candidate} (run without --reuse-instrumented first or pass --reuse-instrumented=<path>)`
      );
    }
    const real = realpathSync(candidate);
    return { trainer: real, instrumentedBinary: real };
  }

  const genRes = spawnSync("cargo", [...options.buildArgs], {
    cwd: options.rustDir,
    env: {
      ...options.profileEnv,
      CARGO_TARGET_DIR: options.genDir,
      RUSTFLAGS: buildHelperOps.joinFlags(
        options.codegenFlags,
        `-C profile-generate=${options.rawDir}`
      ),
    },
    stdio: "inherit",
  });
  if (genRes.error || genRes.status !== 0)
    return runtimeOps.fail("PGO instrumentation build failed");

  const trainer = join(
    options.genDir,
    options.host,
    "release",
    "proofseam-kcheck"
  );
  if (!runtimeOps.isExecutable(trainer))
    return runtimeOps.fail(`instrumented trainer binary missing: ${trainer}`);

  mkdirSync(dirname(persistedTrainer), { recursive: true });
  rmSync(persistedTrainer, { force: true });
  copyFileSync(trainer, persistedTrainer);
  if (!runtimeOps.isExecutable(persistedTrainer))
    return runtimeOps.fail(
      `persisted instrumented binary is not executable: ${persistedTrainer}`
    );

  return {
    trainer,
    instrumentedBinary: realpathSync(persistedTrainer),
  };
};

const runBuild = async (args: ReadonlyArray<string>): Promise<void> => {
  const parsed = parseBuildArgs(args);
  if (!parsed.ok) {
    process.stderr.write(`error: ${parsed.error}\n${buildUsage()}`);
    process.exit(2);
  }
  if (parsed.help) {
    process.stdout.write(buildUsage());
    return;
  }
  const opts = parsed.value;

  const paths = resolveBuildPaths({
    repoFlag: opts.repoFlag,
    outDirFlag: opts.outDirFlag,
    defaultRoot: ROOT,
  });
  if (!runtimeOps.isReadableFile(join(paths.rustDir, "Cargo.toml")))
    return runtimeOps.fail(
      `missing Rust workspace Cargo.toml in ${paths.rustDir}`
    );

  const plan = resolveTrainingPlan({
    corpora: opts.corpora,
    initPath: opts.initPath,
    stdPath: opts.stdPath,
    positional: opts.positional,
  });

  const rustcVvRes = runtimeOps.capture("rustc", ["-vV"], paths.repoDir);
  if (rustcVvRes.status !== 0)
    return runtimeOps.fail(`rustc -vV failed: ${rustcVvRes.stderr}`);
  const rustcVv = Str.trim(rustcVvRes.stdout);
  const lines = Str.split("\n")(rustcVv);
  const hostLine = Arr.findFirst(lines, Str.startsWith("host: "));
  const host = Option.isSome(hostLine)
    ? Str.trim(Str.slice("host: ".length)(hostLine.value))
    : "";
  if (host === "" || !HOST_PATTERN.test(host))
    return runtimeOps.fail("unable to determine valid rustc host triple");

  const llvmLine = Arr.findFirst(lines, Str.startsWith("LLVM version: "));
  const llvm = Option.isSome(llvmLine)
    ? Str.trim(Str.slice("LLVM version: ".length)(llvmLine.value))
    : "";
  if (llvm === "")
    return runtimeOps.fail("unable to determine rustc LLVM version");

  const profdata = buildHelperOps.resolveProfdata(host, llvm, paths.repoDir);
  const work = mkdtempSync(join(tmpdir(), "arena-kcheck-"));
  try {
    if (/\s/u.test(work))
      return runtimeOps.fail(
        `temporary directory path contains whitespace: ${work}`
      );

    const rawDir = join(work, "raw");
    const genDir = join(work, "gen");
    mkdirSync(rawDir, { recursive: true });
    mkdirSync(paths.outDir, { recursive: true });

    const profileEnv: NodeJS.ProcessEnv = {
      ...process.env,
      CARGO_PROFILE_RELEASE_PANIC: "abort",
      CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS: "true",
      CARGO_PROFILE_RELEASE_LTO: "fat",
      CARGO_PROFILE_RELEASE_CODEGEN_UNITS: "1",
      CARGO_PROFILE_RELEASE_OPT_LEVEL: "3",
    };

    const codegenFlags = buildHelperOps.pgoCodegenFlags(
      opts.targetCpu,
      opts.extraRustflags
    );
    const buildArgs = [
      "build",
      "--locked",
      "--release",
      "--target",
      host,
      "-p",
      "proofseam-kcheck",
    ];

    const prepared = prepareInstrumentedTrainer({
      reuseInstrumented: opts.reuseInstrumented,
      reuseInstrumentedPath: opts.reuseInstrumentedPath,
      outDir: paths.outDir,
      host,
      rustDir: paths.rustDir,
      genDir,
      rawDir,
      buildArgs,
      profileEnv,
      codegenFlags,
    });

    const trainStarted = runtimeOps.readMonotonicNanos();
    const trainResults = await runTrainTasks({
      parallelTrain: opts.parallelTrain,
      tasks: plan.tasks,
      trainer: prepared.trainer,
      trainArgs: opts.trainArgs,
      rawDir,
    });
    const trainFinished = runtimeOps.readMonotonicNanos();
    const trainTotalMs = runtimeOps.elapsedMs(trainStarted, trainFinished);

    for (const res of trainResults) {
      buildHelperOps.emitTrainerOutput(res);
    }

    for (const res of trainResults) {
      if (res.status !== 0 || res.errorMessage !== "") {
        return runtimeOps.fail(`${res.label} PGO training run failed`);
      }
    }

    const profrawCounts: Array<{
      readonly label: string;
      readonly count: number;
    }> = [];
    for (const task of plan.tasks) {
      const files = buildHelperOps.collectProfrawFiles(rawDir, task.prefix);
      if (files.length === 0) {
        return runtimeOps.fail(
          `no non-empty ${task.label} profile data generated`
        );
      }
      profrawCounts.push({ label: task.label, count: files.length });
    }

    const allRaw = Arr.map(
      Arr.sort(
        Arr.filter(readdirSync(rawDir), Str.endsWith(".profraw")),
        Str.Order
      ),
      (entry) => join(rawDir, entry)
    );
    const mergedPath = join(work, "merged.profdata");
    const mergeRes = runtimeOps.capture(
      profdata.path,
      ["merge", "-o", mergedPath, ...allRaw],
      paths.repoDir
    );
    if (mergeRes.stderr !== "") process.stderr.write(mergeRes.stderr);
    if (mergeRes.status !== 0)
      return runtimeOps.fail(`llvm-profdata merge failed: ${mergeRes.stderr}`);
    if (!runtimeOps.isReadableNonEmptyFile(mergedPath))
      return runtimeOps.fail("merged profdata is empty");

    const mergeWarnings = countProfileWarnings(mergeRes.stderr);

    const [profdataSha256, ...corpusHashes] = await Promise.all([
      runtimeOps.sha256File(mergedPath),
      ...Arr.map(plan.corpusFiles, (file) => runtimeOps.sha256File(file)),
    ]);

    const useRes = runtimeOps.capture("cargo", buildArgs, paths.rustDir, {
      ...profileEnv,
      CARGO_TARGET_DIR: paths.outDir,
      RUSTFLAGS: buildHelperOps.joinFlags(
        codegenFlags,
        `-C profile-use=${mergedPath}`
      ),
    });
    if (useRes.stderr !== "") process.stderr.write(useRes.stderr);
    if (useRes.stdout !== "") process.stdout.write(useRes.stdout);
    if (useRes.status !== 0)
      return runtimeOps.fail("PGO profile-use build failed");

    const profileWarnings = countProfileWarnings(useRes.stderr);

    const bin = join(paths.outDir, host, "release", "proofseam-kcheck");
    if (!runtimeOps.isExecutable(bin))
      return runtimeOps.fail(`arena binary missing: ${bin}`);

    const binarySha256 = await runtimeOps.sha256File(bin);
    const cpuModel = cpus()[0]?.model ?? "unknown";
    const gitHead = buildHelperOps.readGitHead(paths.repoDir);

    writeFileSync(join(paths.outDir, "host"), `${host}\n`, "utf8");
    const corpusInfoLines =
      plan.mode === "default"
        ? [
            `init_path=${plan.initReal}`,
            `init_sha256=${corpusHashes[0] ?? ""}`,
            `std_path=${plan.stdReal}`,
            `std_sha256=${corpusHashes[1] ?? ""}`,
          ]
        : Arr.flatMap(plan.corpusFiles, (file, idx) => [
            `corpus_${String(idx)}_path=${file}`,
            `corpus_${String(idx)}_sha256=${corpusHashes[idx] ?? ""}`,
          ]);

    const infoLines = [
      `repo_dir=${paths.repoDir}`,
      `git_head=${gitHead}`,
      `out_dir=${paths.outDir}`,
      `host=${host}`,
      `cpu_model=${cpuModel}`,
      `target_cpu=${opts.targetCpu}`,
      `extra_rustflags=${opts.extraRustflags}`,
      `rustflags=${codegenFlags}`,
      `instrumented_reused=${opts.reuseInstrumented ? "true" : "false"}`,
      `instrumented_binary=${prepared.instrumentedBinary}`,
      `corpus_mode=${plan.mode}`,
      `train_mode=${opts.parallelTrain ? "parallel" : "serial"}`,
      ...Arr.map(
        trainResults,
        (res) =>
          `train_${Str.replaceAll("-", "_")(res.label)}_ms=${String(res.durationMs)}`
      ),
      `train_total_ms=${String(trainTotalMs)}`,
      `train_args=${Arr.join(opts.trainArgs, " ")}`,
      ...Arr.map(
        profrawCounts,
        (entry) =>
          `profraw_${Str.replaceAll("-", "_")(entry.label)}_count=${String(entry.count)}`
      ),
      "profile_panic=abort",
      "profile_overflow_checks=true",
      "profile_lto=fat",
      "profile_codegen_units=1",
      "profile_opt_level=3",
      `llvm_profdata=${profdata.path}`,
      `llvm_profdata_version=${Str.trim(Str.replaceAll(/\n/gu, " ")(profdata.version))}`,
      ...corpusInfoLines,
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

export const buildCmdOps = {
  runBuild,
  runArena: buildHelperOps.runArena,
};
