import { spawnSync } from "node:child_process";
import {
  mkdirSync,
  mkdtempSync,
  readdirSync,
  realpathSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { cpus, homedir, tmpdir } from "node:os";
import { join } from "node:path";

import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import { buildHelperOps } from "./build-helpers.ts";
import { resolveBuildPaths, ROOT, runtimeOps } from "./runtime.ts";
import { countProfileWarnings } from "./stats-parity.ts";
import { HOST_PATTERN, type TargetCpu, type TrainerResult } from "./types.ts";

const buildUsage = (): string =>
  "usage: arena-kcheck build [--repo <dir>] [--out-dir <dir>] [--init <path>] [--std <path>] [--target-cpu <portable|x86-64-v3|native>] [--parallel-train|--serial-train] [--allow-axiom <name>]... [--strict-axioms] [init.ndjson] [std.ndjson]\n";

const runBuild = async (args: ReadonlyArray<string>): Promise<void> => {
  let repoFlag = "";
  let outDirFlag = "";
  let initPath = "";
  let stdPath = "";
  let targetCpu: TargetCpu = buildHelperOps.defaultTargetCpu;
  let parallelTrain = true;
  const trainArgs: Array<string> = [];
  const positional: Array<string> = [];

  for (let i = 0; i < args.length; i += 1) {
    const arg = args[i] ?? "";
    if (arg === "--repo") {
      repoFlag = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--out-dir") {
      outDirFlag = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--init") {
      initPath = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--std") {
      stdPath = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--target-cpu") {
      targetCpu = buildHelperOps.parseTargetCpu(
        runtimeOps.requireValue(args, i, arg)
      );
      i += 1;
    } else if (arg === "--parallel-train") {
      parallelTrain = true;
    } else if (arg === "--serial-train") {
      parallelTrain = false;
    } else if (arg === "--allow-axiom") {
      trainArgs.push("--allow-axiom", runtimeOps.requireValue(args, i, arg));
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

  const paths = resolveBuildPaths({ repoFlag, outDirFlag, defaultRoot: ROOT });
  if (!runtimeOps.isReadableFile(join(paths.rustDir, "Cargo.toml")))
    return runtimeOps.fail(
      `missing Rust workspace Cargo.toml in ${paths.rustDir}`
    );

  const defaultCache = join(homedir(), "kcheck-bench-cache");
  if (initPath === "")
    initPath =
      positional[0] ??
      runtimeOps.readEnv("INIT", join(defaultCache, "init.ndjson"));
  if (stdPath === "")
    stdPath =
      positional[1] ??
      runtimeOps.readEnv("STD", join(defaultCache, "std.ndjson"));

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

    const codegenFlags = buildHelperOps.pgoCodegenFlags(targetCpu);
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
        RUSTFLAGS: buildHelperOps.joinFlags(
          codegenFlags,
          `-C profile-generate=${rawDir}`
        ),
      },
      stdio: "inherit",
    });
    if (genRes.error || genRes.status !== 0)
      return runtimeOps.fail("PGO instrumentation build failed");

    const trainer = join(genDir, host, "release", "proofseam-kcheck");
    if (!runtimeOps.isExecutable(trainer))
      return runtimeOps.fail(`instrumented trainer binary missing: ${trainer}`);

    const trainStarted = runtimeOps.readMonotonicNanos();
    let trainInit: TrainerResult;
    let trainStd: TrainerResult;
    let trainJobs: TrainerResult;
    if (parallelTrain) {
      [trainInit, trainStd, trainJobs] = await Promise.all([
        buildHelperOps.runTrainer({
          label: "init",
          trainer,
          trainArgs,
          inputPath: initReal,
          rawDir,
          prefix: "init-",
        }),
        buildHelperOps.runTrainer({
          label: "std",
          trainer,
          trainArgs,
          inputPath: stdReal,
          rawDir,
          prefix: "std-",
        }),
        buildHelperOps.runTrainer({
          label: "parallel",
          trainer,
          trainArgs,
          inputPath: stdReal,
          rawDir,
          prefix: "parallel-",
        }),
      ]);
    } else {
      trainInit = await buildHelperOps.runTrainer({
        label: "init",
        trainer,
        trainArgs,
        inputPath: initReal,
        rawDir,
        prefix: "init-",
      });
      trainStd = await buildHelperOps.runTrainer({
        label: "std",
        trainer,
        trainArgs,
        inputPath: stdReal,
        rawDir,
        prefix: "std-",
      });
      trainJobs = await buildHelperOps.runTrainer({
        label: "parallel",
        trainer,
        trainArgs,
        inputPath: stdReal,
        rawDir,
        prefix: "parallel-",
      });
    }
    const trainFinished = runtimeOps.readMonotonicNanos();
    const trainTotalMs = runtimeOps.elapsedMs(trainStarted, trainFinished);

    buildHelperOps.emitTrainerOutput(trainInit);
    buildHelperOps.emitTrainerOutput(trainStd);
    buildHelperOps.emitTrainerOutput(trainJobs);

    if (trainInit.status !== 0 || trainInit.errorMessage !== "")
      return runtimeOps.fail("INIT PGO training run failed");
    if (trainStd.status !== 0 || trainStd.errorMessage !== "")
      return runtimeOps.fail("STD PGO training run failed");
    if (trainJobs.status !== 0 || trainJobs.errorMessage !== "")
      return runtimeOps.fail("parallel STD PGO training run failed");

    const initRaw = buildHelperOps.collectProfrawFiles(rawDir, "init-");
    if (initRaw.length === 0)
      return runtimeOps.fail("no non-empty INIT profile data generated");

    const stdRaw = buildHelperOps.collectProfrawFiles(rawDir, "std-");
    if (stdRaw.length === 0)
      return runtimeOps.fail("no non-empty STD profile data generated");

    const jobsRaw = buildHelperOps.collectProfrawFiles(rawDir, "parallel-");
    if (jobsRaw.length === 0)
      return runtimeOps.fail("no non-empty parallel profile data generated");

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

    const [profdataSha256, initSha256, stdSha256] = await Promise.all([
      runtimeOps.sha256File(mergedPath),
      runtimeOps.sha256File(initReal),
      runtimeOps.sha256File(stdReal),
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
    const infoLines = [
      `repo_dir=${paths.repoDir}`,
      `git_head=${gitHead}`,
      `out_dir=${paths.outDir}`,
      `host=${host}`,
      `cpu_model=${cpuModel}`,
      `target_cpu=${targetCpu}`,
      `rustflags=${codegenFlags}`,
      `train_mode=${parallelTrain ? "parallel" : "serial"}`,
      `train_init_ms=${String(trainInit.durationMs)}`,
      `train_std_ms=${String(trainStd.durationMs)}`,
      `train_parallel_ms=${String(trainJobs.durationMs)}`,
      `train_total_ms=${String(trainTotalMs)}`,
      `train_args=${Arr.join(trainArgs, " ")}`,
      `profraw_init_count=${String(initRaw.length)}`,
      `profraw_std_count=${String(stdRaw.length)}`,
      `profraw_parallel_count=${String(jobsRaw.length)}`,
      "profile_panic=abort",
      "profile_overflow_checks=true",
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

export const buildCmdOps = {
  runBuild,
  runArena: buildHelperOps.runArena,
};
