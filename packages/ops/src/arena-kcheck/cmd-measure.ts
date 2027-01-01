import { mkdtempSync, rmSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join, resolve } from "node:path";

import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import { measureRunnerOps } from "./measure-runner.ts";
import { perfOps } from "./perf.ts";
import { resolveBuildPaths, ROOT, runtimeOps } from "./runtime.ts";
import { buildPairSchedule } from "./stats-parity.ts";
import {
  type MeasurementSample,
  POSITIVE_INT_PATTERN,
  type RunLabel,
} from "./types.ts";

const measureUsage = (): string =>
  "usage: arena-kcheck measure [--bin <path>] [--ref <path>] [--repo <dir>] [--out-dir <dir>] [--cache-dir <dir>] [--corpuses <init,std,mathlib>] [--input <name>=<path>]... [--jobs <1,8>] [--runs <n>] [--pairs <n>] [--allow-axiom <name>]... [--strict-axioms] [--parse-only] [--extra-arg <arg>]...\n";

const compareUsage = (): string =>
  "usage: arena-kcheck compare --ref <path> [--bin <path>] [--repo <dir>] [--out-dir <dir>] [--pairs <n>] [--cache-dir <dir>] [--corpuses <init,std,mathlib>] [--input <name>=<path>]... [--jobs <1,8>] [--allow-axiom <name>]... [--strict-axioms] [--parse-only] [--extra-arg <arg>]...\n";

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
      bin = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--ref") {
      refBin = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--repo") {
      repoFlag = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--out-dir") {
      outDirFlag = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--cache-dir") {
      cacheDir = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--corpuses") {
      corpuses = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--input") {
      const spec = runtimeOps.requireValue(args, i, arg);
      const eqIdx = Str.indexOf("=")(spec);
      if (
        Option.isNone(eqIdx) ||
        eqIdx.value <= 0 ||
        eqIdx.value >= spec.length - 1
      )
        return runtimeOps.fail(
          `invalid --input (expected name=path): ${spec}`,
          2
        );
      explicitInputs.push({
        name: Str.slice(0, eqIdx.value)(spec),
        path: Str.slice(eqIdx.value + 1)(spec),
      });
      i += 1;
    } else if (arg === "--jobs") {
      jobsSpec = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--runs") {
      runsRaw = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--pairs") {
      pairsRaw = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--allow-axiom") {
      extraArgs.push("--allow-axiom", runtimeOps.requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--strict-axioms") {
      extraArgs.push("--strict-axioms");
    } else if (arg === "--parse-only") {
      extraArgs.push("--parse-only");
    } else if (arg === "--extra-arg") {
      extraArgs.push(runtimeOps.requireValue(args, i, arg));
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
    return runtimeOps.fail("specify only one of --runs or --pairs", 2);
  }

  let countRaw = mode === "compare" ? "3" : "1";
  if (pairsRaw !== "") {
    countRaw = pairsRaw;
  } else if (runsRaw !== "") {
    countRaw = runsRaw;
  }
  if (!POSITIVE_INT_PATTERN.test(countRaw))
    return runtimeOps.fail(
      `${pairsRaw !== "" || mode === "compare" ? "--pairs" : "--runs"} must be a positive integer: ${countRaw}`,
      2
    );
  const runs = Number(countRaw);

  if (bin === "") {
    const paths = resolveBuildPaths({
      repoFlag,
      outDirFlag,
      defaultRoot: ROOT,
    });
    const host = runtimeOps.readHostFromArena(paths.outDir);
    bin = join(paths.outDir, host, "release", "proofseam-kcheck");
  }
  bin = resolve(bin);
  if (!runtimeOps.isExecutable(bin))
    return runtimeOps.fail(`candidate binary is not executable: ${bin}`);

  if (refBin !== "") {
    refBin = resolve(refBin);
    if (!runtimeOps.isExecutable(refBin))
      return runtimeOps.fail(`reference binary is not executable: ${refBin}`);
  }

  if (!runtimeOps.isExecutable("/usr/bin/time"))
    return runtimeOps.fail("/usr/bin/time is required but not executable");

  const perfCmd = perfOps.resolvePerfCmd();

  const jobsList = Arr.filter(Str.split(/[,\s]+/u)(jobsSpec), (j) => j !== "");
  if (jobsList.length === 0) return runtimeOps.fail("no --jobs specified", 2);
  for (const job of jobsList) {
    if (!POSITIVE_INT_PATTERN.test(job))
      return runtimeOps.fail(`invalid --jobs entry: ${job}`, 2);
  }

  const inputs: Array<{ readonly name: string; readonly path: string }> = [];
  if (explicitInputs.length > 0) {
    for (const entry of explicitInputs) {
      if (!runtimeOps.isReadableFile(entry.path))
        return runtimeOps.fail(
          `missing corpus input ${entry.name}=${entry.path}`
        );
      inputs.push(entry);
    }
  } else {
    for (const name of Str.split(/[,\s]+/u)(corpuses)) {
      if (name === "") continue;
      const inputPath = join(cacheDir, `${name}.ndjson`);
      if (!runtimeOps.isReadableFile(inputPath))
        return runtimeOps.fail(`missing corpus file: ${inputPath}`);
      inputs.push({ name, path: inputPath });
    }
  }
  if (inputs.length === 0) return runtimeOps.fail("no corpora selected", 2);

  const [binSha, refSha] = await Promise.all([
    runtimeOps.sha256File(bin),
    refBin === "" ? Promise.resolve("") : runtimeOps.sha256File(refBin),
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
            const sample = await measureRunnerOps.runOneMeasurement({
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
                Str.split("\n")(runtimeOps.readUtf8Strict(candErr)),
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
            } else if (!runtimeOps.filesEqual(baselineOut, candOut)) {
              return runtimeOps.fail(
                `stdout mismatch across jobs/runs for cand on ${entry.name} --jobs ${jobs} run ${String(r)}`
              );
            } else if (baselineRc !== sample.rc) {
              return runtimeOps.fail(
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
            const sample = await measureRunnerOps.runOneMeasurement({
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
            return runtimeOps.fail(
              `missing pair sample for ${entry.name} --jobs ${jobs} pair ${String(r)}`
            );
          }

          if (refSample.rc !== candSample.rc) {
            return runtimeOps.fail(
              `exit code mismatch between ref (${String(refSample.rc)}) and cand (${String(candSample.rc)}) on ${entry.name} --jobs ${jobs} pair ${String(r)}`
            );
          }
          if (refSample.rc !== 0) {
            const errTail = Arr.takeRight(
              Str.split("\n")(runtimeOps.readUtf8Strict(errFiles.cand)),
              20
            );
            process.stderr.write(
              `error: ${entry.name} --jobs ${jobs} pair ${String(r)} exited with ${String(refSample.rc)}\n${Arr.join(errTail, "\n")}\n`
            );
            process.exit(refSample.rc);
          }
          if (!runtimeOps.filesEqual(outFiles.ref, outFiles.cand)) {
            return runtimeOps.fail(
              `stdout mismatch between ref and cand on ${entry.name} --jobs ${jobs} pair ${String(r)}`
            );
          }
          if (baselineOut === "") {
            baselineOut = outFiles.cand;
            baselineRc = candSample.rc;
          } else if (!runtimeOps.filesEqual(baselineOut, outFiles.cand)) {
            return runtimeOps.fail(
              `stdout mismatch across jobs/runs for cand on ${entry.name} --jobs ${jobs} pair ${String(r)}`
            );
          } else if (baselineRc !== candSample.rc) {
            return runtimeOps.fail(
              `exit code mismatch across jobs/runs for cand on ${entry.name} --jobs ${jobs} pair ${String(r)}`
            );
          }
        }
      }
    }

    measureRunnerOps.printMeasureSummary({
      inputs,
      jobsList,
      refBin,
      allSamples,
    });
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
};

export const measureCmdOps = {
  runMeasureOrCompare,
};
