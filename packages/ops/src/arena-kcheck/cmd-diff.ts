import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join, resolve } from "node:path";

import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { parseDiffArgs } from "./args-diff.ts";
import { diffPerfSamples, perfOps } from "./perf.ts";
import { resolveBuildPaths, ROOT, runtimeOps } from "./runtime.ts";

const diffUsage = (): string =>
  "usage: arena-kcheck diff --ref <path> [--bin <path>] [--repo <dir>] [--out-dir <dir>] [--cache-dir <dir>] [--corpuses <init,std,mathlib>] [--corpus <name|path>] [--input <name>=<path>]... [--period <n>] [--event <perf-event>] [--top <n>] [--jobs <n>] [--allow-axiom <name>]... [--strict-axioms] [--parse-only] [--extra-arg <arg>]... [--] [kcheck-args...]\n";

const runDiff = async (args: ReadonlyArray<string>): Promise<void> => {
  const parsed = parseDiffArgs(args);
  if (!parsed.ok) {
    process.stderr.write(`error: ${parsed.error}\n${diffUsage()}`);
    process.exit(2);
  }
  if (parsed.help) {
    process.stdout.write(diffUsage());
    return;
  }
  const opts = parsed.value;

  let bin = opts.bin;
  if (bin === "") {
    const paths = resolveBuildPaths({
      repoFlag: opts.repoFlag,
      outDirFlag: opts.outDirFlag,
      defaultRoot: ROOT,
    });
    const host = runtimeOps.readHostFromArena(paths.outDir);
    bin = join(paths.outDir, host, "release", "proofseam-kcheck");
  }
  bin = resolve(bin);
  if (!runtimeOps.isExecutable(bin)) {
    return runtimeOps.fail(`candidate binary is not executable: ${bin}`);
  }
  const refBin = resolve(opts.refBin);
  if (!runtimeOps.isExecutable(refBin)) {
    return runtimeOps.fail(`reference binary is not executable: ${refBin}`);
  }

  const inputs: Array<{ readonly name: string; readonly path: string }> = [];
  if (opts.explicitInputs.length > 0) {
    for (const entry of opts.explicitInputs) {
      if (!runtimeOps.isReadableFile(entry.path)) {
        return runtimeOps.fail(
          `missing corpus input ${entry.name}=${entry.path}`
        );
      }
      inputs.push(entry);
    }
  } else if (opts.corpus !== "") {
    const direct = resolve(opts.corpus);
    if (runtimeOps.isReadableFile(direct)) {
      inputs.push({ name: basename(direct), path: direct });
    } else {
      const fromCache = join(opts.cacheDir, `${opts.corpus}.ndjson`);
      if (!runtimeOps.isReadableFile(fromCache)) {
        return runtimeOps.fail(
          `missing corpus file: ${opts.corpus} (checked ${fromCache})`
        );
      }
      inputs.push({ name: opts.corpus, path: fromCache });
    }
  } else {
    for (const name of Str.split(/[,\s]+/u)(opts.corpuses)) {
      if (name === "") continue;
      const inputPath = join(opts.cacheDir, `${name}.ndjson`);
      if (!runtimeOps.isReadableFile(inputPath)) {
        return runtimeOps.fail(`missing corpus file: ${inputPath}`);
      }
      inputs.push({ name, path: inputPath });
    }
  }
  if (inputs.length === 0) return runtimeOps.fail("no corpora selected", 2);

  const perfCmd = perfOps.resolvePerfCmd(opts.event);
  const [binSha, refSha] = await Promise.all([
    runtimeOps.sha256File(bin),
    runtimeOps.sha256File(refBin),
  ]);

  const work = mkdtempSync(join(tmpdir(), "arena-diff-"));
  try {
    process.stdout.write(`perf_cmd=${Arr.join(perfCmd, " ")}\n`);
    process.stdout.write(`event=${opts.event}\n`);
    process.stdout.write(`period=${String(opts.period)}\n`);
    process.stdout.write(`top=${String(opts.top)}\n`);
    process.stdout.write(`jobs=${opts.jobs}\n`);
    process.stdout.write(`bin=${bin}\n`);
    process.stdout.write(`bin_sha256=${binSha}\n`);
    process.stdout.write(`ref=${refBin}\n`);
    process.stdout.write(`ref_sha256=${refSha}\n`);

    for (const entry of inputs) {
      const refOut = join(work, `ref_${entry.name}.out`);
      const refErr = join(work, `ref_${entry.name}.err`);
      const refData = join(work, `ref_${entry.name}.perf.data`);
      const candOut = join(work, `cand_${entry.name}.out`);
      const candErr = join(work, `cand_${entry.name}.err`);
      const candData = join(work, `cand_${entry.name}.perf.data`);

      const refRun = perfOps.recordAndReportPerf({
        perfCmd,
        label: "ref",
        targetBin: refBin,
        corpus: entry.name,
        inputPath: entry.path,
        period: opts.period,
        event: opts.event,
        jobs: opts.jobs,
        extraArgs: opts.extraArgs,
        outFile: refOut,
        errFile: refErr,
        dataFile: refData,
      });
      const candRun = perfOps.recordAndReportPerf({
        perfCmd,
        label: "cand",
        targetBin: bin,
        corpus: entry.name,
        inputPath: entry.path,
        period: opts.period,
        event: opts.event,
        jobs: opts.jobs,
        extraArgs: opts.extraArgs,
        outFile: candOut,
        errFile: candErr,
        dataFile: candData,
      });

      if (!runtimeOps.filesEqual(refOut, candOut)) {
        return runtimeOps.fail(
          `stdout mismatch between ref and cand on corpus ${entry.name}`
        );
      }

      const summary = diffPerfSamples({
        refSamples: refRun.samples,
        candSamples: candRun.samples,
        top: opts.top,
      });

      process.stdout.write(`\n[corpus:${entry.name}]\n`);
      process.stdout.write(
        `total_ref=${String(summary.refTotal)} total_cand=${String(summary.candTotal)} total_delta=${runtimeOps.formatSigned(summary.deltaTotal, 0)} total_delta_pct=${perfOps.formatDeltaPct({ ref: summary.refTotal, cand: summary.candTotal, deltaPct: summary.deltaPctTotal })} symbols=${String(summary.totalSymbols)}\n`
      );
      process.stdout.write(
        "rank\tref\tcand\tdelta\tdelta_pct\tshare_pct\tsymbol\n"
      );
      for (let i = 0; i < summary.rows.length; i += 1) {
        const row = summary.rows[i];
        if (row === undefined) continue;
        process.stdout.write(
          Arr.join(
            [
              String(i + 1),
              String(row.ref),
              String(row.cand),
              runtimeOps.formatSigned(row.delta, 0),
              perfOps.formatDeltaPct(row),
              `${runtimeOps.formatSigned(row.sharePct, 2)}%`,
              row.symbol,
            ],
            "\t"
          ) + "\n"
        );
      }
      process.stdout.write(
        Arr.join(
          [
            "TOTAL",
            String(summary.refTotal),
            String(summary.candTotal),
            runtimeOps.formatSigned(summary.deltaTotal, 0),
            perfOps.formatDeltaPct({
              ref: summary.refTotal,
              cand: summary.candTotal,
              deltaPct: summary.deltaPctTotal,
            }),
            `${runtimeOps.formatSigned(summary.deltaPctTotal ?? 0, 2)}%`,
            "(all symbols)",
          ],
          "\t"
        ) + "\n"
      );
    }
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
};

export const diffCmdOps = {
  runDiff,
};
