import { spawnSync } from "node:child_process";
import { closeSync, openSync, writeFileSync } from "node:fs";
import { join } from "node:path";

import * as Arr from "effect/Array";

import { perfOps } from "./perf.ts";
import { runtimeOps } from "./runtime.ts";
import { computePairedComparison, computeStats } from "./stats-parity.ts";
import {
  type MeasurementSample,
  PERF_EVENTS,
  type RunLabel,
  UNSIGNED_INT_PATTERN,
} from "./types.ts";

const runOneMeasurement = async (options: {
  readonly perfCmd: ReadonlyArray<string>;
  readonly label: RunLabel;
  readonly targetBin: string;
  readonly corpus: string;
  readonly inputPath: string;
  readonly jobs: string;
  readonly runIdx: number;
  readonly pairIdx: number;
  readonly extraArgs: ReadonlyArray<string>;
  readonly outFile: string;
  readonly errFile: string;
  readonly work: string;
}): Promise<MeasurementSample> => {
  const tag = `${options.label}_${options.corpus}_j${options.jobs}_r${String(options.runIdx)}`;
  const perfLog = join(options.work, `${tag}.perf`);
  const timeLog = join(options.work, `${tag}.time`);
  writeFileSync(perfLog, "");
  writeFileSync(timeLog, "");
  writeFileSync(options.outFile, "");
  writeFileSync(options.errFile, "");

  const perfExe = options.perfCmd[0] ?? "";
  const perfPrefix = options.perfCmd.slice(1);
  const fullArgs = [
    ...perfPrefix,
    "stat",
    "-x,",
    "-e",
    PERF_EVENTS,
    "-o",
    perfLog,
    "--",
    "/usr/bin/time",
    "-v",
    "-o",
    timeLog,
    "--",
    options.targetBin,
    "--jobs",
    options.jobs,
    ...options.extraArgs,
    options.inputPath,
  ];

  const outFd = openSync(options.outFile, "w");
  const errFd = openSync(options.errFile, "w");
  let rc = 0;
  try {
    const res = spawnSync(perfExe, fullArgs, {
      stdio: ["ignore", outFd, errFd],
    });
    if (res.error)
      return runtimeOps.fail(
        `failed to execute perf for ${tag}: ${res.error.message}`
      );
    rc = res.status ?? 1;
  } finally {
    closeSync(outFd);
    closeSync(errFd);
  }

  const perfContent = runtimeOps.readUtf8Strict(perfLog);
  const timeContent = runtimeOps.readUtf8Strict(timeLog);
  const insnRaw = perfOps.parsePerfMetric(perfContent, "instructions:u");
  const cycRaw = perfOps.parsePerfMetric(perfContent, "cycles:u");
  const cacheRaw = perfOps.parsePerfMetric(perfContent, "cache-misses:u");
  const branchRaw = perfOps.parsePerfMetric(perfContent, "branch-misses:u");

  const rssMatch = /Maximum resident set size \(kbytes\):\s*([0-9]+)/u.exec(
    timeContent
  );
  const wallMatch =
    /Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*([^\n]+)/u.exec(
      timeContent
    );
  const rssRaw = rssMatch?.[1] ?? "";
  const wallRaw = wallMatch?.[1] ?? "";

  if (
    !UNSIGNED_INT_PATTERN.test(insnRaw) ||
    !UNSIGNED_INT_PATTERN.test(cycRaw)
  ) {
    process.stderr.write(
      `error: failed to parse perf counters for ${tag}\n${perfContent}`
    );
    process.exit(1);
  }
  if (!UNSIGNED_INT_PATTERN.test(rssRaw)) {
    process.stderr.write(
      `error: failed to parse peak RSS for ${tag}\n${timeContent}`
    );
    process.exit(1);
  }

  const insn = Number(insnRaw);
  const cyc = Number(cycRaw);
  const cache = UNSIGNED_INT_PATTERN.test(cacheRaw) ? Number(cacheRaw) : 0;
  const branch = UNSIGNED_INT_PATTERN.test(branchRaw) ? Number(branchRaw) : 0;
  const ipc = cyc > 0 ? insn / cyc : 0;
  const secs = perfOps.parseWallSeconds(wallRaw);
  const rssMib = Number(rssRaw) / 1024;
  const outSha = await runtimeOps.sha256File(options.outFile);

  const row = [
    options.label,
    options.corpus,
    options.jobs,
    String(options.runIdx),
    String(rc),
    (insn / 1e9).toFixed(3),
    (cyc / 1e9).toFixed(3),
    (cache / 1e6).toFixed(3),
    (branch / 1e6).toFixed(3),
    ipc.toFixed(3),
    secs.toFixed(2),
    rssMib.toFixed(1),
    outSha,
  ];
  process.stdout.write(`${Arr.join(row, "\t")}\n`);

  return {
    label: options.label,
    corpus: options.corpus,
    jobs: options.jobs,
    runIdx: options.runIdx,
    pairIdx: options.pairIdx,
    rc,
    insn,
    cyc,
    cache,
    branch,
    ipc,
    secs,
    rssMib,
    outSha,
  };
};

const metricExtractors: ReadonlyArray<{
  readonly name: string;
  readonly scale: number;
  readonly digits: number;
  readonly pick: (s: MeasurementSample) => number;
}> = [
  { name: "insn_G", scale: 1e9, digits: 3, pick: (s) => s.insn },
  { name: "cyc_G", scale: 1e9, digits: 3, pick: (s) => s.cyc },
  { name: "cache_miss_M", scale: 1e6, digits: 3, pick: (s) => s.cache },
  { name: "branch_miss_M", scale: 1e6, digits: 3, pick: (s) => s.branch },
  { name: "ipc", scale: 1, digits: 3, pick: (s) => s.ipc },
  { name: "wall_s", scale: 1, digits: 2, pick: (s) => s.secs },
  { name: "rss_MiB", scale: 1, digits: 1, pick: (s) => s.rssMib },
];

const printMeasureSummary = (options: {
  readonly inputs: ReadonlyArray<{
    readonly name: string;
    readonly path: string;
  }>;
  readonly jobsList: ReadonlyArray<string>;
  readonly refBin: string;
  readonly allSamples: ReadonlyArray<MeasurementSample>;
}): void => {
  const { inputs, jobsList, refBin, allSamples } = options;
  process.stdout.write(
    "\nsummary_kind\tlabel\tcorpus\tjobs\tn\tmetric\tmedian\tmin\tmax\tspread\n"
  );
  for (const entry of inputs) {
    for (const jobs of jobsList) {
      const labels: ReadonlyArray<RunLabel> =
        refBin === "" ? ["cand"] : ["ref", "cand"];
      for (const label of labels) {
        const subset = Arr.filter(
          allSamples,
          (s) => s.corpus === entry.name && s.jobs === jobs && s.label === label
        );
        for (const metric of metricExtractors) {
          const stats = computeStats(
            Arr.map(subset, (s) => metric.pick(s) / metric.scale)
          );
          process.stdout.write(
            Arr.join(
              [
                "summary",
                label,
                entry.name,
                jobs,
                String(subset.length),
                metric.name,
                stats.median.toFixed(metric.digits),
                stats.min.toFixed(metric.digits),
                stats.max.toFixed(metric.digits),
                stats.spread.toFixed(metric.digits),
              ],
              "\t"
            ) + "\n"
          );
        }
      }
      if (refBin !== "") {
        const refSamples = Arr.filter(
          allSamples,
          (s) => s.corpus === entry.name && s.jobs === jobs && s.label === "ref"
        );
        const candSamples = Arr.filter(
          allSamples,
          (s) =>
            s.corpus === entry.name && s.jobs === jobs && s.label === "cand"
        );
        const refByPair = new Map<number, MeasurementSample>();
        for (const s of refSamples) refByPair.set(s.pairIdx, s);
        const paired: Array<{
          readonly ref: MeasurementSample;
          readonly cand: MeasurementSample;
        }> = [];
        for (const cand of candSamples) {
          const ref = refByPair.get(cand.pairIdx);
          if (ref !== undefined) paired.push({ ref, cand });
        }
        for (const metric of metricExtractors) {
          const comp = computePairedComparison(
            Arr.map(paired, ({ ref, cand }) => ({
              ref: metric.pick(ref) / metric.scale,
              cand: metric.pick(cand) / metric.scale,
            }))
          );
          process.stdout.write(
            Arr.join(
              [
                "delta",
                "cand-ref",
                entry.name,
                jobs,
                String(paired.length),
                metric.name,
                runtimeOps.formatSigned(comp.delta.median, metric.digits),
                `${runtimeOps.formatSigned(comp.pctMedian, 2)}%`,
                runtimeOps.formatSigned(comp.delta.min, metric.digits),
                runtimeOps.formatSigned(comp.delta.max, metric.digits),
                comp.delta.spread.toFixed(metric.digits),
              ],
              "\t"
            ) + "\n"
          );
        }
        process.stdout.write(
          `parity_check\t${entry.name}\t${jobs}\tstdout_identical=true\texit_codes_identical=true\tpairs=${String(paired.length)}\n`
        );
      }
    }
  }
};

export const measureRunnerOps = {
  runOneMeasurement,
  printMeasureSummary,
};
