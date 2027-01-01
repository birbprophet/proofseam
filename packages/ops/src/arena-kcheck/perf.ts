import { spawnSync } from "node:child_process";
import {
  closeSync,
  existsSync,
  openSync,
  readdirSync,
  writeFileSync,
} from "node:fs";
import { join } from "node:path";

import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import { runtimeOps } from "./runtime.ts";
import {
  type InstructionDiffSummary,
  PERF_EVENTS,
  type PerfReportParseResult,
  type PerfSymbolSample,
  type RunLabel,
  type SymbolDiffRow,
} from "./types.ts";

const rustHashPattern = /::h[0-9a-f]{16}(?=$|::|[>,\s)])/gu;
const perfReportDataPattern =
  /^\s*[0-9]+(?:\.[0-9]+)?%\s+([0-9]+)\s+([0-9]+)\s+(.+?)\s*$/u;
const perfReportSymbolPattern = /^(?:.+?\s+)?\[[k.Hgu!?]\]\s+(.+)$/u;

const compareVersionsDesc: Order.Order<string> = Order.make(
  (left: string, right: string) => {
    const splitParts = (value: string): ReadonlyArray<string> =>
      Str.split(/[^0-9]+/u)(value);
    const lp = splitParts(left);
    const rp = splitParts(right);
    const len = Math.max(lp.length, rp.length);
    for (let i = 0; i < len; i += 1) {
      const ln = Number(lp[i] ?? "0");
      const rn = Number(rp[i] ?? "0");
      if (ln < rn) return 1;
      if (ln > rn) return -1;
    }
    return Str.Order(right, left);
  }
);

const tryPerf = (
  candidate: string,
  eventSpec: string
): ReadonlyArray<string> | undefined => {
  if (!runtimeOps.isExecutable(candidate)) return undefined;
  const direct = spawnSync(candidate, ["stat", "-e", eventSpec, "--", "true"], {
    stdio: "ignore",
  });
  if (!direct.error && direct.status === 0) return [candidate];
  const sudo = runtimeOps.findOnPath("sudo");
  if (sudo !== undefined) {
    const elevated = spawnSync(
      sudo,
      ["-n", candidate, "stat", "-e", eventSpec, "--", "true"],
      { stdio: "ignore" }
    );
    if (!elevated.error && elevated.status === 0)
      return [sudo, "-n", candidate];
  }
  return undefined;
};

const resolvePerfCmd = (
  eventSpec: string = PERF_EVENTS
): ReadonlyArray<string> => {
  const perfOverride = runtimeOps.readEnv("PERF");
  if (perfOverride !== "") {
    const resolved = tryPerf(perfOverride, eventSpec);
    if (resolved === undefined)
      return runtimeOps.fail(
        `PERF candidate cannot run perf stat (${eventSpec}): ${perfOverride}`
      );
    return resolved;
  }
  const onPath = runtimeOps.findOnPath("perf");
  if (onPath !== undefined) {
    const resolved = tryPerf(onPath, eventSpec);
    if (resolved !== undefined) return resolved;
  }
  const toolsRoot = "/usr/lib/linux-tools";
  if (existsSync(toolsRoot)) {
    const dirs = Arr.sort(readdirSync(toolsRoot), compareVersionsDesc);
    for (const entry of dirs) {
      const candidate = join(toolsRoot, entry, "perf");
      const resolved = tryPerf(candidate, eventSpec);
      if (resolved !== undefined) return resolved;
    }
  }
  return runtimeOps.fail(
    `no working perf binary found for events ${eventSpec} (without modifying sysctl)`
  );
};

const parsePerfMetric = (content: string, event: string): string => {
  for (const line of Str.split("\n")(content)) {
    const parts = Str.split(",")(line);
    if (parts[2] === event) return parts[0];
  }
  return "";
};

const parseWallSeconds = (raw: string): number => {
  const parts = Str.split(":")(Str.trim(raw));
  if (parts.length === 2) return Number(parts[0]) * 60 + Number(parts[1]);
  if (parts.length === 3)
    return Number(parts[0]) * 3600 + Number(parts[1]) * 60 + Number(parts[2]);
  return Number(raw);
};

export const normalizeRustSymbol = (raw: string): string =>
  Str.replaceAll(rustHashPattern, "")(Str.trim(raw));

export const parsePerfReport = (stdout: string): PerfReportParseResult => {
  const lines = Str.split("\n")(stdout);
  const samples: Array<PerfSymbolSample> = [];
  for (let i = 0; i < lines.length; i += 1) {
    const trimmed = Str.trim(lines[i] ?? "");
    if (trimmed === "" || Str.startsWith("#")(trimmed)) continue;
    const match = perfReportDataPattern.exec(trimmed);
    if (match === null) {
      return {
        ok: false,
        error: `malformed perf report line ${String(i + 1)}: ${trimmed}`,
      };
    }
    const periodRaw = match[1] ?? "";
    const samplesRaw = match[2] ?? "";
    const rest = match[3] ?? "";
    const period = Number(periodRaw);
    const sampleCount = Number(samplesRaw);
    if (!Number.isSafeInteger(period) || !Number.isSafeInteger(sampleCount)) {
      return {
        ok: false,
        error: `out-of-range perf report counters on line ${String(i + 1)}: ${trimmed}`,
      };
    }
    const symMatch = perfReportSymbolPattern.exec(rest);
    if (symMatch === null) {
      return {
        ok: false,
        error: `missing symbol marker in perf report line ${String(i + 1)}: ${trimmed}`,
      };
    }
    const symbol = normalizeRustSymbol(symMatch[1] ?? "");
    if (symbol === "") {
      return {
        ok: false,
        error: `empty symbol in perf report line ${String(i + 1)}: ${trimmed}`,
      };
    }
    samples.push({ symbol, period, samples: sampleCount });
  }
  return { ok: true, samples };
};

export const diffPerfSamples = (options: {
  readonly refSamples: ReadonlyArray<PerfSymbolSample>;
  readonly candSamples: ReadonlyArray<PerfSymbolSample>;
  readonly top?: number;
}): InstructionDiffSummary => {
  const refMap = new Map<string, number>();
  const candMap = new Map<string, number>();
  let refTotal = 0;
  let candTotal = 0;

  for (const sample of options.refSamples) {
    const sym = normalizeRustSymbol(sample.symbol);
    refMap.set(sym, (refMap.get(sym) ?? 0) + sample.period);
    refTotal += sample.period;
  }
  for (const sample of options.candSamples) {
    const sym = normalizeRustSymbol(sample.symbol);
    candMap.set(sym, (candMap.get(sym) ?? 0) + sample.period);
    candTotal += sample.period;
  }

  const allSymbols = new Set<string>([...refMap.keys(), ...candMap.keys()]);
  const rows: Array<SymbolDiffRow> = [];
  for (const symbol of allSymbols) {
    const refVal = refMap.get(symbol) ?? 0;
    const candVal = candMap.get(symbol) ?? 0;
    const delta = candVal - refVal;
    const deltaPct = refVal === 0 ? null : (delta / refVal) * 100;
    const sharePct = refTotal === 0 ? 0 : (delta / refTotal) * 100;
    rows.push({
      symbol,
      ref: refVal,
      cand: candVal,
      delta,
      deltaPct,
      sharePct,
    });
  }

  const sorted = Arr.sort(
    rows,
    Order.make((left: SymbolDiffRow, right: SymbolDiffRow) => {
      const absLeft = Math.abs(left.delta);
      const absRight = Math.abs(right.delta);
      if (absLeft > absRight) return -1;
      if (absLeft < absRight) return 1;
      return Str.Order(left.symbol, right.symbol);
    })
  );

  const deltaTotal = candTotal - refTotal;
  const deltaPctTotal = refTotal === 0 ? null : (deltaTotal / refTotal) * 100;
  const limit =
    options.top === undefined ? sorted.length : Math.max(0, options.top);

  return {
    refTotal,
    candTotal,
    deltaTotal,
    deltaPctTotal,
    totalSymbols: sorted.length,
    rows: sorted.slice(0, limit),
  };
};

const formatDeltaPct = (row: {
  readonly ref: number;
  readonly cand: number;
  readonly deltaPct: number | null;
}): string => {
  if (row.deltaPct === null) {
    return row.cand > 0 ? "new" : "0.00%";
  }
  return `${runtimeOps.formatSigned(row.deltaPct, 2)}%`;
};

const recordAndReportPerf = (options: {
  readonly perfCmd: ReadonlyArray<string>;
  readonly label: RunLabel;
  readonly targetBin: string;
  readonly corpus: string;
  readonly inputPath: string;
  readonly period: number;
  readonly event: string;
  readonly jobs: string;
  readonly extraArgs: ReadonlyArray<string>;
  readonly outFile: string;
  readonly errFile: string;
  readonly dataFile: string;
}): {
  readonly rc: number;
  readonly samples: ReadonlyArray<PerfSymbolSample>;
} => {
  writeFileSync(options.outFile, "");
  writeFileSync(options.errFile, "");
  const perfExe = options.perfCmd[0] ?? "";
  const perfPrefix = options.perfCmd.slice(1);
  const recordArgs = [
    ...perfPrefix,
    "record",
    "-c",
    String(options.period),
    "-e",
    options.event,
    "-o",
    options.dataFile,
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
    const res = spawnSync(perfExe, recordArgs, {
      stdio: ["ignore", outFd, errFd],
    });
    if (res.error) {
      return runtimeOps.fail(
        `failed to execute perf record for ${options.label}/${options.corpus}: ${res.error.message}`
      );
    }
    rc = res.status ?? 1;
  } finally {
    closeSync(outFd);
    closeSync(errFd);
  }
  if (rc !== 0) {
    const errTail = Arr.takeRight(
      Str.split("\n")(runtimeOps.readUtf8Strict(options.errFile)),
      20
    );
    return runtimeOps.fail(
      `perf record failed for ${options.label}/${options.corpus} (exit ${String(rc)}):\n${Arr.join(errTail, "\n")}`
    );
  }

  const reportArgs = [
    ...perfPrefix,
    "report",
    "--stdio",
    "--no-children",
    "--percent-limit",
    "0",
    "--show-total-period",
    "-n",
    "-g",
    "none",
    "-i",
    options.dataFile,
  ];
  const reportRes = spawnSync(perfExe, reportArgs, {
    encoding: "utf8",
    stdio: ["ignore", "pipe", "pipe"],
    maxBuffer: 64 * 1024 * 1024,
  });
  if (reportRes.error) {
    return runtimeOps.fail(
      `failed to execute perf report for ${options.label}/${options.corpus}: ${reportRes.error.message}`
    );
  }
  if ((reportRes.status ?? 1) !== 0) {
    return runtimeOps.fail(
      `perf report failed for ${options.label}/${options.corpus} (exit ${String(reportRes.status ?? 1)}): ${reportRes.stderr}`
    );
  }
  const parsed = parsePerfReport(reportRes.stdout);
  if (!parsed.ok) {
    return runtimeOps.fail(
      `failed to parse perf report for ${options.label}/${options.corpus}: ${parsed.error}`
    );
  }
  if (parsed.samples.length === 0) {
    return runtimeOps.fail(
      `no perf samples extracted for ${options.label}/${options.corpus}`
    );
  }
  return { rc, samples: parsed.samples };
};

export const perfOps = {
  resolvePerfCmd,
  parsePerfMetric,
  parseWallSeconds,
  formatDeltaPct,
  recordAndReportPerf,
};
