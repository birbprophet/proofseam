import { realpathSync } from "node:fs";
import { resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { buildCmdOps } from "./arena-kcheck/cmd-build.ts";
import { diffCmdOps } from "./arena-kcheck/cmd-diff.ts";
import { limitsCmdOps } from "./arena-kcheck/cmd-limits.ts";
import { measureCmdOps } from "./arena-kcheck/cmd-measure.ts";
import { parityCmdOps } from "./arena-kcheck/cmd-parity.ts";

export { parseBuildArgs } from "./arena-kcheck/args-build.ts";
export { parseDiffArgs } from "./arena-kcheck/args-diff.ts";
export {
  parseLimitsArgs,
  resolveLimitsFileTimeoutMs,
} from "./arena-kcheck/args-limits.ts";
export { compareLimits } from "./arena-kcheck/limits-compare.ts";
export {
  classifyLimitProbe,
  findMinAcceptedLimit,
  formatLimitRow,
} from "./arena-kcheck/limits-search.ts";
export {
  diffPerfSamples,
  normalizeRustSymbol,
  parsePerfReport,
} from "./arena-kcheck/perf.ts";
export { resolveBuildPaths } from "./arena-kcheck/runtime.ts";
export {
  buildPairSchedule,
  classifyParityExit,
  computePairedComparison,
  computeStats,
  countProfileWarnings,
  diffParityCase,
  evaluateParityVerdict,
  parseSha256Sums,
} from "./arena-kcheck/stats-parity.ts";
export {
  type BuildCliOptions,
  DEFAULT_DIFF_EVENT,
  DEFAULT_DIFF_PERIOD,
  DEFAULT_DIFF_TOP,
  DEFAULT_LIMIT_CAPS,
  DEFAULT_LIMIT_FLAGS,
  DEFAULT_SAMPLE_FILE_TIMEOUT_MS,
  DEFAULT_TIMEOUT_MS,
  type DiffCliOptions,
  type InstructionDiffSummary,
  type LimitComparisonRow,
  type LimitComparisonSummary,
  type LimitFlag,
  type LimitProbeResult,
  type LimitRowStatus,
  type LimitsCliOptions,
  type LimitSearchResult,
  MAX_LIMITS_JOBS,
  type MetricStats,
  type PairComparisonSummary,
  type PairSample,
  type ParityCaseOutcome,
  type ParityDiffKind,
  type ParityExpected,
  type ParityOutcome,
  type ParseResult,
  type PerfReportParseResult,
  type PerfSymbolSample,
  PINNED_ARENA_COUNTS,
  PINNED_ARENA_TARBALL,
  PINNED_ARENA_TARBALL_SHA256,
  type SymbolDiffRow,
} from "./arena-kcheck/types.ts";

const usage = (): string =>
  "usage: arena-kcheck <build|run|measure|compare|parity|diff|limits> [options...]\n";

const main = async (): Promise<void> => {
  const argv = process.argv.slice(2);
  const command = argv[0];
  const rest = argv.slice(1);

  if (command === "build") {
    await buildCmdOps.runBuild(rest);
  } else if (command === "run") {
    buildCmdOps.runArena(rest);
  } else if (command === "measure") {
    await measureCmdOps.runMeasureOrCompare("measure", rest);
  } else if (command === "compare") {
    await measureCmdOps.runMeasureOrCompare("compare", rest);
  } else if (command === "parity") {
    await parityCmdOps.runParity(rest);
  } else if (command === "diff") {
    await diffCmdOps.runDiff(rest);
  } else if (command === "limits") {
    await limitsCmdOps.runLimits(rest);
  } else if (command === "-h" || command === "--help") {
    process.stdout.write(usage());
  } else {
    process.stderr.write(usage());
    process.exit(2);
  }
};

const isMain = (): boolean => {
  const argv1 = process.argv[1];
  if (argv1 === undefined || argv1 === "") return false;
  try {
    return (
      realpathSync(resolve(argv1)) ===
      realpathSync(fileURLToPath(import.meta.url))
    );
  } catch {
    return false;
  }
};

if (isMain()) {
  await main();
}
