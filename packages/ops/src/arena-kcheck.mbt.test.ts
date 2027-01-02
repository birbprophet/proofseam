import * as path from "node:path";

import { it } from "@effect/vitest";
import * as Effect from "effect/Effect";

import {
  testNormalizeAndDiffPerfSamples,
  testParseDiffAndLimitsArgs,
} from "./arena-kcheck/args-and-perf-diff.fake.ts";
import {
  testBuildFlagsAndReuseCli,
  testParseBuildArgsAndFlags,
} from "./arena-kcheck/build-flags.fake.ts";
import { testBuildMissingLlvmToolsCli } from "./arena-kcheck/build-llvm-tools.fake.ts";
import { testBuildAndRunCli } from "./arena-kcheck/build-run-cli.fake.ts";
import { testLimitsAndDiffCli } from "./arena-kcheck/cli-limits-and-diff.fake.ts";
import {
  testLimitsCliStreaming,
  testPidAliveProbe,
} from "./arena-kcheck/cli-streaming-hygiene.fake.ts";
import { testLimitsSolver } from "./arena-kcheck/limits-solver.fake.ts";
import { testCompareLimitsStreaming } from "./arena-kcheck/limits-streaming.fake.ts";
import {
  testBuildPathsAndConstants,
  testPairSchedule,
  testParityClassification,
  testParityCli,
  testStatsAndPairedComparison,
} from "./arena-kcheck/schedule-stats-parity.fake.ts";

const SCRIPT = path.resolve(import.meta.dirname, "./arena-kcheck.ts");

it.effect(
  "buildPairSchedule alternates AB/BA across every pair count",
  testPairSchedule,
  { timeout: 60_000 }
);

it.effect(
  "computeStats and computePairedComparison satisfy order and delta invariants",
  testStatsAndPairedComparison,
  { timeout: 60_000 }
);

it.effect(
  "classifyParityExit, diffParityCase, and evaluateParityVerdict fail closed across all states",
  testParityClassification,
  { timeout: 60_000 }
);

it.effect(
  "resolveBuildPaths, parseSha256Sums, countProfileWarnings, and pinned Arena constants hold",
  () => Effect.sync(testBuildPathsAndConstants)
);

it.effect(
  "build CLI applies one checked PGO recipe to both stages and run CLI enables huge pages only on request",
  () => testBuildAndRunCli(SCRIPT),
  { timeout: 60_000 }
);

it.effect(
  "parseBuildArgs and pgoCodegenFlags preserve PGO flags across all flag combinations and fail closed on invalid inputs",
  testParseBuildArgsAndFlags,
  { timeout: 60_000 }
);

it.effect(
  "build CLI supports --rustflags, --corpus overrides, and --reuse-instrumented end-to-end and fails closed on invalid setups",
  () => testBuildFlagsAndReuseCli(SCRIPT),
  { timeout: 60_000 }
);

it.effect(
  "build CLI locates sysroot llvm-profdata and fails closed with llvm-tools install hint when missing",
  () => testBuildMissingLlvmToolsCli(SCRIPT),
  { timeout: 60_000 }
);

it.effect(
  "parity CLI records receipts and fails closed on wrong accepts and regressions",
  () => testParityCli(SCRIPT),
  { timeout: 60_000 }
);

it.effect(
  "parseDiffArgs and parseLimitsArgs validate options and fail closed on invalid args",
  () => Effect.sync(testParseDiffAndLimitsArgs)
);

it.effect(
  "normalizeRustSymbol, parsePerfReport, and diffPerfSamples preserve symbol alignment and delta invariants",
  testNormalizeAndDiffPerfSamples,
  { timeout: 60_000 }
);

it.effect(
  "classifyLimitProbe, findMinAcceptedLimit, and compareLimits solve exact thresholds and fail closed",
  testLimitsSolver,
  { timeout: 60_000 }
);

it.live(
  "compareLimits streams rows live, enforces bounded --jobs concurrency, reports TIMEOUT/BUDGET/ERROR fail-closed, and stops cleanly on abort",
  testCompareLimitsStreaming,
  { timeout: 60_000 }
);

it.effect(
  "limits and diff CLI execute end-to-end with stub scripts and fail closed on regressions and mismatches",
  () => testLimitsAndDiffCli(SCRIPT),
  { timeout: 60_000 }
);

it.effect(
  "limits CLI streams rows live, runs --jobs in parallel, enforces timeouts/budgets fail-closed, and kills children on SIGTERM/SIGINT",
  () => testLimitsCliStreaming(SCRIPT),
  { timeout: 60_000 }
);

it.effect(
  "isPidAlive refuses to certify exit on non-Linux Unix when ps fails or throws for a live PID",
  testPidAliveProbe,
  { timeout: 60_000 }
);
