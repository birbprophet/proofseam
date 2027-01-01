import * as path from "node:path";

import { it } from "@effect/vitest";

import {
  testNormalizeAndDiffPerfSamples,
  testParseDiffAndLimitsArgs,
} from "./arena-kcheck/args-and-perf-diff.fake.ts";
import { testLimitsAndDiffCli } from "./arena-kcheck/cli-limits-and-diff.fake.ts";
import { testLimitsCliStreaming } from "./arena-kcheck/cli-streaming-hygiene.fake.ts";
import { testLimitsSolver } from "./arena-kcheck/limits-solver.fake.ts";
import { testCompareLimitsStreaming } from "./arena-kcheck/limits-streaming.fake.ts";
import {
  testBuildPathsAndConstants,
  testPairSchedule,
  testParityClassification,
  testParityCli,
  testStatsAndPairedComparison,
} from "./arena-kcheck/schedule-stats-parity.fake.ts";
import { TIMEOUT } from "./arena-kcheck/support.fake.ts";

const SCRIPT = path.resolve(import.meta.dirname, "./arena-kcheck.ts");

it.effect(
  "buildPairSchedule alternates AB/BA across every pair count",
  testPairSchedule,
  TIMEOUT
);

it.effect(
  "computeStats and computePairedComparison satisfy order and delta invariants",
  testStatsAndPairedComparison,
  TIMEOUT
);

it.effect(
  "classifyParityExit, diffParityCase, and evaluateParityVerdict fail closed across all states",
  testParityClassification,
  TIMEOUT
);

it(
  "resolveBuildPaths, parseSha256Sums, countProfileWarnings, and pinned Arena constants hold",
  testBuildPathsAndConstants
);

it.effect(
  "parity CLI records receipts and fails closed on wrong accepts and regressions",
  () => testParityCli(SCRIPT),
  TIMEOUT
);

it(
  "parseDiffArgs and parseLimitsArgs validate options and fail closed on invalid args",
  testParseDiffAndLimitsArgs
);

it.effect(
  "normalizeRustSymbol, parsePerfReport, and diffPerfSamples preserve symbol alignment and delta invariants",
  testNormalizeAndDiffPerfSamples,
  TIMEOUT
);

it.effect(
  "classifyLimitProbe, findMinAcceptedLimit, and compareLimits solve exact thresholds and fail closed",
  testLimitsSolver,
  TIMEOUT
);

it.live(
  "compareLimits streams rows live, enforces bounded --jobs concurrency, reports TIMEOUT/BUDGET/ERROR fail-closed, and stops cleanly on abort",
  testCompareLimitsStreaming,
  TIMEOUT
);

it.effect(
  "limits and diff CLI execute end-to-end with stub scripts and fail closed on regressions and mismatches",
  () => testLimitsAndDiffCli(SCRIPT),
  TIMEOUT
);

it.effect(
  "limits CLI streams rows live, runs --jobs in parallel, enforces timeouts/budgets fail-closed, and kills children on SIGTERM/SIGINT",
  () => testLimitsCliStreaming(SCRIPT),
  TIMEOUT
);
