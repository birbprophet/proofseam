import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import {
  type MetricStats,
  type PairComparisonSummary,
  type PairSample,
  type ParityCaseOutcome,
  type ParityDiffKind,
  type ParityExpected,
  type ParityOutcome,
  type RunLabel,
  SHA256_PATTERN,
} from "./types.ts";

const profileWarningPattern =
  /warning:.*profile|profile.*mismatch|no profile data|corrupt|invalid profile/iu;

export const buildPairSchedule = (
  pairs: number
): ReadonlyArray<readonly [RunLabel, RunLabel]> => {
  const schedule: Array<readonly [RunLabel, RunLabel]> = [];
  for (let i = 0; i < pairs; i += 1) {
    schedule.push(i % 2 === 0 ? ["ref", "cand"] : ["cand", "ref"]);
  }
  return schedule;
};

export const computeStats = (values: ReadonlyArray<number>): MetricStats => {
  if (values.length === 0) {
    return { min: 0, max: 0, median: 0, spread: 0 };
  }
  const sorted = Arr.sort(
    values,
    Order.make((a: number, b: number) => {
      if (a < b) return -1;
      if (a > b) return 1;
      return 0;
    })
  );
  const min = sorted[0] ?? 0;
  const max = sorted[sorted.length - 1] ?? 0;
  const mid = Math.floor(sorted.length / 2);
  const median =
    sorted.length % 2 === 1
      ? (sorted[mid] ?? 0)
      : ((sorted[mid - 1] ?? 0) + (sorted[mid] ?? 0)) / 2;
  return { min, max, median, spread: max - min };
};

export const computePairedComparison = (
  samples: ReadonlyArray<PairSample>
): PairComparisonSummary => {
  const refStats = computeStats(Arr.map(samples, (s) => s.ref));
  const candStats = computeStats(Arr.map(samples, (s) => s.cand));
  const deltaStats = computeStats(Arr.map(samples, (s) => s.cand - s.ref));
  const pctMedian =
    refStats.median === 0
      ? 0
      : ((candStats.median - refStats.median) / refStats.median) * 100;
  return { ref: refStats, cand: candStats, delta: deltaStats, pctMedian };
};

export const countProfileWarnings = (stderr: string): number =>
  Arr.filter(Str.split("\n")(stderr), (line) =>
    profileWarningPattern.test(line)
  ).length;

export const parseSha256Sums = (
  content: string
): ReadonlyMap<string, string> => {
  const map = new Map<string, string>();
  for (const rawLine of Str.split("\n")(content)) {
    const line = Str.trim(rawLine);
    if (line === "") continue;
    const match = /^([0-9a-fA-F]{64})\s+\*?(.+)$/u.exec(line);
    if (match === null) continue;
    const digest = Str.toLowerCase(match[1] ?? "");
    const fileName = Str.trim(match[2] ?? "");
    if (SHA256_PATTERN.test(digest) && fileName !== "") {
      map.set(fileName, digest);
    }
  }
  return map;
};

export const classifyParityExit = (options: {
  readonly exitCode: number | null;
  readonly timedOut: boolean;
}): ParityOutcome => {
  if (options.timedOut) return "timeout";
  if (options.exitCode === null) return "signal";
  if (options.exitCode === 0) return "accept";
  if (options.exitCode === 1) return "reject";
  if (options.exitCode === 2) return "io";
  if (options.exitCode === 3) return "policy";
  return "error";
};

export const diffParityCase = (options: {
  readonly expected: ParityExpected;
  readonly refResult: ParityCaseOutcome;
  readonly candResult: ParityCaseOutcome;
}): ParityDiffKind => {
  const { expected, refResult, candResult } = options;
  if (expected === "reject" && candResult.outcome === "accept") {
    return "wrong_accept";
  }
  if (refResult.outcome === candResult.outcome) {
    if (
      candResult.outcome === "accept" &&
      refResult.stdoutSha256 !== candResult.stdoutSha256
    ) {
      return "accept_stdout_mismatch";
    }
    if (refResult.exitCode !== candResult.exitCode) {
      return "other_diff";
    }
    return "match";
  }
  if (expected === "accept") {
    if (refResult.outcome !== "accept" && candResult.outcome === "accept") {
      return "gain";
    }
    if (refResult.outcome === "accept" && candResult.outcome !== "accept") {
      return "regression";
    }
    return "other_diff";
  }
  if (refResult.outcome !== "reject" && candResult.outcome === "reject") {
    return "gain";
  }
  if (refResult.outcome === "reject" && candResult.outcome !== "reject") {
    return "regression";
  }
  return "other_diff";
};

export const evaluateParityVerdict = (options: {
  readonly wrongAccepts: ReadonlyArray<string>;
  readonly diffs: ReadonlyArray<{
    readonly kind: Exclude<ParityDiffKind, "match">;
  }>;
  readonly failOnDiff: boolean;
}): { readonly ok: boolean; readonly reasons: ReadonlyArray<string> } => {
  const { wrongAccepts, diffs, failOnDiff } = options;
  const reasons: Array<string> = [];
  if (wrongAccepts.length > 0) {
    reasons.push(`wrong_accepts=${String(wrongAccepts.length)}`);
  }
  const regressions = Arr.filter(diffs, (d) => d.kind === "regression").length;
  if (regressions > 0) reasons.push(`regressions=${String(regressions)}`);
  const stdoutMismatches = Arr.filter(
    diffs,
    (d) => d.kind === "accept_stdout_mismatch"
  ).length;
  if (stdoutMismatches > 0) {
    reasons.push(`accept_stdout_mismatches=${String(stdoutMismatches)}`);
  }
  const otherDiffs = Arr.filter(diffs, (d) => d.kind === "other_diff").length;
  if (otherDiffs > 0) reasons.push(`other_diffs=${String(otherDiffs)}`);
  const gains = Arr.filter(diffs, (d) => d.kind === "gain").length;
  if (failOnDiff && gains > 0) reasons.push(`gains=${String(gains)}`);
  return { ok: reasons.length === 0, reasons };
};
