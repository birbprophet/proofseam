import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import type { CliResult } from "../cli-commands.ts";
import * as Sh from "../cli-shared.ts";
import { runSeamRunner } from "./runner.ts";

const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });

const parsePositiveInt = (
  flag: string,
  raw: string | undefined,
  min: number,
  max: number
): R.Result<number | undefined, string> => {
  if (raw === undefined) return R.succeed(undefined);
  if (!/^[1-9]\d*$/u.test(raw))
    return R.fail(
      `Invalid ${flag}: expected integer in ${String(min)}..${String(max)}, got ${raw}`
    );
  const n = Number(raw);
  if (!Number.isSafeInteger(n) || n < min || n > max)
    return R.fail(
      `Out-of-range ${flag}: expected ${String(min)}..${String(max)}, got ${raw}`
    );
  return R.succeed(n);
};

const parseChangedFlags = (
  raw: ReadonlyArray<string>
): R.Result<ReadonlyArray<string>, string> => {
  const out: Array<string> = [];
  for (const item of raw) {
    for (const part of T.split(",")(item)) {
      const trimmed = T.trim(part);
      if (trimmed === "") return R.fail("Empty path in --changed");
      if (!C.isSeamRepoPath(trimmed))
        return R.fail(`Invalid repo-relative path in --changed: ${trimmed}`);
      out.push(trimmed);
    }
  }
  return R.succeed(C.sortStrings(out));
};

export const encodeSeamRunnerReport = S.encodeEffect(
  S.fromJsonString(C.SeamRunnerReport)
);

export const renderSeamRunnerText = (r: C.SeamRunnerReport): string => {
  const lines: Array<string> = [
    `proofseam seam-run: ${r.ok ? "PASS" : "FAIL"} (mode: ${r.mode}, jobs: ${String(r.concurrency)}, elapsed: ${String(r.totalElapsedMs)}ms/${String(r.totalWallClockCapMs)}ms)`,
  ];
  for (const v of r.scope.violations) {
    lines.push(
      `  scope-violation [${v.code}]${v.seamId === null ? "" : ` (${v.seamId})`}: ${v.message}`
    );
  }
  for (const p of r.preconditions) {
    if (!p.ok) lines.push(`  precondition [${p.status}] ${p.id}: ${p.message}`);
  }
  for (const s of r.seams) {
    lines.push(
      `  ${s.seamId} (${s.kind}): ${s.status.toUpperCase()} [cache=${s.cacheStatus}, mat=${s.materializationMode}, ${String(s.elapsedMs)}ms/${String(s.wallClockCapMs)}ms] ${s.message}`
    );
  }
  lines.push(
    `  summary: ${String(r.counts.passed)} passed, ${String(r.counts.cached)} cached, ${String(r.counts.skipped)} skipped, ${String(r.counts.failed)} failed, ${String(r.counts.timedOut)} timed-out, ${String(r.counts.cacheCorrupted)} cache-corrupted, ${String(r.counts.preconditionFailed)} precondition-failed`
  );
  return A.join(lines, "\n");
};

export const executeSeamRun = (cfg: {
  readonly manifest: O.Option<string>;
  readonly cwd: O.Option<string>;
  readonly baseDir: O.Option<string>;
  readonly changed: ReadonlyArray<string>;
  readonly cacheDir: O.Option<string>;
  readonly jobs: O.Option<string>;
  readonly seamTimeoutMs: O.Option<string>;
  readonly totalTimeoutMs: O.Option<string>;
  readonly full: boolean;
  readonly noCache: boolean;
  readonly json: boolean;
}): E.Effect<CliResult, Sh.ProofseamCliError> =>
  E.gen(function* () {
    const g = O.getOrUndefined;
    const jobsRes = parsePositiveInt(
      "--jobs",
      g(cfg.jobs),
      1,
      C.MAX_SEAM_CONCURRENCY
    );
    if (R.isFailure(jobsRes)) return yield* cf("usage", jobsRes.failure);
    const seamTimeoutRes = parsePositiveInt(
      "--seam-timeout-ms",
      g(cfg.seamTimeoutMs),
      C.MIN_WALL_CLOCK_CAP_MS,
      C.MAX_WALL_CLOCK_CAP_MS
    );
    if (R.isFailure(seamTimeoutRes))
      return yield* cf("usage", seamTimeoutRes.failure);
    const totalTimeoutRes = parsePositiveInt(
      "--total-timeout-ms",
      g(cfg.totalTimeoutMs),
      C.MIN_WALL_CLOCK_CAP_MS,
      C.MAX_WALL_CLOCK_CAP_MS
    );
    if (R.isFailure(totalTimeoutRes))
      return yield* cf("usage", totalTimeoutRes.failure);
    const changedRes =
      cfg.changed.length === 0
        ? R.succeed(undefined)
        : parseChangedFlags(cfg.changed);
    if (R.isFailure(changedRes)) return yield* cf("usage", changedRes.failure);
    const report = yield* runSeamRunner({
      cwd: g(cfg.cwd) ?? ".",
      manifestPath: g(cfg.manifest),
      baseDir: g(cfg.baseDir),
      changedFiles: changedRes.success,
      fullRun: cfg.full,
      cacheDir: g(cfg.cacheDir),
      noCache: cfg.noCache,
      concurrency: jobsRes.success,
      seamTimeoutMs: seamTimeoutRes.success,
      totalTimeoutMs: totalTimeoutRes.success,
    });
    const output = cfg.json
      ? yield* encodeSeamRunnerReport(report).pipe(
          E.mapError((e) => cf("encode", String(e)))
        )
      : renderSeamRunnerText(report);
    return {
      output,
      exitCode: report.ok ? 0 : 2,
      seamRun: report,
    } satisfies CliResult;
  });
