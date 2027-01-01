import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Order from "effect/Order";

import {
  failureStatusForSearch,
  findMinAcceptedLimit,
} from "./limits-search.ts";
import { runtimeOps } from "./runtime.ts";
import {
  DEFAULT_LIMIT_CAPS,
  type LimitComparisonRow,
  type LimitComparisonSummary,
  type LimitFlag,
  type LimitProbeResult,
  type RunLabel,
} from "./types.ts";

export const compareLimits = async (options: {
  readonly files: ReadonlyArray<string>;
  readonly flags: ReadonlyArray<LimitFlag>;
  readonly caps?: Partial<Record<LimitFlag, number>>;
  readonly failOnRegression?: boolean;
  readonly jobs?: number;
  readonly fileTimeoutMs?: number;
  readonly isAborted?: () => boolean;
  readonly abortReason?: () => string | null;
  readonly onRow?: (row: LimitComparisonRow) => void;
  readonly probe: (req: {
    readonly side: RunLabel;
    readonly file: string;
    readonly flag: LimitFlag;
    readonly limit: number;
    readonly remainingFileMs?: number;
  }) => Promise<LimitProbeResult>;
}): Promise<LimitComparisonSummary> => {
  const failOnRegression = options.failOnRegression ?? true;
  const requestedJobs = options.jobs ?? 1;
  const workerCount = Num.clamp(requestedJobs, {
    minimum: 1,
    maximum: Math.max(1, options.files.length),
  });
  const fileTimeoutMs = options.fileTimeoutMs;
  const taggedRows: Array<{
    readonly fileIdx: number;
    readonly flagIdx: number;
    readonly row: LimitComparisonRow;
  }> = [];
  interface LimitRunState {
    checked: number;
    improved: number;
    same: number;
    regressed: number;
    timedOut: number;
    budgeted: number;
    errored: number;
    maxRegression: number;
    firstFailure: string | null;
    nextFileIndex: number;
    sawAborted: boolean;
  }
  const state: LimitRunState = {
    checked: 0,
    improved: 0,
    same: 0,
    regressed: 0,
    timedOut: 0,
    budgeted: 0,
    errored: 0,
    maxRegression: 0,
    firstFailure: null,
    nextFileIndex: 0,
    sawAborted: false,
  };
  const isRunAborted = (): boolean =>
    state.sawAborted || options.isAborted?.() === true;

  const recordRow = (
    fileIdx: number,
    flagIdx: number,
    row: LimitComparisonRow
  ): void => {
    taggedRows.push({ fileIdx, flagIdx, row });
    if (row.status === "IMPROVED") {
      state.checked += 1;
      state.improved += 1;
    } else if (row.status === "SAME") {
      state.checked += 1;
      state.same += 1;
    } else if (row.status === "REGRESSED") {
      state.checked += 1;
      state.regressed += 1;
      if (row.delta !== null && row.delta > state.maxRegression) {
        state.maxRegression = row.delta;
      }
    } else if (row.status === "TIMEOUT") {
      state.timedOut += 1;
      state.firstFailure ??= row.detail ?? `timeout ${row.file} --${row.flag}`;
    } else if (row.status === "BUDGET") {
      state.budgeted += 1;
      state.firstFailure ??= row.detail ?? `budget ${row.file} --${row.flag}`;
    } else {
      state.errored += 1;
      state.firstFailure ??= row.detail ?? `error ${row.file} --${row.flag}`;
    }
    options.onRow?.(row);
  };

  const runFile = async (fileIdx: number, file: string): Promise<void> => {
    const fileStarted = runtimeOps.readMonotonicNanos();
    const deadlineNanos =
      fileTimeoutMs === undefined
        ? undefined
        : fileStarted + BigInt(fileTimeoutMs) * 1_000_000n;
    const isFileBudgetExpired = (): boolean =>
      deadlineNanos !== undefined &&
      runtimeOps.readMonotonicNanos() >= deadlineNanos;
    const getRemainingFileMs = (): number | undefined => {
      if (fileTimeoutMs === undefined) return undefined;
      const usedMs = runtimeOps.elapsedMs(
        fileStarted,
        runtimeOps.readMonotonicNanos()
      );
      return Math.max(0, fileTimeoutMs - usedMs);
    };

    const guardedProbe = async (
      side: RunLabel,
      flag: LimitFlag,
      limit: number
    ): Promise<LimitProbeResult> => {
      if (isRunAborted()) {
        state.sawAborted = true;
        return { status: "error", reason: "aborted" };
      }
      const remainingFileMs = getRemainingFileMs();
      if (
        (remainingFileMs !== undefined && remainingFileMs <= 0) ||
        isFileBudgetExpired()
      ) {
        return { status: "error", reason: "budget_exceeded" };
      }
      const probeReq =
        remainingFileMs === undefined
          ? { side, file, flag, limit }
          : { side, file, flag, limit, remainingFileMs };
      const res = await options.probe(probeReq);
      if (
        isRunAborted() ||
        (res.status === "error" && res.reason === "aborted")
      ) {
        state.sawAborted = true;
        return { status: "error", reason: "aborted" };
      }
      if (isFileBudgetExpired()) {
        return { status: "error", reason: "budget_exceeded" };
      }
      return res;
    };

    for (let flagIdx = 0; flagIdx < options.flags.length; flagIdx += 1) {
      if (isRunAborted()) return;
      const flag = options.flags[flagIdx];
      if (flag === undefined) continue;
      const remainingBeforeFlag = getRemainingFileMs();
      if (
        (remainingBeforeFlag !== undefined && remainingBeforeFlag <= 0) ||
        isFileBudgetExpired()
      ) {
        recordRow(fileIdx, flagIdx, {
          file,
          flag,
          refMin: null,
          candMin: null,
          delta: null,
          status: "BUDGET",
          refProbes: 0,
          candProbes: 0,
          detail: `exceeded file_timeout_ms=${String(fileTimeoutMs)}`,
        });
        return;
      }

      const cap = options.caps?.[flag] ?? DEFAULT_LIMIT_CAPS[flag];
      const refRes = await findMinAcceptedLimit({
        cap,
        probe: (limit) => guardedProbe("ref", flag, limit),
      });
      if (!refRes.ok) {
        if (refRes.reason === "aborted" || isRunAborted()) {
          state.sawAborted = true;
          return;
        }
        const status = failureStatusForSearch(refRes);
        const detail =
          status === "BUDGET" && fileTimeoutMs !== undefined
            ? `ref ${file} --${flag}: exceeded file_timeout_ms=${String(fileTimeoutMs)}`
            : `ref ${file} --${flag}: ${refRes.reason} (${refRes.detail})`;
        recordRow(fileIdx, flagIdx, {
          file,
          flag,
          refMin: null,
          candMin: null,
          delta: null,
          status,
          refProbes: refRes.probes,
          candProbes: 0,
          detail,
        });
        if (status === "BUDGET" || status === "TIMEOUT") return;
        continue;
      }

      const candRes = await findMinAcceptedLimit({
        cap,
        probe: (limit) => guardedProbe("cand", flag, limit),
      });
      if (!candRes.ok) {
        if (candRes.reason === "aborted" || isRunAborted()) {
          state.sawAborted = true;
          return;
        }
        const status = failureStatusForSearch(candRes);
        const detail =
          status === "BUDGET" && fileTimeoutMs !== undefined
            ? `cand ${file} --${flag}: exceeded file_timeout_ms=${String(fileTimeoutMs)}`
            : `cand ${file} --${flag}: ${candRes.reason} (${candRes.detail})`;
        recordRow(fileIdx, flagIdx, {
          file,
          flag,
          refMin: refRes.minAccepted,
          candMin: null,
          delta: null,
          status,
          refProbes: refRes.probes,
          candProbes: candRes.probes,
          detail,
        });
        if (status === "BUDGET" || status === "TIMEOUT") return;
        continue;
      }

      if (candRes.minAccepted > refRes.minAccepted) {
        const refAtCand = await guardedProbe("ref", flag, candRes.minAccepted);
        if (isRunAborted()) return;
        if (refAtCand.status === "error") {
          if (refAtCand.reason === "aborted") {
            state.sawAborted = true;
            return;
          }
          let status: "TIMEOUT" | "BUDGET" | "ERROR" = "ERROR";
          if (refAtCand.reason === "budget_exceeded") {
            status = "BUDGET";
          } else if (refAtCand.reason === "timeout") {
            status = "TIMEOUT";
          }
          const detail =
            status === "BUDGET" && fileTimeoutMs !== undefined
              ? `ref ${file} --${flag}: exceeded file_timeout_ms=${String(fileTimeoutMs)}`
              : `ref ${file} --${flag}: probe_error (limit ${String(candRes.minAccepted)}: ${refAtCand.reason})`;
          recordRow(fileIdx, flagIdx, {
            file,
            flag,
            refMin: refRes.minAccepted,
            candMin: candRes.minAccepted,
            delta: candRes.minAccepted - refRes.minAccepted,
            status,
            refProbes: refRes.probes + 1,
            candProbes: candRes.probes,
            detail,
          });
          if (status === "BUDGET" || status === "TIMEOUT") return;
          continue;
        }
        if (refAtCand.status !== "accept") {
          recordRow(fileIdx, flagIdx, {
            file,
            flag,
            refMin: refRes.minAccepted,
            candMin: candRes.minAccepted,
            delta: candRes.minAccepted - refRes.minAccepted,
            status: "ERROR",
            refProbes: refRes.probes + 1,
            candProbes: candRes.probes,
            detail: `ref ${file} --${flag}: non_monotonic at cand_min=${String(candRes.minAccepted)}`,
          });
          continue;
        }
        if (refAtCand.stdoutSha256 !== candRes.stdoutSha256) {
          recordRow(fileIdx, flagIdx, {
            file,
            flag,
            refMin: refRes.minAccepted,
            candMin: candRes.minAccepted,
            delta: candRes.minAccepted - refRes.minAccepted,
            status: "ERROR",
            refProbes: refRes.probes + 1,
            candProbes: candRes.probes,
            detail: `stdout_mismatch ${file} --${flag} at cand_min=${String(candRes.minAccepted)}`,
          });
          continue;
        }
      }

      if (refRes.stdoutSha256 !== candRes.stdoutSha256) {
        recordRow(fileIdx, flagIdx, {
          file,
          flag,
          refMin: refRes.minAccepted,
          candMin: candRes.minAccepted,
          delta: candRes.minAccepted - refRes.minAccepted,
          status: "ERROR",
          refProbes: refRes.probes,
          candProbes: candRes.probes,
          detail: `stdout_mismatch ${file} --${flag} (ref_min=${String(refRes.minAccepted)}, cand_min=${String(candRes.minAccepted)})`,
        });
        continue;
      }

      const delta = candRes.minAccepted - refRes.minAccepted;
      let status: "IMPROVED" | "SAME" | "REGRESSED" = "SAME";
      if (delta < 0) {
        status = "IMPROVED";
      } else if (delta > 0) {
        status = "REGRESSED";
      }

      recordRow(fileIdx, flagIdx, {
        file,
        flag,
        refMin: refRes.minAccepted,
        candMin: candRes.minAccepted,
        delta,
        status,
        refProbes: refRes.probes,
        candProbes: candRes.probes,
      });
    }
  };

  const runWorker = async (): Promise<void> => {
    for (;;) {
      if (isRunAborted()) return;
      const idx = state.nextFileIndex;
      if (idx >= options.files.length) return;
      state.nextFileIndex += 1;
      const file = options.files[idx];
      if (file !== undefined) {
        await runFile(idx, file);
      }
    }
  };

  await Promise.all(Array.from({ length: workerCount }, () => runWorker()));

  const sortedRows = Arr.map(
    Arr.sort(
      taggedRows,
      Order.make(
        (
          a: {
            readonly fileIdx: number;
            readonly flagIdx: number;
            readonly row: LimitComparisonRow;
          },
          b: {
            readonly fileIdx: number;
            readonly flagIdx: number;
            readonly row: LimitComparisonRow;
          }
        ) => {
          if (a.fileIdx < b.fileIdx) return -1;
          if (a.fileIdx > b.fileIdx) return 1;
          if (a.flagIdx < b.flagIdx) return -1;
          if (a.flagIdx > b.flagIdx) return 1;
          return 0;
        }
      )
    ),
    (entry) => entry.row
  );

  const aborted = isRunAborted();
  const abortReason = aborted ? (options.abortReason?.() ?? "signal") : null;
  const ok =
    !aborted &&
    state.timedOut === 0 &&
    state.budgeted === 0 &&
    state.errored === 0 &&
    (!failOnRegression || state.regressed === 0);

  let failureReason: string | null = null;
  if (!ok) {
    if (aborted) {
      failureReason = `interrupted by ${abortReason ?? "signal"}`;
    } else if (state.firstFailure !== null) {
      const extras: Array<string> = [];
      if (state.timedOut > 0) {
        extras.push(`timed_out=${String(state.timedOut)}`);
      }
      if (state.budgeted > 0) {
        extras.push(`budgeted=${String(state.budgeted)}`);
      }
      if (state.errored > 0) {
        extras.push(`errors=${String(state.errored)}`);
      }
      if (failOnRegression && state.regressed > 0) {
        extras.push(`regressions=${String(state.regressed)}`);
      }
      failureReason =
        extras.length === 0
          ? state.firstFailure
          : `${state.firstFailure}; ${Arr.join(extras, " ")}`;
    } else {
      failureReason = `regressions=${String(state.regressed)} max_regression=${String(state.maxRegression)}`;
    }
  }

  return {
    checked: state.checked,
    improved: state.improved,
    same: state.same,
    regressed: state.regressed,
    timedOut: state.timedOut,
    budgeted: state.budgeted,
    errored: state.errored,
    aborted,
    maxRegression: state.maxRegression,
    ok,
    failureReason,
    rows: sortedRows,
  };
};
