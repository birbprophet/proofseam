import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { runtimeOps } from "./runtime.ts";
import { classifyParityExit } from "./stats-parity.ts";
import type {
  LimitComparisonRow,
  LimitProbeResult,
  LimitSearchResult,
} from "./types.ts";

export const classifyLimitProbe = (options: {
  readonly exitCode: number | null;
  readonly timedOut: boolean;
  readonly stdoutSha256: string;
}): LimitProbeResult => {
  const outcome = classifyParityExit({
    exitCode: options.exitCode,
    timedOut: options.timedOut,
  });
  if (outcome === "accept") {
    return { status: "accept", stdoutSha256: options.stdoutSha256 };
  }
  if (outcome === "reject") {
    return { status: "limit_reject" };
  }
  return {
    status: "error",
    reason:
      outcome === "error" ? `exit_code_${String(options.exitCode)}` : outcome,
  };
};

const searchErrorResult = (
  limit: number,
  reason: string,
  probes: number
): LimitSearchResult => {
  if (reason === "budget_exceeded") {
    return {
      ok: false,
      reason: "budget_exceeded",
      detail: `limit ${String(limit)}: ${reason}`,
      probes,
    };
  }
  if (reason === "aborted") {
    return {
      ok: false,
      reason: "aborted",
      detail: `limit ${String(limit)}: ${reason}`,
      probes,
    };
  }
  return {
    ok: false,
    reason: "probe_error",
    detail: `limit ${String(limit)}: ${reason}`,
    probes,
  };
};

export const findMinAcceptedLimit = async (options: {
  readonly cap: number;
  readonly probe: (limit: number) => Promise<LimitProbeResult>;
}): Promise<LimitSearchResult> => {
  const { cap, probe } = options;
  if (!Number.isSafeInteger(cap) || cap < 1) {
    return {
      ok: false,
      reason: "invalid_cap",
      detail: `cap must be a positive safe integer, got ${String(cap)}`,
      probes: 0,
    };
  }

  let probes = 0;
  let lastReject = 0;
  let current = 1;
  let firstAccept: number | undefined;
  let acceptSha = "";

  for (;;) {
    const res = await probe(current);
    probes += 1;
    if (res.status === "error") {
      return searchErrorResult(current, res.reason, probes);
    }
    if (res.status === "accept") {
      firstAccept = current;
      acceptSha = res.stdoutSha256;
      break;
    }
    lastReject = current;
    if (current >= cap) {
      return {
        ok: false,
        reason: "cap_exceeded",
        detail: `rejected at cap ${String(cap)}`,
        probes,
      };
    }
    current = current > Math.floor(cap / 2) ? cap : current * 2;
  }

  let lo = lastReject;
  let hi = firstAccept;

  while (lo + 1 < hi) {
    const mid = lo + Math.floor((hi - lo) / 2);
    const res = await probe(mid);
    probes += 1;
    if (res.status === "error") {
      return searchErrorResult(mid, res.reason, probes);
    }
    if (res.status === "accept") {
      if (res.stdoutSha256 !== acceptSha) {
        return {
          ok: false,
          reason: "non_monotonic",
          detail: `stdout mismatch between limit ${String(hi)} and ${String(mid)}`,
          probes,
        };
      }
      hi = mid;
      acceptSha = res.stdoutSha256;
    } else {
      lo = mid;
    }
  }

  if (hi < cap) {
    const nextRes = await probe(hi + 1);
    probes += 1;
    if (nextRes.status === "error") {
      return searchErrorResult(hi + 1, nextRes.reason, probes);
    }
    if (nextRes.status === "limit_reject") {
      return {
        ok: false,
        reason: "non_monotonic",
        detail: `accepted at ${String(hi)} but rejected at ${String(hi + 1)}`,
        probes,
      };
    }
    if (nextRes.stdoutSha256 !== acceptSha) {
      return {
        ok: false,
        reason: "non_monotonic",
        detail: `stdout mismatch between limit ${String(hi)} and ${String(hi + 1)}`,
        probes,
      };
    }
  }

  return {
    ok: true,
    minAccepted: hi,
    stdoutSha256: acceptSha,
    probes,
  };
};

export const formatLimitRow = (row: LimitComparisonRow): string => {
  const refText = row.refMin === null ? "-" : String(row.refMin);
  const candText = row.candMin === null ? "-" : String(row.candMin);
  const deltaText =
    row.delta === null ? "-" : runtimeOps.formatSigned(row.delta, 0);
  const statusText =
    row.detail === undefined || row.detail === ""
      ? row.status
      : `${row.status} (${row.detail})`;
  return Arr.join(
    [row.file, row.flag, refText, candText, deltaText, statusText],
    "\t"
  );
};

export const failureStatusForSearch = (
  res: Extract<LimitSearchResult, { readonly ok: false }>
): "TIMEOUT" | "BUDGET" | "ERROR" => {
  if (res.reason === "budget_exceeded") return "BUDGET";
  if (res.reason === "probe_error" && Str.endsWith(": timeout")(res.detail)) {
    return "TIMEOUT";
  }
  return "ERROR";
};
