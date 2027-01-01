import * as A from "effect/Array";
import type * as E from "effect/Effect";
import * as Num from "effect/Number";
import * as Order from "effect/Order";
import * as Res from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  encodeTraceJson,
  type Sha256Digest,
  sha256Digest,
} from "../contract/index.ts";
import { decodeStrictUtf8 } from "../strict-utf8.ts";
import {
  buildDiagnosticEnvelope,
  DEFAULT_AUDIT_TIMEOUT_MS,
  DEFAULT_DIAGNOSTIC_HEAD_BYTES,
  DEFAULT_DIAGNOSTIC_TAIL_BYTES,
  type FailingTestSummary,
  MAX_AUDIT_TIMEOUT_MS,
  type TruncatedDiagnostic,
  validateAuditTimeoutMs,
} from "./audit-diagnostics.ts";

export const MAX_TIMEOUT_RETRIES = 1 as const;
export const DEFAULT_POLL_MS = 25;
export const MIN_POLL_MS = 1;
export const MAX_POLL_MS = 250;

export const AuditControlStatus = S.Literals([
  "PASS",
  "FAIL",
  "TIMEOUT",
  "INFRA_ERROR",
]);
export type AuditControlStatus = typeof AuditControlStatus.Type;

export const TimeoutKind = S.Literals(["none", "stalled", "hard_ceiling"]);
export type TimeoutKind = typeof TimeoutKind.Type;

export interface AuditTimeoutConfig {
  readonly timeoutMs?: number | undefined;
  readonly stallTimeoutMs?: number | undefined;
  readonly maxTimeoutMs?: number | undefined;
  readonly maxTimeoutRetries?: 0 | 1 | undefined;
  readonly diagnosticHeadBytes?: number | undefined;
  readonly diagnosticTailBytes?: number | undefined;
  readonly pollIntervalMs?: number | undefined;
}

export interface ResolvedAuditTimeoutConfig {
  readonly stallTimeoutMs: number;
  readonly maxTimeoutMs: number;
  readonly maxTimeoutRetries: 0 | 1;
  readonly diagnosticHeadBytes: number;
  readonly diagnosticTailBytes: number;
  readonly pollIntervalMs: number;
}

export const resolveAuditTimeoutConfig = (
  cfg: AuditTimeoutConfig = {}
): Res.Result<ResolvedAuditTimeoutConfig, string> => {
  const baseRes = validateAuditTimeoutMs(
    cfg.timeoutMs ?? DEFAULT_AUDIT_TIMEOUT_MS
  );
  if (Res.isFailure(baseRes)) return Res.fail(baseRes.failure);
  const base = baseRes.success;

  const stallRes = validateAuditTimeoutMs(cfg.stallTimeoutMs ?? base);
  if (Res.isFailure(stallRes)) return Res.fail(stallRes.failure);
  const stallTimeoutMs = stallRes.success;

  const defaultMax = Num.clamp(stallTimeoutMs * 2, {
    minimum: base,
    maximum: MAX_AUDIT_TIMEOUT_MS,
  });
  const maxRes = validateAuditTimeoutMs(cfg.maxTimeoutMs ?? defaultMax);
  if (Res.isFailure(maxRes)) return Res.fail(maxRes.failure);
  const maxTimeoutMs = maxRes.success;
  if (maxTimeoutMs < stallTimeoutMs)
    return Res.fail(
      `Invalid maxTimeoutMs: ${String(maxTimeoutMs)} must be >= stallTimeoutMs ${String(stallTimeoutMs)}`
    );

  const retries: number = cfg.maxTimeoutRetries ?? MAX_TIMEOUT_RETRIES;
  if (retries !== 0 && retries !== 1)
    return Res.fail(
      `Invalid maxTimeoutRetries: expected 0 or 1, got ${String(retries)}`
    );

  const headBytes = cfg.diagnosticHeadBytes ?? DEFAULT_DIAGNOSTIC_HEAD_BYTES;
  const tailBytes = cfg.diagnosticTailBytes ?? DEFAULT_DIAGNOSTIC_TAIL_BYTES;
  if (!Number.isSafeInteger(headBytes) || headBytes < 0)
    return Res.fail(`Invalid diagnosticHeadBytes: ${String(headBytes)}`);
  if (!Number.isSafeInteger(tailBytes) || tailBytes < 1)
    return Res.fail(`Invalid diagnosticTailBytes: ${String(tailBytes)}`);

  const rawPoll =
    cfg.pollIntervalMs ??
    Math.min(stallTimeoutMs, maxTimeoutMs, DEFAULT_POLL_MS);
  const pollIntervalMs = Num.clamp(Math.floor(rawPoll), {
    minimum: MIN_POLL_MS,
    maximum: MAX_POLL_MS,
  });

  return Res.succeed({
    stallTimeoutMs,
    maxTimeoutMs,
    maxTimeoutRetries: retries,
    diagnosticHeadBytes: headBytes,
    diagnosticTailBytes: tailBytes,
    pollIntervalMs,
  });
};

export interface ControlAttemptRecord {
  readonly attempt: 1 | 2;
  readonly status: AuditControlStatus;
  readonly exitCode: number | null;
  readonly timedOut: boolean;
  readonly timeoutKind: TimeoutKind;
  readonly durationMs: number;
  readonly lastProgressMs: number;
  readonly progressEvents: number;
  readonly errorTail: string;
  readonly diagnostic: TruncatedDiagnostic;
  readonly failingTests: FailingTestSummary;
}

export interface ControlExecutionReceipt {
  readonly id: string;
  readonly status: AuditControlStatus;
  readonly attempts: 1 | 2;
  readonly retriedOnTimeout: boolean;
  readonly exitCode: number | null;
  readonly timedOut: boolean;
  readonly timeoutKind: TimeoutKind;
  readonly durationMs: number;
  readonly progressEvents: number;
  readonly diagnostic: TruncatedDiagnostic;
  readonly errorTail: string;
  readonly failingTests: FailingTestSummary;
  readonly attemptHistory: ReadonlyArray<ControlAttemptRecord>;
}

export interface ControlBatchReport {
  readonly ok: boolean;
  readonly total: number;
  readonly passed: number;
  readonly failed: number;
  readonly timedOut: number;
  readonly infraErrors: number;
  readonly retriedCount: number;
  readonly controls: ReadonlyArray<ControlExecutionReceipt>;
  readonly verdictDigest: Sha256Digest;
}

export interface ControlRunContext {
  readonly attempt: 1 | 2;
  readonly reportProgress: (event?: {
    readonly bytes?: number | undefined;
  }) => E.Effect<void>;
  readonly stallTimeoutMs: number;
  readonly maxTimeoutMs: number;
  readonly remainingMs: E.Effect<number>;
}

export interface ControlRunResult {
  readonly status?: AuditControlStatus | undefined;
  readonly exitCode: number | null;
  readonly stdout?: string | undefined;
  readonly stderr?: string | undefined;
  readonly timedOut?: boolean | undefined;
  readonly timeoutKind?: TimeoutKind | undefined;
  readonly message?: string | undefined;
}

export interface AuditControlSpec {
  readonly id: string;
  readonly run: (ctx: ControlRunContext) => E.Effect<ControlRunResult, Error>;
}

export interface WatchdogOutcome<T> {
  readonly value: T | null;
  readonly timedOut: boolean;
  readonly timeoutKind: TimeoutKind;
  readonly durationMs: number;
  readonly lastProgressMs: number;
  readonly progressEvents: number;
}

interface ValidatedControlResult {
  readonly status: AuditControlStatus | undefined;
  readonly exitCode: number | null;
  readonly stdout: string | undefined;
  readonly stderr: string | undefined;
  readonly timedOut: boolean | undefined;
  readonly timeoutKind: TimeoutKind | undefined;
  readonly message: string | undefined;
}

const makeInfraReceipt = (
  id: string,
  message: string,
  headBytes: number,
  tailBytes: number
): ControlExecutionReceipt => {
  const env = buildDiagnosticEnvelope({
    stderr: message,
    headBytes,
    tailBytes,
  });
  const attempt: ControlAttemptRecord = {
    attempt: 1,
    status: "INFRA_ERROR",
    exitCode: null,
    timedOut: false,
    timeoutKind: "none",
    durationMs: 0,
    lastProgressMs: 0,
    progressEvents: 0,
    errorTail: env.errorTail,
    diagnostic: env.diagnostic,
    failingTests: env.failingTests,
  };
  return {
    id,
    status: "INFRA_ERROR",
    attempts: 1,
    retriedOnTimeout: false,
    exitCode: null,
    timedOut: false,
    timeoutKind: "none",
    durationMs: 0,
    progressEvents: 0,
    diagnostic: env.diagnostic,
    errorTail: env.errorTail,
    failingTests: env.failingTests,
    attemptHistory: [attempt],
  };
};

const describeKind = (raw: unknown): string => {
  if (raw === null) return "null";
  if (A.isArray(raw)) return "array";
  return typeof raw;
};

const safeStringify = (raw: unknown): string => {
  if (typeof raw === "string") return raw;
  return Res.getOrElse(
    Res.try(() => encodeTraceJson(raw)),
    () => describeKind(raw)
  );
};

type JsonVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | ReadonlyArray<JsonVal>
  | { readonly [key: string]: JsonVal };

const isPlainObject = (v: unknown): v is Record<string, JsonVal> =>
  typeof v === "object" && v !== null && !A.isArray(v);

const parseStatusField = (
  raw: unknown
): Res.Result<AuditControlStatus | undefined, string> => {
  if (raw === undefined) return Res.succeed(undefined);
  if (S.is(AuditControlStatus)(raw)) return Res.succeed(raw);
  return Res.fail(`Invalid control status: ${safeStringify(raw)}`);
};

const parseTimeoutKindField = (
  raw: unknown
): Res.Result<TimeoutKind | undefined, string> => {
  if (raw === undefined) return Res.succeed(undefined);
  if (S.is(TimeoutKind)(raw)) return Res.succeed(raw);
  return Res.fail(`Invalid control timeoutKind: ${safeStringify(raw)}`);
};

const decodeTextField = (
  val: unknown,
  field: string
): Res.Result<string | undefined, string> => {
  if (val === undefined) return Res.succeed(undefined);
  if (typeof val === "string") return Res.succeed(val);
  if (val instanceof Uint8Array) {
    return Res.try({
      try: () => decodeStrictUtf8(val),
      catch: () => `Invalid UTF-8 in control ${field}`,
    });
  }
  return Res.fail(`Invalid control ${field}: expected string or Uint8Array`);
};

const validateControlRunResult = (
  raw: unknown
): Res.Result<ValidatedControlResult, string> => {
  if (!isPlainObject(raw))
    return Res.fail(
      `Invalid control result: expected plain object, got ${describeKind(raw)}`
    );
  const statusRes = parseStatusField(raw["status"]);
  if (Res.isFailure(statusRes)) return Res.fail(statusRes.failure);
  const status = statusRes.success;

  const rawExit = raw["exitCode"];
  if (
    rawExit !== undefined &&
    rawExit !== null &&
    (typeof rawExit !== "number" || !Number.isSafeInteger(rawExit))
  )
    return Res.fail(`Invalid control exitCode: ${safeStringify(rawExit)}`);
  if (rawExit === undefined && status === undefined)
    return Res.fail("Invalid control result: missing both status and exitCode");
  const exitCode: number | null = rawExit ?? null;

  const stdoutRes = decodeTextField(raw["stdout"], "stdout");
  if (Res.isFailure(stdoutRes)) return Res.fail(stdoutRes.failure);
  const stderrRes = decodeTextField(raw["stderr"], "stderr");
  if (Res.isFailure(stderrRes)) return Res.fail(stderrRes.failure);

  const rawMsg = raw["message"];
  if (rawMsg !== undefined && typeof rawMsg !== "string")
    return Res.fail("Invalid control message: expected string");

  const rawTimedOut = raw["timedOut"];
  if (rawTimedOut !== undefined && typeof rawTimedOut !== "boolean")
    return Res.fail("Invalid control timedOut: expected boolean");

  const timeoutKindRes = parseTimeoutKindField(raw["timeoutKind"]);
  if (Res.isFailure(timeoutKindRes)) return Res.fail(timeoutKindRes.failure);

  return Res.succeed({
    status,
    exitCode,
    stdout: stdoutRes.success,
    stderr: stderrRes.success,
    timedOut: rawTimedOut,
    timeoutKind: timeoutKindRes.success,
    message: rawMsg,
  });
};

const isPassingReceipt = (c: ControlExecutionReceipt): boolean =>
  c.status === "PASS" &&
  !c.timedOut &&
  (c.exitCode === null || c.exitCode === 0);

const makeInfraAttempt = (
  attempt: 1 | 2,
  message: string,
  durationMs: number,
  cfg: ResolvedAuditTimeoutConfig
): ControlAttemptRecord => {
  const env = buildDiagnosticEnvelope({
    stderr: message,
    headBytes: cfg.diagnosticHeadBytes,
    tailBytes: cfg.diagnosticTailBytes,
  });
  return {
    attempt,
    status: "INFRA_ERROR",
    exitCode: null,
    timedOut: false,
    timeoutKind: "none",
    durationMs,
    lastProgressMs: 0,
    progressEvents: 0,
    errorTail: env.errorTail,
    diagnostic: env.diagnostic,
    failingTests: env.failingTests,
  };
};

export const byControlId: Order.Order<ControlExecutionReceipt> = Order.mapInput(
  Order.String,
  (r: ControlExecutionReceipt) => r.id
);

const computeVerdictDigest = (
  controls: ReadonlyArray<ControlExecutionReceipt>
): Sha256Digest =>
  sha256Digest(
    encodeTraceJson([
      "proofseam:audit-controls/1",
      A.map(controls, (c) => ({
        id: c.id,
        status: c.status,
        attempts: c.attempts,
        retriedOnTimeout: c.retriedOnTimeout,
        exitCode: c.exitCode,
        timedOut: c.timedOut,
        timeoutKind: c.timeoutKind,
        errorTail: c.errorTail,
        failingTests: c.failingTests,
      })),
    ])
  );

export const mergeControlBatchReports = (
  reports: ReadonlyArray<ControlBatchReport>
): ControlBatchReport => {
  const combined = A.flatMap(reports, (r) => r.controls);
  const sorted = A.sort(combined, byControlId);
  const passed = A.filter(sorted, isPassingReceipt).length;
  const failed = A.filter(sorted, (c) => c.status === "FAIL").length;
  const timedOut = A.filter(sorted, (c) => c.status === "TIMEOUT").length;
  const infraErrors = A.filter(
    sorted,
    (c) => c.status === "INFRA_ERROR"
  ).length;
  const retriedCount = A.filter(sorted, (c) => c.retriedOnTimeout).length;
  const ok = sorted.length > 0 && passed === sorted.length;
  return {
    ok,
    total: sorted.length,
    passed,
    failed,
    timedOut,
    infraErrors,
    retriedCount,
    controls: sorted,
    verdictDigest: computeVerdictDigest(sorted),
  };
};

export const formatControlBatchText = (report: ControlBatchReport): string => {
  const head = `controls: ${report.ok ? "PASS" : "FAIL"} (${String(report.passed)}/${String(report.total)} passed, ${String(report.failed)} failed, ${String(report.timedOut)} timed out, ${String(report.infraErrors)} infra errors, ${String(report.retriedCount)} retried)`;
  const rows = A.flatMap(report.controls, (c) => {
    const meta = `  [${c.status}] ${c.id} (attempts=${String(c.attempts)}, retried=${String(c.retriedOnTimeout)}, exit=${c.exitCode === null ? "null" : String(c.exitCode)}, timeout=${c.timeoutKind}, ${String(c.durationMs)}ms)`;
    if (c.status === "PASS") return [meta];
    const failLines = A.map(
      c.failingTests.items,
      (item) => `    failing [${item.framework}] ${item.name}: ${item.headline}`
    );
    const tail = c.errorTail === "" ? [] : [`    tail: ${c.errorTail}`];
    return [meta, ...failLines, ...tail];
  });
  return A.join([head, ...rows, `digest: ${report.verdictDigest}`], "\n");
};

const mdCode = (raw: string): string =>
  `\`${Str.replaceAll("|", "\\|")(Str.replaceAll("`", "'")(Str.replaceAll(/\r?\n/gu, " ")(raw)))}\``;

export const formatControlBatchMarkdown = (
  report: ControlBatchReport
): string => {
  const head = `### Proofseam Controls: \`${report.ok ? "PASS" : "FAIL"}\`\nPassed: \`${String(report.passed)}/${String(report.total)}\` | Failed: \`${String(report.failed)}\` | Timed out: \`${String(report.timedOut)}\` | Infra errors: \`${String(report.infraErrors)}\` | Retried: \`${String(report.retriedCount)}\``;
  const rows = A.map(
    report.controls,
    (c) =>
      `| ${mdCode(c.id)} | \`${c.status}\` | \`${String(c.attempts)}\` | \`${c.timeoutKind}\` | \`${String(c.failingTests.failedCount)}\` | ${c.errorTail === "" ? "-" : mdCode(c.errorTail)} |`
  );
  const table = `| Control | Status | Attempts | Timeout | Failing tests | Tail |\n| --- | --- | --- | --- | --- | --- |\n${A.join(rows, "\n")}`;
  return `${head}\n\n${table}\n\nDigest: \`${report.verdictDigest}\``;
};

export const auditRunnerOps = {
  computeVerdictDigest,
  isPassingReceipt,
  isPlainObject,
  makeInfraAttempt,
  makeInfraReceipt,
  validateControlRunResult,
};
