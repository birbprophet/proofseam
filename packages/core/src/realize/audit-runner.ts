import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as Clock from "effect/Clock";
import * as Def from "effect/Deferred";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Fn from "effect/Function";
import * as Num from "effect/Number";
import * as Order from "effect/Order";
import * as Ref from "effect/Ref";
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
  FailingTestSummary,
  MAX_AUDIT_TIMEOUT_MS,
  TruncatedDiagnostic,
  validateAuditTimeoutMs,
} from "./audit-diagnostics.ts";

export const MAX_TIMEOUT_RETRIES = 1 as const;
const DEFAULT_POLL_MS = 25;
const MIN_POLL_MS = 1;
const MAX_POLL_MS = 250;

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

const nanosToMs = (delta: bigint): number => {
  if (delta <= 0n) return 0;
  return Number(delta / 1_000_000n);
};

const msToNanos = (ms: number): bigint =>
  Number.isSafeInteger(ms)
    ? BigInt(ms) * 1_000_000n
    : BigInt(Math.floor(ms * 1_000_000));

export interface WatchdogOutcome<T> {
  readonly value: T | null;
  readonly timedOut: boolean;
  readonly timeoutKind: TimeoutKind;
  readonly durationMs: number;
  readonly lastProgressMs: number;
  readonly progressEvents: number;
}

export const runWithProgressWatchdog = <T, Err, R>(input: {
  readonly stallTimeoutMs: number;
  readonly maxTimeoutMs: number;
  readonly pollIntervalMs?: number | undefined;
  readonly work: (
    ctx: Pick<
      ControlRunContext,
      "reportProgress" | "stallTimeoutMs" | "maxTimeoutMs" | "remainingMs"
    >
  ) => E.Effect<T, Err, R>;
}): E.Effect<WatchdogOutcome<T>, Err, R> =>
  E.gen(function* () {
    const startNanos = yield* Clock.monotonicTimeNanos;
    const maxLimitNanos = msToNanos(input.maxTimeoutMs);
    const stallLimitNanos = msToNanos(input.stallTimeoutMs);
    const lastProgressRef = yield* Ref.make(startNanos);
    const progressCountRef = yield* Ref.make(0);
    const done = yield* Def.make<boolean>();
    const pollMs = Num.clamp(
      Math.floor(
        input.pollIntervalMs ??
          Math.min(input.stallTimeoutMs, input.maxTimeoutMs, DEFAULT_POLL_MS)
      ),
      { minimum: MIN_POLL_MS, maximum: MAX_POLL_MS }
    );

    const reportProgress = () =>
      E.flatMap(Clock.monotonicTimeNanos, (now) =>
        E.all(
          [
            Ref.set(lastProgressRef, now),
            Ref.update(progressCountRef, Num.increment),
          ],
          { concurrency: 1 }
        ).pipe(E.asVoid)
      );

    const remainingMs = E.map(Clock.monotonicTimeNanos, (now) =>
      Math.max(0, input.maxTimeoutMs - nanosToMs(now - startNanos))
    );

    const watch = E.suspend((): E.Effect<TimeoutKind> =>
      E.gen(function* () {
        const isDone = yield* Def.isDone(done);
        if (isDone) return yield* E.never;
        const now = yield* Clock.monotonicTimeNanos;
        const elapsedNanos = now - startNanos;
        if (elapsedNanos >= maxLimitNanos) return "hard_ceiling" as const;
        const last = yield* Ref.get(lastProgressRef);
        const idleNanos = now - last;
        if (idleNanos >= stallLimitNanos) return "stalled" as const;
        const elapsed = nanosToMs(elapsedNanos);
        const idle = nanosToMs(idleNanos);
        const nextWait = Math.max(
          1,
          Math.min(
            pollMs,
            input.maxTimeoutMs - elapsed,
            input.stallTimeoutMs - idle
          )
        );
        yield* E.sleep(nextWait);
        return yield* watch;
      })
    );

    const runWork = input
      .work({
        reportProgress,
        stallTimeoutMs: input.stallTimeoutMs,
        maxTimeoutMs: input.maxTimeoutMs,
        remainingMs,
      })
      .pipe(
        E.tap(() => Def.succeed(done, true)),
        E.map((value) => ({ _tag: "done" as const, value }))
      );

    const runWatch = watch.pipe(
      E.map((timeoutKind) => ({ _tag: "timeout" as const, timeoutKind }))
    );

    const raced = yield* E.raceFirst(runWork, runWatch);
    const endNanos = yield* Clock.monotonicTimeNanos;
    const lastNanos = yield* Ref.get(lastProgressRef);
    const progressEvents = yield* Ref.get(progressCountRef);
    const elapsedNanos = endNanos - startNanos;
    const idleNanos = endNanos - lastNanos;
    const durationMs = nanosToMs(elapsedNanos);
    const lastProgressMs = nanosToMs(lastNanos - startNanos);

    if (raced._tag === "timeout" && raced.timeoutKind !== "none")
      return {
        value: null,
        timedOut: true,
        timeoutKind: raced.timeoutKind,
        durationMs,
        lastProgressMs,
        progressEvents,
      };
    if (elapsedNanos >= maxLimitNanos)
      return {
        value: null,
        timedOut: true,
        timeoutKind: "hard_ceiling" as const,
        durationMs,
        lastProgressMs,
        progressEvents,
      };
    if (idleNanos >= stallLimitNanos)
      return {
        value: null,
        timedOut: true,
        timeoutKind: "stalled" as const,
        durationMs,
        lastProgressMs,
        progressEvents,
      };
    return {
      value: raced._tag === "done" ? raced.value : null,
      timedOut: false,
      timeoutKind: "none" as const,
      durationMs,
      lastProgressMs,
      progressEvents,
    };
  });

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

interface ValidatedControlResult {
  readonly status: AuditControlStatus | undefined;
  readonly exitCode: number | null;
  readonly stdout: string | undefined;
  readonly stderr: string | undefined;
  readonly timedOut: boolean | undefined;
  readonly timeoutKind: TimeoutKind | undefined;
  readonly message: string | undefined;
}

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

const runSingleAttempt = (
  spec: AuditControlSpec,
  attempt: 1 | 2,
  cfg: ResolvedAuditTimeoutConfig
): E.Effect<ControlAttemptRecord> =>
  E.gen(function* () {
    const startNanos = yield* Clock.monotonicTimeNanos;
    const ex = yield* E.exit(
      E.gen(function* () {
        if (!isPlainObject(spec) || typeof spec["run"] !== "function")
          return yield* E.die(
            new Error("Invalid control spec: missing run function")
          );
        const w = yield* runWithProgressWatchdog({
          stallTimeoutMs: cfg.stallTimeoutMs,
          maxTimeoutMs: cfg.maxTimeoutMs,
          pollIntervalMs: cfg.pollIntervalMs,
          work: (wctx) => spec.run({ attempt, ...wctx }),
        });
        if (w.timedOut) {
          const kind: TimeoutKind =
            w.timeoutKind === "none" ? "stalled" : w.timeoutKind;
          const limit =
            kind === "hard_ceiling" ? cfg.maxTimeoutMs : cfg.stallTimeoutMs;
          const msg = `TIMEOUT (${kind}): control ${spec.id} exceeded ${String(limit)}ms on attempt ${String(attempt)}`;
          const env = buildDiagnosticEnvelope({
            stderr: msg,
            headBytes: cfg.diagnosticHeadBytes,
            tailBytes: cfg.diagnosticTailBytes,
          });
          return {
            attempt,
            status: "TIMEOUT" as const,
            exitCode: null,
            timedOut: true,
            timeoutKind: kind,
            durationMs: w.durationMs,
            lastProgressMs: w.lastProgressMs,
            progressEvents: w.progressEvents,
            errorTail: env.errorTail,
            diagnostic: env.diagnostic,
            failingTests: env.failingTests,
          };
        }
        const validated = validateControlRunResult(w.value);
        if (Res.isFailure(validated))
          return makeInfraAttempt(
            attempt,
            validated.failure,
            w.durationMs,
            cfg
          );
        const res = validated.success;
        const timedOut =
          res.timedOut === true ||
          res.status === "TIMEOUT" ||
          (res.timeoutKind !== undefined && res.timeoutKind !== "none");
        const hasNonZeroExit = res.exitCode !== null && res.exitCode !== 0;
        const contradictoryPass =
          res.status === "PASS" && (hasNonZeroExit || timedOut);
        if (contradictoryPass) {
          const msg = `Contradictory control result: status PASS with exitCode=${res.exitCode === null ? "null" : String(res.exitCode)} timedOut=${String(timedOut)}`;
          const env = buildDiagnosticEnvelope({
            stdout: res.stdout,
            stderr:
              res.stderr !== undefined && res.stderr !== ""
                ? `${msg}\n${res.stderr}`
                : msg,
            headBytes: cfg.diagnosticHeadBytes,
            tailBytes: cfg.diagnosticTailBytes,
          });
          let contraKind: TimeoutKind = "none";
          if (timedOut) {
            contraKind =
              res.timeoutKind !== undefined && res.timeoutKind !== "none"
                ? res.timeoutKind
                : "stalled";
          }
          return {
            attempt,
            status: "INFRA_ERROR" as const,
            exitCode: res.exitCode,
            timedOut,
            timeoutKind: contraKind,
            durationMs: w.durationMs,
            lastProgressMs: w.lastProgressMs,
            progressEvents: w.progressEvents,
            errorTail: env.errorTail,
            diagnostic: env.diagnostic,
            failingTests: env.failingTests,
          };
        }
        let status: AuditControlStatus = res.exitCode === 0 ? "PASS" : "FAIL";
        if (res.status !== undefined) status = res.status;
        else if (timedOut) status = "TIMEOUT";
        let kind: TimeoutKind = "none";
        if (timedOut)
          kind =
            res.timeoutKind !== undefined && res.timeoutKind !== "none"
              ? res.timeoutKind
              : "stalled";
        const stderrText =
          res.stderr !== undefined && res.stderr !== ""
            ? res.stderr
            : (res.message ?? "");
        const env = buildDiagnosticEnvelope({
          stdout: res.stdout,
          stderr: stderrText,
          headBytes: cfg.diagnosticHeadBytes,
          tailBytes: cfg.diagnosticTailBytes,
        });
        return {
          attempt,
          status,
          exitCode: res.exitCode,
          timedOut,
          timeoutKind: kind,
          durationMs: w.durationMs,
          lastProgressMs: w.lastProgressMs,
          progressEvents: w.progressEvents,
          errorTail: env.errorTail,
          diagnostic: env.diagnostic,
          failingTests: env.failingTests,
        };
      })
    );
    const endNanos = yield* Clock.monotonicTimeNanos;
    const fallbackDuration = nanosToMs(endNanos - startNanos);
    if (Exit.isFailure(ex)) {
      const msg = Str.trim(Cause.pretty(ex.cause));
      return makeInfraAttempt(attempt, msg, fallbackDuration, cfg);
    }
    return ex.value;
  });

export const runIsolatedControl: {
  (
    config: AuditTimeoutConfig
  ): (spec: AuditControlSpec) => E.Effect<ControlExecutionReceipt>;
  (
    spec: AuditControlSpec,
    config: AuditTimeoutConfig
  ): E.Effect<ControlExecutionReceipt>;
} = Fn.dual(
  2,
  (
    spec: AuditControlSpec,
    config: AuditTimeoutConfig
  ): E.Effect<ControlExecutionReceipt> => {
    const resolved = resolveAuditTimeoutConfig(config);
    if (Res.isFailure(resolved))
      return E.succeed(
        makeInfraReceipt(
          spec.id,
          resolved.failure,
          config.diagnosticHeadBytes ?? DEFAULT_DIAGNOSTIC_HEAD_BYTES,
          Math.max(
            1,
            config.diagnosticTailBytes ?? DEFAULT_DIAGNOSTIC_TAIL_BYTES
          )
        )
      );
    const cfg = resolved.success;
    return E.gen(function* () {
      const first = yield* runSingleAttempt(spec, 1, cfg);
      const shouldRetry =
        first.timedOut &&
        first.status === "TIMEOUT" &&
        cfg.maxTimeoutRetries === 1;
      const history: Array<ControlAttemptRecord> = [first];
      if (shouldRetry) {
        const second = yield* runSingleAttempt(spec, 2, cfg);
        history.push(second);
      }
      const final = history[history.length - 1] ?? first;
      const totalDuration = A.reduce(
        history,
        0,
        (acc, h) => acc + h.durationMs
      );
      const totalProgress = A.reduce(
        history,
        0,
        (acc, h) => acc + h.progressEvents
      );
      return {
        id: spec.id,
        status: final.status,
        attempts: history.length === 2 ? 2 : 1,
        retriedOnTimeout: shouldRetry,
        exitCode: final.exitCode,
        timedOut: final.timedOut,
        timeoutKind: final.timeoutKind,
        durationMs: totalDuration,
        progressEvents: totalProgress,
        diagnostic: final.diagnostic,
        errorTail: final.errorTail,
        failingTests: final.failingTests,
        attemptHistory: history,
      };
    });
  }
);

const byControlId: Order.Order<ControlExecutionReceipt> = Order.mapInput(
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

export const runIsolatedControls: {
  (
    config: AuditTimeoutConfig
  ): (
    controls: ReadonlyArray<AuditControlSpec>
  ) => E.Effect<ControlBatchReport>;
  (
    controls: ReadonlyArray<AuditControlSpec>,
    config: AuditTimeoutConfig
  ): E.Effect<ControlBatchReport>;
} = Fn.dual(
  2,
  (
    controls: ReadonlyArray<AuditControlSpec>,
    config: AuditTimeoutConfig
  ): E.Effect<ControlBatchReport> =>
    E.gen(function* () {
      const headBytes =
        config.diagnosticHeadBytes ?? DEFAULT_DIAGNOSTIC_HEAD_BYTES;
      const tailBytes = Math.max(
        1,
        config.diagnosticTailBytes ?? DEFAULT_DIAGNOSTIC_TAIL_BYTES
      );
      const idCounts = new Map<string, number>();
      let emptyCount = 0;
      const validSpecs: Array<{
        readonly id: string;
        readonly spec: AuditControlSpec;
      }> = [];
      for (const spec of controls) {
        const idEx = yield* E.exit(E.sync(() => spec.id));
        if (Exit.isFailure(idEx) || typeof idEx.value !== "string") {
          emptyCount += 1;
          continue;
        }
        const id = idEx.value;
        if (id === "" || Str.trim(id) === "") {
          emptyCount += 1;
          continue;
        }
        idCounts.set(id, (idCounts.get(id) ?? 0) + 1);
        validSpecs.push({ id, spec });
      }

      const results: Array<ControlExecutionReceipt> = [];
      if (emptyCount > 0) {
        results.push(
          makeInfraReceipt(
            "<empty-id>",
            `Control id must be non-empty (count=${String(emptyCount)})`,
            headBytes,
            tailBytes
          )
        );
      }

      const dupIds = A.sort(
        A.filter(
          A.fromIterable(idCounts.keys()),
          (id) => (idCounts.get(id) ?? 0) > 1
        ),
        Order.String
      );
      for (const dupId of dupIds) {
        const count = idCounts.get(dupId) ?? 0;
        results.push(
          makeInfraReceipt(
            dupId,
            `Duplicate control id: ${dupId} (count=${String(count)})`,
            headBytes,
            tailBytes
          )
        );
      }

      for (const { id, spec } of validSpecs) {
        if ((idCounts.get(id) ?? 0) > 1) continue;
        const receipt = yield* runIsolatedControl(spec, config);
        results.push(receipt);
      }

      const sorted = A.sort(results, byControlId);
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
    })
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
