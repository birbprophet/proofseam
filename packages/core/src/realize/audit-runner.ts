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
import * as Str from "effect/String";

import {
  buildDiagnosticEnvelope,
  DEFAULT_DIAGNOSTIC_HEAD_BYTES,
  DEFAULT_DIAGNOSTIC_TAIL_BYTES,
} from "./audit-diagnostics.ts";
import {
  AuditControlStatus,
  type AuditControlSpec,
  type AuditTimeoutConfig,
  auditRunnerOps,
  byControlId,
  type ControlAttemptRecord,
  type ControlBatchReport,
  type ControlExecutionReceipt,
  type ControlRunContext,
  type ControlRunResult,
  DEFAULT_POLL_MS,
  formatControlBatchMarkdown,
  formatControlBatchText,
  MAX_POLL_MS,
  MAX_TIMEOUT_RETRIES,
  mergeControlBatchReports,
  MIN_POLL_MS,
  resolveAuditTimeoutConfig,
  type ResolvedAuditTimeoutConfig,
  TimeoutKind,
  type WatchdogOutcome,
} from "./audit-runner-support.ts";

export {
  AuditControlStatus,
  type AuditControlSpec,
  type AuditTimeoutConfig,
  type ControlAttemptRecord,
  type ControlBatchReport,
  type ControlExecutionReceipt,
  type ControlRunContext,
  type ControlRunResult,
  formatControlBatchMarkdown,
  formatControlBatchText,
  MAX_TIMEOUT_RETRIES,
  mergeControlBatchReports,
  resolveAuditTimeoutConfig,
  type ResolvedAuditTimeoutConfig,
  TimeoutKind,
  type WatchdogOutcome,
};

const nanosToMs = (delta: bigint): number => {
  if (delta <= 0n) return 0;
  return Number(delta / 1_000_000n);
};

const msToNanos = (ms: number): bigint =>
  Number.isSafeInteger(ms)
    ? BigInt(ms) * 1_000_000n
    : BigInt(Math.floor(ms * 1_000_000));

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

const runSingleAttempt = (
  spec: AuditControlSpec,
  attempt: 1 | 2,
  cfg: ResolvedAuditTimeoutConfig
): E.Effect<ControlAttemptRecord> =>
  E.gen(function* () {
    const startNanos = yield* Clock.monotonicTimeNanos;
    const ex = yield* E.exit(
      E.gen(function* () {
        if (
          !auditRunnerOps.isPlainObject(spec) ||
          typeof spec["run"] !== "function"
        )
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
        const validated = auditRunnerOps.validateControlRunResult(w.value);
        if (Res.isFailure(validated))
          return auditRunnerOps.makeInfraAttempt(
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
      return auditRunnerOps.makeInfraAttempt(
        attempt,
        msg,
        fallbackDuration,
        cfg
      );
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
        auditRunnerOps.makeInfraReceipt(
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
          auditRunnerOps.makeInfraReceipt(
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
          auditRunnerOps.makeInfraReceipt(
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
      const passed = A.filter(sorted, auditRunnerOps.isPassingReceipt).length;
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
        verdictDigest: auditRunnerOps.computeVerdictDigest(sorted),
      };
    })
);
