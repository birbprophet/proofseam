import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import {
  auditTraceSeamCoverageIsolated,
  formatTraceDiffMarkdown,
  runTraceCommand,
  runTraceDiffCommands,
  runWithProgressWatchdog,
} from "@proofseam/core/realize";
import { runProcSafe } from "@proofseam/core/realize/proc";
import * as Clock from "effect/Clock";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const withTempDir = <X>(fn: (dir: string) => Effect.Effect<X, unknown>) =>
  Effect.acquireUseRelease(
    Effect.sync(() => fs.mkdtempSync(path.join(os.tmpdir(), "audit-562-"))),
    fn,
    (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

export const testProcAndTraceCommandLive = () =>
  withTempDir((dir) =>
    Effect.gen(function* () {
      const {
        badLimits,
        partialOut,
        missingTimedOut,
        bothFail,
        stalled,
        noisyErr,
      } = yield* Effect.all(
        {
          badLimits: runProcSafe({
            cmd: "/bin/sh",
            args: ["-c", "sleep 0.35"],
            cwd: dir,
            stallTimeoutMs: 500,
            maxTimeoutMs: 100,
          }),
          partialOut: runProcSafe({
            cmd: "/bin/sh",
            args: [
              "-c",
              'printf "PARTIAL_OUT_562\\n"; printf "PARTIAL_ERR_562\\n" >&2; while :; do :; done',
            ],
            cwd: dir,
            timeoutMs: 250,
            stallTimeoutMs: 150,
            maxTimeoutMs: 250,
            pollIntervalMs: 20,
          }),
          missingTimedOut: Effect.result(
            runTraceCommand({
              cwd: dir,
              label: "missing",
              command: "'/missing timed out'",
              auditTimeoutMs: 500,
              maxTimeoutRetries: 1,
            })
          ),
          bothFail: Effect.result(
            runTraceDiffCommands({
              cwd: dir,
              seamId: "both-fail",
              tolerance: { mode: "exact" },
              reference: {
                command: `/bin/sh -c 'printf "REF_SIDE_562\\n" >&2; exit 1'`,
              },
              port: {
                command: `/bin/sh -c 'sleep 0.15; printf "PORT_SIDE_562\\n" >&2; exit 1'`,
              },
            })
          ),
          stalled: runProcSafe({
            cmd: "/bin/sh",
            args: ["-c", "while :; do :; done"],
            cwd: dir,
            timeoutMs: 2_000,
            stallTimeoutMs: 120,
            maxTimeoutMs: 1_500,
            pollIntervalMs: 20,
          }),
          noisyErr: Effect.result(
            runTraceCommand({
              cwd: dir,
              label: "noisy",
              command: `/bin/sh -c 's=startup-noise-; s=$s$s$s$s$s$s$s$s$s$s; s=$s$s$s$s$s$s$s$s$s$s; printf "%s%s%s%s%s%s\\nAssertionError: TAIL_SENTINEL_562\\n" "$s" "$s" "$s" "$s" "$s" "$s" >&2; exit 1'`,
            })
          ),
        },
        { concurrency: 6 }
      );
      assert.notStrictEqual(badLimits.code, 0);
      assert.isFalse(badLimits.timedOut === true);
      assert.isTrue(Str.includes("maxTimeoutMs")(badLimits.stderr));
      assert.isTrue(partialOut.timedOut === true);
      assert.isTrue(
        Str.includes("PARTIAL_OUT_562")(partialOut.stdout),
        partialOut.stdout
      );
      assert.isTrue(
        Str.includes("PARTIAL_ERR_562")(partialOut.stderr),
        partialOut.stderr
      );
      assert.isTrue(Result.isFailure(missingTimedOut));
      if (Result.isFailure(missingTimedOut)) {
        assert.isFalse(
          Str.includes("timed out (")(missingTimedOut.failure.message),
          missingTimedOut.failure.message
        );
        assert.isFalse(
          Str.includes("attempt(s)")(missingTimedOut.failure.message),
          missingTimedOut.failure.message
        );
      }
      assert.isTrue(Result.isFailure(bothFail));
      if (Result.isFailure(bothFail)) {
        assert.isTrue(
          Str.includes("REF_SIDE_562")(bothFail.failure.message),
          bothFail.failure.message
        );
        assert.isTrue(
          Str.includes("PORT_SIDE_562")(bothFail.failure.message),
          bothFail.failure.message
        );
      }
      assert.isTrue(stalled.timedOut === true);
      assert.strictEqual(stalled.timeoutKind, "stalled");
      assert.isTrue(Result.isFailure(noisyErr));
      if (Result.isFailure(noisyErr)) {
        assert.isTrue(
          Str.includes("TAIL_SENTINEL_562")(noisyErr.failure.message),
          noisyErr.failure.message
        );
        assert.isTrue(
          Str.includes("truncated")(noisyErr.failure.message),
          noisyErr.failure.message
        );
      }

      const bigVal = `${Str.repeat(300)("a")}END_SENTINEL`;
      const receipt = C.sealTraceDiffReceipt({
        schemaVersion: C.TRACE_DIFF_SCHEMA_VERSION,
        seamId: "s1",
        referenceEntrypoint: "r.ts",
        referenceDigest: C.sha256Digest("r"),
        portEntrypoint: "p.ts",
        portDigest: C.sha256Digest("p"),
        ticksChecked: 1,
        expectedMinTicks: 1,
        tolerance: { mode: "exact" },
        verdict: "diverged",
        firstDivergence: {
          tick: 0,
          phase: "state",
          fieldPath: "state.msg",
          refValue: bigVal,
          portValue: "short",
          minimalPrefixLength: 1,
          message: "value differs",
        },
        minimalPrefix: [{ tick: 0, state: { msg: bigVal } }],
      });
      const md = formatTraceDiffMarkdown(receipt);
      assert.isTrue(Str.includes("END_SENTINEL")(md), md);
      assert.isTrue(Str.includes("truncated")(md), md);

      const iso1 = yield* auditTraceSeamCoverageIsolated(
        [
          {
            seamId: "seam-b",
            referenceEntrypoint: "r.ts",
            portEntrypoint: "p.ts",
            minTicks: 1,
            tolerance: { mode: "exact" },
          },
          {
            seamId: "seam-a",
            referenceEntrypoint: "r.ts",
            portEntrypoint: "p.ts",
            minTicks: 1,
            tolerance: { mode: "exact" },
          },
        ],
        [],
        new Map()
      );
      const iso2 = yield* auditTraceSeamCoverageIsolated(
        [
          {
            seamId: "seam-a",
            referenceEntrypoint: "r.ts",
            portEntrypoint: "p.ts",
            minTicks: 1,
            tolerance: { mode: "exact" },
          },
          {
            seamId: "seam-b",
            referenceEntrypoint: "r.ts",
            portEntrypoint: "p.ts",
            minTicks: 1,
            tolerance: { mode: "exact" },
          },
        ],
        [],
        new Map()
      );
      assert.isFalse(iso1.audit.ok);
      assert.isFalse(iso1.controls.ok);
      assert.strictEqual(iso1.controls.failed, 2);
      assert.strictEqual(
        iso1.controls.verdictDigest,
        iso2.controls.verdictDigest
      );
    })
  );

export const testWatchdogBlockingDeadline = () =>
  Effect.gen(function* () {
    const outcome = yield* runWithProgressWatchdog({
      stallTimeoutMs: 10,
      maxTimeoutMs: 20,
      pollIntervalMs: 5,
      work: () =>
        Effect.sync(() => {
          Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 75);
          return "late";
        }),
    });
    assert.isTrue(outcome.timedOut);
    assert.strictEqual(outcome.timeoutKind, "hard_ceiling");
    assert.strictEqual(outcome.value, null);
  });

export const testWatchdogNanosecondBoundary = () =>
  withTempDir((dir) =>
    Effect.gen(function* () {
      const baseClock = yield* Clock.Clock;
      let offset = 0n;
      const fakeClock: Clock.Clock = {
        currentTimeMillisUnsafe: () => baseClock.currentTimeMillisUnsafe(),
        currentTimeMillis: baseClock.currentTimeMillis,
        currentTimeNanosUnsafe: () => baseClock.currentTimeNanosUnsafe(),
        currentTimeNanos: baseClock.currentTimeNanos,
        monotonicTimeNanos: Effect.sync(() => offset),
        monotonicTimeNanosUnsafe: () => offset,
        sleep: (d) => baseClock.sleep(d),
      };
      const exactBoundary = yield* runWithProgressWatchdog({
        stallTimeoutMs: 500,
        maxTimeoutMs: 20,
        pollIntervalMs: 250,
        work: () =>
          Effect.sync(() => {
            offset = 20_000_000n;
            return "ok";
          }),
      }).pipe(Effect.provideService(Clock.Clock, fakeClock));
      assert.isTrue(exactBoundary.timedOut);
      assert.strictEqual(exactBoundary.timeoutKind, "hard_ceiling");
      assert.strictEqual(exactBoundary.value, null);

      offset = 0n;
      const subMsOver = yield* runWithProgressWatchdog({
        stallTimeoutMs: 500,
        maxTimeoutMs: 20,
        pollIntervalMs: 250,
        work: () =>
          Effect.sync(() => {
            offset = 20_150_000n;
            return "ok";
          }),
      }).pipe(Effect.provideService(Clock.Clock, fakeClock));
      assert.isTrue(subMsOver.timedOut);
      assert.strictEqual(subMsOver.timeoutKind, "hard_ceiling");

      offset = 0n;
      const stallBoundary = yield* runWithProgressWatchdog({
        stallTimeoutMs: 20,
        maxTimeoutMs: 500,
        pollIntervalMs: 250,
        work: () =>
          Effect.sync(() => {
            offset = 20_000_000n;
            return "ok";
          }),
      }).pipe(Effect.provideService(Clock.Clock, fakeClock));
      assert.isTrue(stallBoundary.timedOut);
      assert.strictEqual(stallBoundary.timeoutKind, "stalled");

      const blocked = yield* runWithProgressWatchdog({
        stallTimeoutMs: 500,
        maxTimeoutMs: 20,
        pollIntervalMs: 250,
        work: () =>
          Effect.sync(() => {
            Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 21);
            return "done";
          }),
      });
      assert.isTrue(blocked.timedOut);
      assert.strictEqual(blocked.timeoutKind, "hard_ceiling");

      const { loadAwarePartial, innerPartial } = yield* Effect.all(
        {
          loadAwarePartial: Effect.result(
            runTraceCommand({
              cwd: dir,
              label: "partial-load",
              command:
                "/bin/sh -c 'echo PARTIAL_ERR >&2; echo PARTIAL_OUT; while :; do :; done'",
              auditTimeoutMs: 500,
              maxTimeoutRetries: 0,
            })
          ),
          innerPartial: Effect.result(
            runTraceCommand({
              cwd: dir,
              label: "partial-inner",
              command:
                "/bin/sh -c 'echo PARTIAL_ERR >&2; echo PARTIAL_OUT; while :; do :; done'",
              timeoutMs: 500,
            })
          ),
        },
        { concurrency: 2 }
      );
      assert.isTrue(Result.isFailure(loadAwarePartial));
      if (Result.isFailure(loadAwarePartial)) {
        assert.isTrue(
          Str.includes("PARTIAL_ERR")(loadAwarePartial.failure.message),
          loadAwarePartial.failure.message
        );
        assert.isTrue(
          Str.includes("PARTIAL_OUT")(loadAwarePartial.failure.message),
          loadAwarePartial.failure.message
        );
      }
      assert.isTrue(Result.isFailure(innerPartial));
      if (Result.isFailure(innerPartial)) {
        assert.isTrue(
          Str.includes("PARTIAL_ERR")(innerPartial.failure.message),
          innerPartial.failure.message
        );
        assert.isTrue(
          Str.includes("PARTIAL_OUT")(innerPartial.failure.message),
          innerPartial.failure.message
        );
      }
    })
  );
