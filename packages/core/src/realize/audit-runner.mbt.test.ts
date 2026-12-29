import { Buffer } from "node:buffer";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import {
  auditTraceSeamCoverageIsolated,
  buildDiagnosticEnvelope,
  DEFAULT_AUDIT_TIMEOUT_MS,
  extractFailingTests,
  extractUniqueAuditTimeoutFlag,
  formatControlBatchMarkdown,
  formatControlBatchText,
  formatTraceDiffMarkdown,
  MAX_AUDIT_TIMEOUT_MS,
  parseAuditTimeoutMs,
  runIsolatedControl,
  runIsolatedControls,
  runTraceCommand,
  runTraceDiffCommands,
  runWithProgressWatchdog,
  truncateDiagnosticTail,
  validateAuditTimeoutMs,
} from "@proofseam/core/realize";
import { runProcSafe } from "@proofseam/core/realize/proc";
import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";
import { TestClock } from "effect/testing";

const withTempDir = <X>(fn: (dir: string) => Effect.Effect<X, unknown>) =>
  Effect.acquireUseRelease(
    Effect.sync(() => fs.mkdtempSync(path.join(os.tmpdir(), "audit-562-"))),
    fn,
    (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

it.effect(
  "runIsolatedControl retries at most once on timeout only and fails closed",
  () =>
    Effect.gen(function* () {
      let seenPass = 0;
      const recovered = yield* runIsolatedControl(
        {
          id: "timeout-then-pass",
          run: () => {
            seenPass += 1;
            if (seenPass === 1)
              return Effect.succeed({
                status: "TIMEOUT" as const,
                exitCode: null,
                timedOut: true,
                timeoutKind: "stalled" as const,
                stderr: "slow attempt 1",
              });
            return Effect.succeed({
              status: "PASS" as const,
              exitCode: 0,
              stdout: "ok",
            });
          },
        },
        { timeoutMs: 500, maxTimeoutRetries: 1 }
      );
      assert.strictEqual(recovered.status, "PASS");
      assert.strictEqual(recovered.attempts, 2);
      assert.isTrue(recovered.retriedOnTimeout);
      assert.strictEqual(seenPass, 2);

      let seenTimeout = 0;
      const stillTimedOut = yield* runIsolatedControl(
        {
          id: "timeout-then-timeout",
          run: () => {
            seenTimeout += 1;
            return Effect.succeed({
              status: "TIMEOUT" as const,
              exitCode: null,
              timedOut: true,
              timeoutKind: "hard_ceiling" as const,
              stderr: `still stuck ${String(seenTimeout)}`,
            });
          },
        },
        { timeoutMs: 500, maxTimeoutRetries: 1 }
      );
      assert.strictEqual(stillTimedOut.status, "TIMEOUT");
      assert.strictEqual(stillTimedOut.attempts, 2);
      assert.isTrue(stillTimedOut.retriedOnTimeout);
      assert.strictEqual(seenTimeout, 2);

      let seenNoRetry = 0;
      const noRetry = yield* runIsolatedControl(
        {
          id: "timeout-no-retry",
          run: () => {
            seenNoRetry += 1;
            return Effect.succeed({
              status: "TIMEOUT" as const,
              exitCode: null,
              timedOut: true,
              stderr: "stuck",
            });
          },
        },
        { timeoutMs: 500, maxTimeoutRetries: 0 }
      );
      assert.strictEqual(noRetry.status, "TIMEOUT");
      assert.strictEqual(noRetry.attempts, 1);
      assert.isFalse(noRetry.retriedOnTimeout);
      assert.strictEqual(seenNoRetry, 1);

      let seenFail = 0;
      const semanticFail = yield* runIsolatedControl(
        {
          id: "semantic-fail",
          run: () => {
            seenFail += 1;
            return Effect.succeed({
              status: "FAIL" as const,
              exitCode: 1,
              stderr: "AssertionError: bad math",
            });
          },
        },
        { timeoutMs: 500, maxTimeoutRetries: 1 }
      );
      assert.strictEqual(semanticFail.status, "FAIL");
      assert.strictEqual(semanticFail.attempts, 1);
      assert.isFalse(semanticFail.retriedOnTimeout);
      assert.strictEqual(seenFail, 1);

      const badCfg = yield* runIsolatedControl(
        {
          id: "bad-cfg",
          run: () => Effect.succeed({ exitCode: 0 }),
        },
        { timeoutMs: 0 }
      );
      assert.strictEqual(badCfg.status, "INFRA_ERROR");
    })
);

it.effect(
  "progress watchdog distinguishes stalled timeout from active progress and enforces hard ceiling",
  () =>
    Effect.gen(function* () {
      const stalledFiber = yield* Effect.forkChild(
        runWithProgressWatchdog({
          stallTimeoutMs: 100,
          maxTimeoutMs: 400,
          pollIntervalMs: 25,
          work: () => Effect.never,
        })
      );
      yield* TestClock.adjust("150 millis");
      const stalled = yield* Fiber.join(stalledFiber);
      assert.isTrue(stalled.timedOut);
      assert.strictEqual(stalled.timeoutKind, "stalled");
      assert.strictEqual(stalled.value, null);

      const progressOkFiber = yield* Effect.forkChild(
        runWithProgressWatchdog({
          stallTimeoutMs: 100,
          maxTimeoutMs: 400,
          pollIntervalMs: 20,
          work: (ctx) =>
            Effect.gen(function* () {
              yield* Effect.sleep("60 millis");
              yield* ctx.reportProgress({ bytes: 16 });
              yield* Effect.sleep("60 millis");
              yield* ctx.reportProgress({ bytes: 16 });
              yield* Effect.sleep("60 millis");
              return "recovered";
            }),
        })
      );
      for (let i = 0; i < 12; i += 1) yield* TestClock.adjust("25 millis");
      const progressOk = yield* Fiber.join(progressOkFiber);
      assert.isFalse(progressOk.timedOut);
      assert.strictEqual(progressOk.timeoutKind, "none");
      assert.strictEqual(progressOk.value, "recovered");
      assert.strictEqual(progressOk.progressEvents, 2);

      const hardFiber = yield* Effect.forkChild(
        runWithProgressWatchdog({
          stallTimeoutMs: 100,
          maxTimeoutMs: 220,
          pollIntervalMs: 20,
          work: (ctx) =>
            Effect.forever(
              Effect.sleep("40 millis").pipe(
                Effect.andThen(ctx.reportProgress({ bytes: 8 }))
              )
            ),
        })
      );
      for (let i = 0; i < 15; i += 1) yield* TestClock.adjust("25 millis");
      const hard = yield* Fiber.join(hardFiber);
      assert.isTrue(hard.timedOut);
      assert.strictEqual(hard.timeoutKind, "hard_ceiling");
      assert.isAbove(hard.progressEvents, 0);
    })
);

it.effect(
  "parseAuditTimeoutMs, validateAuditTimeoutMs, and extractUniqueAuditTimeoutFlag fail closed",
  () =>
    Effect.gen(function* () {
      assert.isTrue(Result.isSuccess(parseAuditTimeoutMs(undefined)));
      assert.strictEqual(
        Result.getOrUndefined(parseAuditTimeoutMs(undefined)),
        undefined
      );

      const validCases = [
        ["1", 1],
        ["500", 500],
        [String(DEFAULT_AUDIT_TIMEOUT_MS), DEFAULT_AUDIT_TIMEOUT_MS],
        [String(MAX_AUDIT_TIMEOUT_MS), MAX_AUDIT_TIMEOUT_MS],
      ] as const;
      for (const [raw, expected] of validCases) {
        assert.deepStrictEqual(
          parseAuditTimeoutMs(raw),
          Result.succeed(expected)
        );
        assert.deepStrictEqual(
          validateAuditTimeoutMs(expected),
          Result.succeed(expected)
        );
      }

      const invalidRaws = [
        "",
        " ",
        "0",
        "01",
        "-1",
        "-100",
        "+10",
        "1.5",
        "1e3",
        "NaN",
        "Infinity",
        "abc",
        String(MAX_AUDIT_TIMEOUT_MS + 1),
        "999999999999999999999",
      ] as const;
      const v1 = yield* exhaustive({
        axes: { raw: invalidRaws },
        prop: ({ raw }) =>
          Effect.sync(() => {
            assert.isTrue(Result.isFailure(parseAuditTimeoutMs(raw)), raw);
          }),
      });
      assert.strictEqual(v1._tag, "Passed");

      const invalidNums = [
        0,
        -1,
        1.5,
        Number.NaN,
        Number.POSITIVE_INFINITY,
        Number.NEGATIVE_INFINITY,
        MAX_AUDIT_TIMEOUT_MS + 1,
      ] as const;
      for (const n of invalidNums)
        assert.isTrue(Result.isFailure(validateAuditTimeoutMs(n)), String(n));

      assert.isTrue(
        Result.isFailure(
          extractUniqueAuditTimeoutFlag([
            "--audit-timeout-ms",
            "100",
            "--audit-timeout-ms",
            "200",
          ])
        )
      );
      assert.isTrue(
        Result.isFailure(
          extractUniqueAuditTimeoutFlag([
            "--audit-timeout-ms=100",
            "--audit-timeout-ms",
            "200",
          ])
        )
      );
      assert.isTrue(
        Result.isFailure(extractUniqueAuditTimeoutFlag(["--audit-timeout-ms"]))
      );
      assert.isTrue(
        Result.isFailure(extractUniqueAuditTimeoutFlag(["--audit-timeout-ms="]))
      );
      assert.deepStrictEqual(
        extractUniqueAuditTimeoutFlag(["--audit-timeout-ms=250"]),
        Result.succeed(250)
      );
      assert.deepStrictEqual(
        extractUniqueAuditTimeoutFlag([
          "--",
          "--audit-timeout-ms",
          "0",
          "--audit-timeout-ms",
          "bad",
        ]),
        Result.succeed(undefined)
      );
    })
);

it.effect(
  "truncateDiagnosticTail preserves error tail, UTF-8 boundaries, and exact byte counts",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x562_0001,
        runs: 60,
        gen: (t) => ({
          noiseLen: t.int(200, 1200),
          headBytes: t.int(0, 80),
          tailBytes: t.int(60, 200),
          withUtf8: t.int(0, 1) === 1,
        }),
        prop: ({ noiseLen, headBytes, tailBytes, withUtf8 }) =>
          Effect.sync(() => {
            const fill = withUtf8 ? "αβγ🚀" : "x";
            const sentinel = "FINAL_BOOM_ERR";
            const input = `${Str.repeat(noiseLen)("startup:")}${fill}\n${sentinel}`;
            const res = truncateDiagnosticTail(input, { headBytes, tailBytes });
            assert.isAtMost(
              Buffer.byteLength(res.text, "utf8"),
              headBytes + tailBytes
            );
            assert.isTrue(Str.includes(sentinel)(res.text));
            assert.isFalse(Str.includes("\uFFFD")(res.text));
            assert.strictEqual(res.headBytes + res.tailBytes, res.keptBytes);
            assert.strictEqual(
              res.keptBytes + res.truncatedBytes,
              res.totalBytes
            );
            if (res.truncated) {
              assert.isTrue(
                Str.includes(
                  `[... truncated ${String(res.truncatedBytes)} bytes ...]`
                )(res.text)
              );
              if (headBytes === 0) assert.strictEqual(res.headBytes, 0);
            } else {
              assert.strictEqual(res.text, input);
              assert.strictEqual(res.truncatedBytes, 0);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed");

      const zeroBoth = truncateDiagnosticTail("abcdef", {
        headBytes: 0,
        tailBytes: 0,
      });
      assert.isTrue(zeroBoth.truncated);
      assert.strictEqual(zeroBoth.truncatedBytes, 6);
      assert.strictEqual(zeroBoth.text, "");
      assert.strictEqual(Buffer.byteLength(zeroBoth.text, "utf8"), 0);

      const negBudget = truncateDiagnosticTail("abcdef", {
        headBytes: -5,
        tailBytes: -3,
      });
      assert.isTrue(negBudget.truncated);
      assert.strictEqual(negBudget.text, "");

      for (const ch of ["é", "中", "😀"] as const) {
        const oneByte = truncateDiagnosticTail(ch, {
          headBytes: 0,
          tailBytes: 1,
        });
        assert.isAtMost(Buffer.byteLength(oneByte.text, "utf8"), 1, ch);
        assert.strictEqual(oneByte.tailBytes, 0, ch);
        assert.strictEqual(oneByte.text, "", ch);
      }

      const markerInBudget = truncateDiagnosticTail(Str.repeat(200)("z"), {
        headBytes: 10,
        tailBytes: 50,
      });
      assert.isTrue(markerInBudget.truncated);
      assert.isAtMost(Buffer.byteLength(markerInBudget.text, "utf8"), 60);
      assert.isTrue(Str.includes("truncated")(markerInBudget.text));

      const short = truncateDiagnosticTail("tiny", {
        headBytes: 10,
        tailBytes: 10,
      });
      assert.isFalse(short.truncated);
      assert.strictEqual(short.text, "tiny");
    })
);

it.effect(
  "extractFailingTests parses Vitest, Jest, Cargo, Lean, TAP, and generic errors deterministically",
  () =>
    Effect.sync(() => {
      const sample = [
        "\u001b[31mFAIL\u001b[0m packages/core/src/a.test.ts",
        " × suite > rejects zero",
        " ● jest suite › handles empty",
        "test math::overflow ... FAILED",
        "failures:",
        "    math::secondary_case",
        "test result: FAILED. 3 passed; 2 failed;",
        "error[E0308]: mismatched types",
        "thread 'worker' panicked at src/lib.rs:42:9",
        "Main.lean:12:4: error: type mismatch",
        "not ok 7 - conservation invariant",
        "AssertionError: expected 1 to equal 2",
        "Tests  2 failed | 5 passed",
      ];
      const s1 = extractFailingTests(A.join(sample, "\n"), 32);
      assert.strictEqual(s1.failedCount, 2);
      assert.isFalse(s1.truncated);
      const frameworks = new Set(A.map(s1.items, (i) => i.framework));
      for (const fw of ["vitest", "jest", "cargo", "lean", "tap"] as const)
        assert.isTrue(frameworks.has(fw), fw);
      assert.isTrue(A.some(s1.items, (i) => i.name === "math::secondary_case"));
      assert.isTrue(A.some(s1.items, (i) => i.name === "error[E0308]"));

      const genericOnly = extractFailingTests(
        "AssertionError: expected 1 to equal 2",
        32
      );
      assert.strictEqual(genericOnly.items[0]?.framework, "generic");

      const leanPrefix = extractFailingTests("error: Main.lean:1:2: oops", 32);
      assert.strictEqual(leanPrefix.items.length, 1);
      assert.strictEqual(leanPrefix.items[0]?.framework, "lean");
      assert.strictEqual(leanPrefix.items[0]?.name, "Main.lean:1:2");

      const jestDedup = extractFailingTests(
        "FAIL a.test.ts\n● foo\nAssertionError: bad",
        32
      );
      assert.strictEqual(jestDedup.failedCount, 1);
      assert.strictEqual(jestDedup.totalDetected, 1);
      assert.strictEqual(jestDedup.items[0]?.framework, "jest");
      assert.strictEqual(jestDedup.items[0]?.name, "foo");

      const surrogateInput = `${Str.repeat(236)("a")}😀tail`;
      const surrogateParsed = extractFailingTests(
        `error: ${surrogateInput}`,
        32
      );
      const hl = surrogateParsed.items[0]?.headline ?? "";
      assert.isFalse(/[\uD800-\uDBFF](?![\uDC00-\uDFFF])/u.test(hl), hl);

      const separateTail = buildDiagnosticEnvelope({
        stdout: Str.repeat(5000)("o"),
        stderr: `${Str.repeat(580)("e")}\nAssertionError: END`,
      });
      assert.isTrue(
        Str.includes("AssertionError: END")(separateTail.diagnostic.text)
      );
      assert.isTrue(
        Str.includes("AssertionError: END")(separateTail.errorTail)
      );

      const capped = extractFailingTests(A.join(sample, "\n"), 3);
      assert.isTrue(capped.truncated);
      assert.strictEqual(capped.items.length, 3);
      assert.strictEqual(capped.totalDetected, s1.totalDetected);

      const env = buildDiagnosticEnvelope({
        stdout: `${Str.repeat(200)("boot log line\n")}Tests  1 failed | 2 passed\nFAIL a.test.ts`,
        stderr: "",
        headBytes: 20,
        tailBytes: 120,
      });
      assert.isTrue(env.diagnostic.truncated);
      assert.isTrue(Str.includes("FAIL a.test.ts")(env.errorTail));
      assert.strictEqual(env.failingTests.failedCount, 1);

      const rev = extractFailingTests(
        A.join(["not ok 1 - alpha", "not ok 2 - beta"].reverse(), "\n"),
        32
      );
      const fwd = extractFailingTests(
        A.join(["not ok 1 - alpha", "not ok 2 - beta"], "\n"),
        32
      );
      assert.deepStrictEqual(rev, fwd);
    })
);

it.effect(
  "runIsolatedControls isolates failures with zero cascade skips and order-invariant verdict digests",
  () =>
    Effect.gen(function* () {
      const executed: Array<string> = [];
      const specs = [
        {
          id: "ctrl-c",
          run: () => {
            executed.push("ctrl-c");
            return Effect.succeed({
              exitCode: 0,
              stdout: "clean",
            });
          },
        },
        {
          id: "ctrl-a",
          run: () => {
            executed.push("ctrl-a");
            return Effect.die(new Error("boom crash"));
          },
        },
        {
          id: "ctrl-b",
          run: () => {
            executed.push("ctrl-b");
            return Effect.succeed({
              exitCode: 1,
              stderr: "FAIL suite.test.ts\nAssertionError: broken invariant",
            });
          },
        },
      ] as const;

      const r1 = yield* runIsolatedControls(specs, {
        timeoutMs: 500,
        maxTimeoutRetries: 0,
      });
      assert.deepStrictEqual(executed, ["ctrl-c", "ctrl-a", "ctrl-b"]);
      assert.isFalse(r1.ok);
      assert.strictEqual(r1.total, 3);
      assert.strictEqual(r1.passed, 1);
      assert.strictEqual(r1.failed, 1);
      assert.strictEqual(r1.infraErrors, 1);
      assert.deepStrictEqual(
        A.map(r1.controls, (c) => c.id),
        ["ctrl-a", "ctrl-b", "ctrl-c"]
      );
      assert.isTrue(Str.includes("ctrl-b")(formatControlBatchText(r1)));
      assert.isTrue(Str.includes("ctrl-a")(formatControlBatchMarkdown(r1)));

      const r2 = yield* runIsolatedControls([specs[1], specs[2], specs[0]], {
        timeoutMs: 500,
        maxTimeoutRetries: 0,
      });
      assert.strictEqual(r1.verdictDigest, r2.verdictDigest);

      const empty = yield* runIsolatedControls([], { timeoutMs: 500 });
      assert.isFalse(empty.ok);
      assert.strictEqual(empty.total, 0);

      const dup = yield* runIsolatedControls([specs[0], specs[0]], {
        timeoutMs: 500,
      });
      assert.isFalse(dup.ok);
      assert.strictEqual(dup.infraErrors, 1);
      assert.strictEqual(dup.passed, 0);

      let dupPassRan = 0;
      let dupFailRan = 0;
      const dupPass = {
        id: "dup",
        run: () => {
          dupPassRan += 1;
          return Effect.succeed({ status: "PASS" as const, exitCode: 0 });
        },
      };
      const dupFail = {
        id: "dup",
        run: () => {
          dupFailRan += 1;
          return Effect.succeed({ status: "FAIL" as const, exitCode: 1 });
        },
      };
      const dupFwd = yield* runIsolatedControls([dupPass, dupFail], {
        timeoutMs: 500,
      });
      const dupRev = yield* runIsolatedControls([dupFail, dupPass], {
        timeoutMs: 500,
      });
      assert.strictEqual(dupPassRan, 0);
      assert.strictEqual(dupFailRan, 0);
      assert.strictEqual(dupFwd.passed, dupRev.passed);
      assert.deepStrictEqual(dupFwd.controls, dupRev.controls);
      assert.strictEqual(dupFwd.verdictDigest, dupRev.verdictDigest);
      assert.isTrue(
        Str.includes("count=2")(dupFwd.controls[0]?.errorTail ?? "")
      );

      const contradictory = yield* runIsolatedControls(
        [
          {
            id: "contra",
            run: () =>
              Effect.succeed({
                status: "PASS" as const,
                exitCode: 1,
                timedOut: true,
              }),
          },
        ],
        { timeoutMs: 500, maxTimeoutRetries: 1 }
      );
      assert.isFalse(contradictory.ok);
      assert.strictEqual(contradictory.passed, 0);
      assert.strictEqual(contradictory.infraErrors, 1);
      assert.strictEqual(contradictory.controls[0]?.status, "INFRA_ERROR");
      assert.strictEqual(contradictory.controls[0]?.attempts, 1);
      assert.isFalse(contradictory.controls[0]?.retriedOnTimeout);

      const withBadPayload = (payload: unknown) => {
        const spec = {
          id: "first-bad",
          run: () => Effect.succeed({ status: "PASS" as const, exitCode: 0 }),
        };
        Object.defineProperty(spec, "run", {
          value: () => Effect.succeed(payload),
          enumerable: true,
        });
        return spec;
      };
      for (const badVal of [
        undefined,
        null,
        { exitCode: 1, stderr: 42 },
      ] as ReadonlyArray<unknown>) {
        let secondRan = false;
        const mal = yield* runIsolatedControls(
          [
            withBadPayload(badVal),
            {
              id: "second-ok",
              run: () => {
                secondRan = true;
                return Effect.succeed({ status: "PASS" as const, exitCode: 0 });
              },
            },
          ],
          { timeoutMs: 500, maxTimeoutRetries: 1 }
        );
        assert.isTrue(secondRan);
        assert.isFalse(mal.ok);
        const c1 = A.findFirst(mal.controls, (c) => c.id === "first-bad");
        const c2 = A.findFirst(mal.controls, (c) => c.id === "second-ok");
        assert.strictEqual(
          c1._tag === "Some" ? c1.value.status : "",
          "INFRA_ERROR"
        );
        assert.strictEqual(c1._tag === "Some" ? c1.value.attempts : 0, 1);
        assert.isFalse(c1._tag === "Some" ? c1.value.retriedOnTimeout : true);
        assert.strictEqual(c2._tag === "Some" ? c2.value.status : "", "PASS");
      }
    })
);

it.live(
  "runProcSafe and runTraceCommand enforce watchdog teardown, tail-preserving errors, and trace-audit isolation",
  () =>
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
    ),
  30_000
);

it.effect(
  "auditTraceSeamCoverageIsolated validates all receipts independently and isolates seam errors without dropping tampered undeclared seams",
  () =>
    Effect.gen(function* () {
      const refDig = C.sha256Digest("ref");
      const portDig = C.sha256Digest("port");
      const live = new Map<string, string>([
        ["r.ts", refDig],
        ["p.ts", portDig],
      ]);
      const reqA = {
        seamId: "a",
        referenceEntrypoint: "r.ts",
        portEntrypoint: "p.ts",
        minTicks: 1,
        tolerance: { mode: "exact" as const },
      };
      const validA = C.sealTraceDiffReceipt({
        schemaVersion: C.TRACE_DIFF_SCHEMA_VERSION,
        seamId: "a",
        referenceEntrypoint: "r.ts",
        referenceDigest: refDig,
        portEntrypoint: "p.ts",
        portDigest: portDig,
        ticksChecked: 1,
        expectedMinTicks: 1,
        tolerance: { mode: "exact" },
        verdict: "equivalent",
        firstDivergence: null,
        minimalPrefix: [],
      });

      const tamperedOther = {
        ...validA,
        seamId: "other",
      };
      const tamperedRes = yield* auditTraceSeamCoverageIsolated(
        [reqA],
        [validA, tamperedOther],
        live
      );
      assert.isFalse(tamperedRes.audit.ok);
      assert.isFalse(tamperedRes.controls.ok);
      assert.isTrue(tamperedRes.audit.passedSeams.includes("a"));
      assert.isTrue(
        A.some(
          tamperedRes.audit.refusals,
          (r) => r.seamId === "other" && r.reason === "tampered-digest"
        ),
        JSON.stringify(tamperedRes.audit.refusals)
      );

      const malformedRes = yield* auditTraceSeamCoverageIsolated(
        [reqA],
        [{}, validA],
        live
      );
      assert.isFalse(malformedRes.audit.ok);
      assert.isTrue(malformedRes.audit.passedSeams.includes("a"));
      assert.isTrue(
        A.some(
          malformedRes.audit.refusals,
          (r) => r.reason === "malformed-receipt"
        ),
        JSON.stringify(malformedRes.audit.refusals)
      );

      const validB = C.sealTraceDiffReceipt({
        schemaVersion: C.TRACE_DIFF_SCHEMA_VERSION,
        seamId: "b",
        referenceEntrypoint: "r.ts",
        referenceDigest: refDig,
        portEntrypoint: "p.ts",
        portDigest: portDig,
        ticksChecked: 1,
        expectedMinTicks: 1,
        tolerance: { mode: "exact" },
        verdict: "equivalent",
        firstDivergence: null,
        minimalPrefix: [],
      });
      const throwingReqB = {
        seamId: "b",
        referenceEntrypoint: "r.ts",
        portEntrypoint: "p.ts",
        get minTicks(): number {
          throw new Error("broken b");
        },
        tolerance: { mode: "exact" as const },
      };
      const throwingRes = yield* auditTraceSeamCoverageIsolated(
        [reqA, throwingReqB],
        [validA, validB],
        live
      );
      assert.isFalse(throwingRes.audit.ok);
      assert.isTrue(throwingRes.audit.passedSeams.includes("a"));
      const ctrlA = Option.getOrUndefined(
        A.findFirst(throwingRes.controls.controls, (c) => c.id === "a")
      );
      const ctrlB = Option.getOrUndefined(
        A.findFirst(throwingRes.controls.controls, (c) => c.id === "b")
      );
      assert.strictEqual(ctrlA?.status, "PASS");
      assert.strictEqual(ctrlB?.status, "INFRA_ERROR");
      assert.isTrue(
        Str.includes("broken b")(ctrlB?.errorTail ?? ""),
        ctrlB?.errorTail
      );

      const throwingCovReq = {
        seamId: "c",
        referenceEntrypoint: "r.ts",
        portEntrypoint: "p.ts",
        minTicks: 1,
        tolerance: { mode: "exact" as const },
        get coverage(): { readonly requireStateRevisit: boolean } {
          throw new Error("broken c");
        },
      };
      const throwingCovRes = yield* auditTraceSeamCoverageIsolated(
        [reqA, throwingCovReq],
        [validA],
        live
      );
      assert.isFalse(throwingCovRes.audit.ok);
      assert.isTrue(throwingCovRes.audit.passedSeams.includes("a"));
      const ctrlC = Option.getOrUndefined(
        A.findFirst(throwingCovRes.controls.controls, (c) => c.id === "c")
      );
      assert.strictEqual(ctrlC?.status, "INFRA_ERROR");
      assert.isTrue(
        Str.includes("broken c")(ctrlC?.errorTail ?? ""),
        ctrlC?.errorTail
      );

      const throwingIdReq = {
        get seamId(): string {
          throw new Error("broken b id");
        },
        referenceEntrypoint: "r.ts",
        portEntrypoint: "p.ts",
        minTicks: 1,
        tolerance: { mode: "exact" as const },
      };
      const throwingIdRes = yield* auditTraceSeamCoverageIsolated(
        [reqA, throwingIdReq],
        [validA],
        live
      );
      assert.isFalse(throwingIdRes.audit.ok);
      assert.isTrue(throwingIdRes.audit.passedSeams.includes("a"));
      const ctrlA2 = Option.getOrUndefined(
        A.findFirst(throwingIdRes.controls.controls, (c) => c.id === "a")
      );
      const ctrlBad = Option.getOrUndefined(
        A.findFirst(
          throwingIdRes.controls.controls,
          (c) => c.id === "req-invalid:1"
        )
      );
      assert.strictEqual(ctrlA2?.status, "PASS");
      assert.strictEqual(ctrlBad?.status, "INFRA_ERROR");
      assert.isTrue(
        Str.includes("broken b id")(ctrlBad?.errorTail ?? ""),
        ctrlBad?.errorTail
      );
    })
);

it.effect(
  "buildDiagnosticEnvelope enforces strict total UTF-8 byte budget across all stream and budget combinations",
  () =>
    Effect.gen(function* () {
      const tiny = buildDiagnosticEnvelope({
        stdout: "x",
        stderr: "y",
        headBytes: 0,
        tailBytes: 1,
      });
      assert.isAtMost(Buffer.byteLength(tiny.diagnostic.text, "utf8"), 1);

      const zero = buildDiagnosticEnvelope({
        stdout: "x",
        stderr: "y",
        headBytes: 0,
        tailBytes: 0,
      });
      assert.strictEqual(zero.diagnostic.text, "");
      assert.strictEqual(Buffer.byteLength(zero.diagnostic.text, "utf8"), 0);
      assert.strictEqual(zero.errorTail, "");

      const budgets = [0, 1, 5, 16, 20, 64, 512] as const;
      const samples = [
        { stdout: "", stderr: "y" },
        { stdout: "x", stderr: "" },
        { stdout: "x", stderr: "y" },
        {
          stdout: Str.repeat(40)("stdout-line-"),
          stderr: Str.repeat(40)("stderr-ERR-"),
        },
        {
          stdout: Str.repeat(20)("🚀αβγ"),
          stderr: Str.repeat(20)("🔥日本語"),
        },
      ] as const;
      const checked = yield* exhaustive({
        axes: {
          head: [0, 4, 16, -3] as const,
          tail: budgets,
          sample: samples,
        },
        prop: ({ head, tail, sample }) =>
          Effect.sync(() => {
            const cap = Math.max(0, head) + Math.max(0, tail);
            const env = buildDiagnosticEnvelope({
              stdout: sample.stdout,
              stderr: sample.stderr,
              headBytes: head,
              tailBytes: tail,
            });
            const actualBytes = Buffer.byteLength(env.diagnostic.text, "utf8");
            assert.isAtMost(
              actualBytes,
              cap,
              `head=${String(head)} tail=${String(tail)} cap=${String(cap)} actual=${String(actualBytes)} text=${JSON.stringify(env.diagnostic.text)}`
            );
            assert.isAtMost(
              Buffer.byteLength(env.errorTail, "utf8"),
              Math.max(0, tail)
            );
          }),
      });
      assert.strictEqual(checked._tag, "Passed");
    })
);

it.live(
  "watchdog rechecks monotonic deadline after synchronous blocking work",
  () =>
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
    })
);

it.live(
  "watchdog completion enforces exact nanosecond >= boundary and runTraceCommand preserves partial output under either watchdog",
  () =>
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
    ),
  30_000
);
