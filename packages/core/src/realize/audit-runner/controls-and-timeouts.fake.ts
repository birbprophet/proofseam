import { assert } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import {
  DEFAULT_AUDIT_TIMEOUT_MS,
  extractUniqueAuditTimeoutFlag,
  formatControlBatchMarkdown,
  formatControlBatchText,
  MAX_AUDIT_TIMEOUT_MS,
  parseAuditTimeoutMs,
  runIsolatedControl,
  runIsolatedControls,
  runWithProgressWatchdog,
  validateAuditTimeoutMs,
} from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as Result from "effect/Result";
import * as Str from "effect/String";
import { TestClock } from "effect/testing";

export const testIsolatedControlRetry = () =>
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
  });

export const testProgressWatchdog = () =>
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
  });

export const testTimeoutParsing = () =>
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
  });

export const testIsolatedControlsBatch = () =>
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
    assert.isTrue(Str.includes("count=2")(dupFwd.controls[0]?.errorTail ?? ""));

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
  });
