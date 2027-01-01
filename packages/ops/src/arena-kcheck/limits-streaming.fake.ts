import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { compareLimits, formatLimitRow } from "../arena-kcheck.ts";

export const testCompareLimitsStreaming = () =>
  Effect.gen(function* () {
    const events: Array<string> = [];
    const streamed = yield* Effect.promise(() =>
      compareLimits({
        files: ["f1.ndjson", "f2.ndjson", "f3.ndjson"],
        flags: ["max-steps", "max-depth"],
        caps: { "max-steps": 16, "max-depth": 16 },
        jobs: 1,
        onRow: (row) => {
          events.push(`row:${row.file}:${row.flag}`);
        },
        probe: ({ file, flag, limit }) => {
          const key = `probe:${file}:${flag}`;
          if (!events.includes(key)) events.push(key);
          return Promise.resolve(
            limit >= 3
              ? { status: "accept", stdoutSha256: "ok" }
              : { status: "limit_reject" }
          );
        },
      })
    );
    assert.isTrue(streamed.ok);
    assert.strictEqual(streamed.checked, 6);
    assert.deepStrictEqual(
      Arr.map(streamed.rows, (r) => `${r.file}:${r.flag}`),
      [
        "f1.ndjson:max-steps",
        "f1.ndjson:max-depth",
        "f2.ndjson:max-steps",
        "f2.ndjson:max-depth",
        "f3.ndjson:max-steps",
        "f3.ndjson:max-depth",
      ]
    );
    assert.isTrue(
      events.indexOf("row:f1.ndjson:max-steps") <
        events.indexOf("probe:f2.ndjson:max-steps")
    );
    assert.isTrue(
      events.indexOf("row:f2.ndjson:max-depth") <
        events.indexOf("probe:f3.ndjson:max-steps")
    );

    for (const jobs of [1, 2, 3]) {
      let inFlight = 0;
      let maxInFlight = 0;
      const activeFiles = new Set<string>();
      const releaseQueue: Array<() => void> = [];
      const flushBarriers = (): void => {
        const target = Math.min(jobs, 6);
        if (activeFiles.size >= target) {
          const pending = releaseQueue.splice(0, releaseQueue.length);
          for (const fn of pending) fn();
        }
      };
      const parallelFiles = [
        "p0.ndjson",
        "p1.ndjson",
        "p2.ndjson",
        "p3.ndjson",
        "p4.ndjson",
        "p5.ndjson",
      ];
      const parRows: Array<string> = [];
      const parSummary = yield* Effect.promise(() =>
        compareLimits({
          files: parallelFiles,
          flags: ["max-steps"],
          caps: { "max-steps": 8 },
          jobs,
          onRow: (row) => {
            parRows.push(`${row.file}:${row.flag}`);
          },
          probe: async ({ file, limit }) => {
            inFlight += 1;
            if (inFlight > maxInFlight) maxInFlight = inFlight;
            if (!activeFiles.has(file)) {
              activeFiles.add(file);
              flushBarriers();
              if (jobs > 1 && activeFiles.size < jobs) {
                await new Promise<void>((resolveBarrier) => {
                  releaseQueue.push(resolveBarrier);
                });
              }
            }
            await Promise.resolve();
            inFlight -= 1;
            return limit >= 2
              ? { status: "accept", stdoutSha256: "ok" }
              : { status: "limit_reject" };
          },
        })
      );
      assert.isTrue(parSummary.ok);
      assert.strictEqual(parSummary.checked, 6);
      assert.strictEqual(parRows.length, 6);
      assert.isTrue(maxInFlight <= jobs);
      if (jobs > 1) {
        assert.strictEqual(maxInFlight, jobs);
      } else {
        assert.strictEqual(maxInFlight, 1);
      }
      assert.deepStrictEqual(
        Arr.map(parSummary.rows, (r) => r.file),
        parallelFiles
      );
    }

    const mixedSummary = yield* Effect.promise(() =>
      compareLimits({
        files: ["ok.ndjson", "slow.ndjson", "huge.ndjson", "err.ndjson"],
        flags: ["max-steps", "max-depth"],
        caps: { "max-steps": 16, "max-depth": 16 },
        failOnRegression: false,
        onRow: () => undefined,
        probe: ({ file, flag, limit }) => {
          if (file === "slow.ndjson" && flag === "max-steps") {
            return Promise.resolve({ status: "error", reason: "timeout" });
          }
          if (file === "huge.ndjson" && flag === "max-steps") {
            return Promise.resolve({
              status: "error",
              reason: "budget_exceeded",
            });
          }
          if (file === "err.ndjson" && flag === "max-steps") {
            return Promise.resolve({ status: "limit_reject" });
          }
          return Promise.resolve(
            limit >= 4
              ? { status: "accept", stdoutSha256: "ok" }
              : { status: "limit_reject" }
          );
        },
      })
    );
    assert.isFalse(mixedSummary.ok);
    assert.strictEqual(mixedSummary.checked, 3);
    assert.strictEqual(mixedSummary.timedOut, 1);
    assert.strictEqual(mixedSummary.budgeted, 1);
    assert.strictEqual(mixedSummary.errored, 1);
    assert.strictEqual(mixedSummary.rows.length, 6);
    assert.strictEqual(
      Arr.filter(mixedSummary.rows, (r) => r.status === "TIMEOUT").length,
      1
    );
    assert.strictEqual(
      Arr.filter(mixedSummary.rows, (r) => r.status === "BUDGET").length,
      1
    );
    assert.strictEqual(
      Arr.filter(mixedSummary.rows, (r) => r.status === "ERROR").length,
      1
    );
    const formattedNormal = formatLimitRow({
      file: "ok.ndjson",
      flag: "max-steps",
      refMin: 4,
      candMin: 4,
      delta: 0,
      status: "SAME",
      refProbes: 3,
      candProbes: 3,
    });
    assert.strictEqual(formattedNormal, "ok.ndjson\tmax-steps\t4\t4\t0\tSAME");
    const formattedBudget = formatLimitRow({
      file: "huge.ndjson",
      flag: "max-steps",
      refMin: null,
      candMin: null,
      delta: null,
      status: "BUDGET",
      refProbes: 1,
      candProbes: 0,
      detail: "exceeded file_timeout_ms=500",
    });
    assert.strictEqual(
      formattedBudget,
      "huge.ndjson\tmax-steps\t-\t-\t-\tBUDGET (exceeded file_timeout_ms=500)"
    );

    let abortedFlag = false;
    const abortedRows: Array<string> = [];
    const probedFiles: Array<string> = [];
    const abortSummary = yield* Effect.promise(() =>
      compareLimits({
        files: ["a.ndjson", "b.ndjson", "c.ndjson"],
        flags: ["max-steps"],
        caps: { "max-steps": 8 },
        isAborted: () => abortedFlag,
        abortReason: () => "SIGTERM",
        onRow: (row) => {
          abortedRows.push(row.file);
        },
        probe: ({ file, limit }) => {
          if (!probedFiles.includes(file)) probedFiles.push(file);
          if (file === "b.ndjson") {
            abortedFlag = true;
            return Promise.resolve({ status: "error", reason: "aborted" });
          }
          return Promise.resolve(
            limit >= 2
              ? { status: "accept", stdoutSha256: "ok" }
              : { status: "limit_reject" }
          );
        },
      })
    );
    assert.isFalse(abortSummary.ok);
    assert.isTrue(abortSummary.aborted);
    assert.strictEqual(abortSummary.timedOut, 0);
    assert.strictEqual(abortSummary.budgeted, 0);
    assert.strictEqual(abortSummary.errored, 0);
    assert.deepStrictEqual(abortedRows, ["a.ndjson"]);
    assert.deepStrictEqual(probedFiles, ["a.ndjson", "b.ndjson"]);
    assert.strictEqual(abortSummary.failureReason, "interrupted by SIGTERM");

    const runWithServices = Effect.runPromiseWith(yield* Effect.context());
    const lateBudgetSummary = yield* Effect.promise(() =>
      compareLimits({
        files: ["slow-final.ndjson"],
        flags: ["max-steps"],
        caps: { "max-steps": 1 },
        fileTimeoutMs: 100,
        probe: async ({ side }) => {
          if (side === "cand") {
            await runWithServices(Effect.sleep("200 millis"));
          }
          return { status: "accept", stdoutSha256: "ok" };
        },
      })
    );
    assert.isFalse(lateBudgetSummary.ok);
    assert.strictEqual(lateBudgetSummary.checked, 0);
    assert.strictEqual(lateBudgetSummary.budgeted, 1);
    assert.strictEqual(lateBudgetSummary.rows.length, 1);
    assert.strictEqual(lateBudgetSummary.rows[0]?.status, "BUDGET");

    const implicitAbortSummary = yield* Effect.promise(() =>
      compareLimits({
        files: ["a.ndjson", "b.ndjson"],
        flags: ["max-steps"],
        caps: { "max-steps": 4 },
        probe: () => Promise.resolve({ status: "error", reason: "aborted" }),
      })
    );
    assert.isTrue(implicitAbortSummary.aborted);
    assert.isFalse(implicitAbortSummary.ok);
    assert.strictEqual(implicitAbortSummary.checked, 0);
    assert.strictEqual(implicitAbortSummary.timedOut, 0);
    assert.strictEqual(implicitAbortSummary.budgeted, 0);
    assert.strictEqual(implicitAbortSummary.errored, 0);
    assert.strictEqual(
      implicitAbortSummary.failureReason,
      "interrupted by signal"
    );
  });
