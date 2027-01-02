import { assert } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  classifyLimitProbe,
  compareLimits,
  findMinAcceptedLimit,
  type LimitFlag,
} from "../arena-kcheck.ts";
import { EXIT_CODES } from "./support.fake.ts";

export const testLimitsSolver = () =>
  Effect.gen(function* () {
    const timedOutFlags = [false, true] as const;
    const completedProbeTimeout = new Set<string>();
    const completedProbeAccept = new Set<string>();
    const completedProbeReject = new Set<string>();
    const completedProbeError = new Set<string>();
    const probeExitVerdict = yield* exhaustive({
      axes: {
        code: EXIT_CODES,
        timedOut: timedOutFlags,
      },
      prop: ({ code, timedOut }) =>
        Effect.sync(() => {
          const key = `${String(code)}:${String(timedOut)}`;
          const res = classifyLimitProbe({
            exitCode: code,
            timedOut,
            stdoutSha256: "deadbeef",
          });
          if (timedOut) {
            assert.deepStrictEqual(res, {
              status: "error",
              reason: "timeout",
            });
            completedProbeTimeout.add(key);
          } else if (code === 0) {
            assert.deepStrictEqual(res, {
              status: "accept",
              stdoutSha256: "deadbeef",
            });
            completedProbeAccept.add(key);
          } else if (code === 1) {
            assert.deepStrictEqual(res, { status: "limit_reject" });
            completedProbeReject.add(key);
          } else {
            assert.strictEqual(res.status, "error");
            completedProbeError.add(key);
          }
        }),
    });
    assert.strictEqual(
      probeExitVerdict._tag,
      "Passed",
      JSON.stringify(probeExitVerdict)
    );
    const expectedProbeTimeout: Array<string> = [];
    const expectedProbeAccept: Array<string> = [];
    const expectedProbeReject: Array<string> = [];
    const expectedProbeError: Array<string> = [];
    for (const code of EXIT_CODES) {
      for (const timedOut of timedOutFlags) {
        const key = `${String(code)}:${String(timedOut)}`;
        if (timedOut) expectedProbeTimeout.push(key);
        else if (code === 0) expectedProbeAccept.push(key);
        else if (code === 1) expectedProbeReject.push(key);
        else expectedProbeError.push(key);
      }
    }
    assert.sameMembers([...completedProbeTimeout], expectedProbeTimeout);
    assert.sameMembers([...completedProbeAccept], expectedProbeAccept);
    assert.sameMembers([...completedProbeReject], expectedProbeReject);
    assert.sameMembers([...completedProbeError], expectedProbeError);

    const thresholds = [
      1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 100, 1024,
      1025, 100_000,
    ];
    const completedThresholds = new Set<number>();
    const completedUnderCap = new Set<number>();
    for (const threshold of thresholds) {
      const res = yield* Effect.promise(() =>
        findMinAcceptedLimit({
          cap: Math.max(threshold, 200_000),
          probe: (limit) =>
            Promise.resolve(
              limit >= threshold
                ? { status: "accept", stdoutSha256: "ok-sha" }
                : { status: "limit_reject" }
            ),
        })
      );
      assert.isTrue(res.ok, `failed for threshold ${String(threshold)}`);
      assert.strictEqual(res.minAccepted, threshold);
      assert.strictEqual(res.stdoutSha256, "ok-sha");
      const bound = 2 * Math.ceil(Math.log2(threshold + 1)) + 4;
      assert.isTrue(res.probes <= bound);

      const exactCapRes = yield* Effect.promise(() =>
        findMinAcceptedLimit({
          cap: threshold,
          probe: (limit) =>
            Promise.resolve(
              limit >= threshold
                ? { status: "accept", stdoutSha256: "ok-sha" }
                : { status: "limit_reject" }
            ),
        })
      );
      assert.isTrue(exactCapRes.ok);
      assert.strictEqual(exactCapRes.minAccepted, threshold);

      if (threshold > 1) {
        const underCapRes = yield* Effect.promise(() =>
          findMinAcceptedLimit({
            cap: threshold - 1,
            probe: (limit) =>
              Promise.resolve(
                limit >= threshold
                  ? { status: "accept", stdoutSha256: "ok-sha" }
                  : { status: "limit_reject" }
              ),
          })
        );
        assert.isFalse(underCapRes.ok);
        assert.strictEqual(underCapRes.reason, "cap_exceeded");
        completedUnderCap.add(threshold);
      }
      completedThresholds.add(threshold);
    }
    assert.sameMembers([...completedThresholds], thresholds);
    assert.sameMembers(
      [...completedUnderCap],
      thresholds.filter((t) => t > 1)
    );

    const invalidCap = yield* Effect.promise(() =>
      findMinAcceptedLimit({
        cap: 0,
        probe: () => Promise.resolve({ status: "accept", stdoutSha256: "x" }),
      })
    );
    assert.isFalse(invalidCap.ok);
    assert.strictEqual(invalidCap.reason, "invalid_cap");

    const probeErr = yield* Effect.promise(() =>
      findMinAcceptedLimit({
        cap: 16,
        probe: (limit) =>
          Promise.resolve(
            limit === 4
              ? { status: "error", reason: "timeout" }
              : { status: "limit_reject" }
          ),
      })
    );
    assert.isFalse(probeErr.ok);
    assert.strictEqual(probeErr.reason, "probe_error");

    const nonMonoHole = yield* Effect.promise(() =>
      findMinAcceptedLimit({
        cap: 32,
        probe: (limit) =>
          Promise.resolve(
            limit === 4 || limit >= 10
              ? { status: "accept", stdoutSha256: "ok" }
              : { status: "limit_reject" }
          ),
      })
    );
    assert.isFalse(nonMonoHole.ok);
    assert.strictEqual(nonMonoHole.reason, "non_monotonic");

    const nonMonoSha = yield* Effect.promise(() =>
      findMinAcceptedLimit({
        cap: 32,
        probe: (limit) =>
          Promise.resolve(
            limit < 5
              ? { status: "limit_reject" }
              : {
                  status: "accept",
                  stdoutSha256: limit === 8 ? "sha-a" : "sha-b",
                }
          ),
      })
    );
    assert.isFalse(nonMonoSha.ok);
    assert.strictEqual(nonMonoSha.reason, "non_monotonic");

    const limitValues = [1, 5, 16] as const;
    const failFlags = [true, false] as const;
    const completedImproved = new Set<string>();
    const completedRegressed = new Set<string>();
    const completedSame = new Set<string>();
    const cmpVerdict = yield* exhaustive({
      axes: {
        refMin: limitValues,
        candMin: limitValues,
        failOnRegression: failFlags,
      },
      prop: ({ refMin, candMin, failOnRegression }) =>
        Effect.promise(async () => {
          const key = `${String(refMin)}:${String(candMin)}:${String(failOnRegression)}`;
          const summary = await compareLimits({
            files: ["a.ndjson"],
            flags: ["max-steps"] as ReadonlyArray<LimitFlag>,
            caps: { "max-steps": 64 },
            failOnRegression,
            probe: ({ side, limit }) => {
              const target = side === "ref" ? refMin : candMin;
              return Promise.resolve(
                limit >= target
                  ? { status: "accept", stdoutSha256: "same-sha" }
                  : { status: "limit_reject" }
              );
            },
          });
          assert.strictEqual(summary.checked, 1);
          const row = summary.rows[0];
          assert.isDefined(row);
          assert.strictEqual(row.refMin, refMin);
          assert.strictEqual(row.candMin, candMin);
          assert.strictEqual(row.delta, candMin - refMin);
          if (candMin < refMin) {
            assert.strictEqual(row.status, "IMPROVED");
            assert.strictEqual(summary.improved, 1);
            assert.isTrue(summary.ok);
            completedImproved.add(key);
          } else if (candMin > refMin) {
            assert.strictEqual(row.status, "REGRESSED");
            assert.strictEqual(summary.regressed, 1);
            assert.strictEqual(summary.maxRegression, candMin - refMin);
            assert.strictEqual(summary.ok, !failOnRegression);
            completedRegressed.add(key);
          } else {
            assert.strictEqual(row.status, "SAME");
            assert.strictEqual(summary.same, 1);
            assert.isTrue(summary.ok);
            completedSame.add(key);
          }
        }),
    });
    assert.strictEqual(cmpVerdict._tag, "Passed", JSON.stringify(cmpVerdict));
    const expectedImproved: Array<string> = [];
    const expectedRegressed: Array<string> = [];
    const expectedSame: Array<string> = [];
    for (const refMin of limitValues) {
      for (const candMin of limitValues) {
        for (const failOnRegression of failFlags) {
          const key = `${String(refMin)}:${String(candMin)}:${String(failOnRegression)}`;
          if (candMin < refMin) expectedImproved.push(key);
          else if (candMin > refMin) expectedRegressed.push(key);
          else expectedSame.push(key);
        }
      }
    }
    assert.sameMembers([...completedImproved], expectedImproved);
    assert.sameMembers([...completedRegressed], expectedRegressed);
    assert.sameMembers([...completedSame], expectedSame);

    const mismatchSummary = yield* Effect.promise(() =>
      compareLimits({
        files: ["a.ndjson"],
        flags: ["max-depth"],
        caps: { "max-depth": 32 },
        probe: ({ side, limit }) =>
          Promise.resolve(
            limit >= 5
              ? {
                  status: "accept",
                  stdoutSha256: side === "ref" ? "sha-ref" : "sha-cand",
                }
              : { status: "limit_reject" }
          ),
      })
    );
    assert.isFalse(mismatchSummary.ok);
    assert.isTrue(
      mismatchSummary.failureReason !== null &&
        Str.includes("stdout_mismatch")(mismatchSummary.failureReason)
    );

    const refNonMonoAtCand = yield* Effect.promise(() =>
      compareLimits({
        files: ["a.ndjson"],
        flags: ["max-nodes"],
        caps: { "max-nodes": 32 },
        probe: ({ side, limit }) => {
          if (side === "ref") {
            if (limit === 3 || limit === 4 || limit === 5) {
              return Promise.resolve({
                status: "accept",
                stdoutSha256: "same",
              });
            }
            return Promise.resolve({ status: "limit_reject" });
          }
          return Promise.resolve(
            limit >= 9
              ? { status: "accept", stdoutSha256: "same" }
              : { status: "limit_reject" }
          );
        },
      })
    );
    assert.isFalse(refNonMonoAtCand.ok);
    assert.isTrue(
      refNonMonoAtCand.failureReason !== null &&
        Str.includes("non_monotonic")(refNonMonoAtCand.failureReason)
    );
    assert.strictEqual(refNonMonoAtCand.errored, 1);
    assert.strictEqual(refNonMonoAtCand.rows[0]?.status, "ERROR");
  });
