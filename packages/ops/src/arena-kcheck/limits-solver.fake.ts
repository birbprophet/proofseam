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
    const probeExitVerdict = yield* exhaustive({
      axes: {
        code: EXIT_CODES,
        timedOut: [false, true] as const,
      },
      prop: ({ code, timedOut }) =>
        Effect.sync(() => {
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
          } else if (code === 0) {
            assert.deepStrictEqual(res, {
              status: "accept",
              stdoutSha256: "deadbeef",
            });
          } else if (code === 1) {
            assert.deepStrictEqual(res, { status: "limit_reject" });
          } else {
            assert.strictEqual(res.status, "error");
          }
        }),
    });
    assert.strictEqual(
      probeExitVerdict._tag,
      "Passed",
      JSON.stringify(probeExitVerdict)
    );

    const thresholds = [
      1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 100, 1024,
      1025, 100_000,
    ];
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
      }
    }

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

    const cmpVerdict = yield* exhaustive({
      axes: {
        refMin: [1, 5, 16],
        candMin: [1, 5, 16],
        failOnRegression: [true, false] as const,
      },
      prop: ({ refMin, candMin, failOnRegression }) =>
        Effect.promise(async () => {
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
          } else if (candMin > refMin) {
            assert.strictEqual(row.status, "REGRESSED");
            assert.strictEqual(summary.regressed, 1);
            assert.strictEqual(summary.maxRegression, candMin - refMin);
            assert.strictEqual(summary.ok, !failOnRegression);
          } else {
            assert.strictEqual(row.status, "SAME");
            assert.strictEqual(summary.same, 1);
            assert.isTrue(summary.ok);
          }
        }),
    });
    assert.strictEqual(cmpVerdict._tag, "Passed", JSON.stringify(cmpVerdict));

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
