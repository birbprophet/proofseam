import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  type ActiveProfiler,
  ActiveProfilerSchema,
  buildInterleavedSchedule,
  type CachegrindCounters,
  computeMedian,
  computeMetricDelta,
  type DuelPairMeasurement,
  type DuelRole,
  DuelRoleSchema,
  type DuelSummary,
  formatDuelSummary,
  type MetricDeltaSummary,
  parseCachegrindOutput,
  parsePerfStatOutput,
  parseRusageOutput,
  parseTimeVerboseOutput,
  type PerfStatCounters,
  type RusageMetrics,
  RusageMetricsSchema,
  summarizeDuelPairs,
  type TrialMeasurement,
  validateTrialMeasurement,
} from "../kcheck-bench.ts";
import { sha256Text, TIMEOUT } from "./shared.fake.ts";

it.effect(
  "buildInterleavedSchedule and profiler/RSS parsers preserve invariants and fail closed on malformed output",
  () =>
    Effect.gen(function* () {
      const schedVerdict = yield* exhaustive({
        axes: { pairs: [-1, 0, 1, 2, 3, 4, 5, 8] as const },
        prop: ({ pairs }) =>
          Effect.sync(() => {
            const res = buildInterleavedSchedule(pairs);
            assert.strictEqual(Result.isSuccess(res), pairs >= 1);
            if (Result.isSuccess(res)) {
              const schedule = res.success;
              assert.strictEqual(schedule.length, pairs);
              for (let i = 0; i < schedule.length; i += 1) {
                const pair = schedule[i];
                assert.isDefined(pair);
                const first: DuelRole = i % 2 === 0 ? "baseline" : "candidate";
                const second: DuelRole = i % 2 === 0 ? "candidate" : "baseline";
                assert.isTrue(
                  Result.isSuccess(S.decodeResult(DuelRoleSchema)(first))
                );
                assert.deepStrictEqual(pair, [first, second]);
              }
              const baseFirst = Arr.filter(
                schedule,
                (p) => p[0] === "baseline"
              ).length;
              assert.strictEqual(baseFirst, Math.ceil(pairs / 2));
            }
          }),
      });
      assert.strictEqual(
        schedVerdict._tag,
        "Passed",
        JSON.stringify(schedVerdict)
      );

      const perfVerdict = yield* exhaustive({
        axes: {
          variant: [
            "valid",
            "valid_with_comments",
            "not_counted",
            "not_supported",
            "missing_cycles",
            "missing_instructions",
            "duplicate_instructions",
            "zero_instructions",
            "malformed_csv",
            "empty",
          ] as const,
        },
        prop: ({ variant }) =>
          Effect.sync(() => {
            const text = {
              valid:
                "123456789,,instructions:u,1000,100.00,1.50,insn per cycle\n82304526,,cycles:u,1000,100.00,,\n",
              valid_with_comments:
                "# started on Tue\n\n500000,,instructions:u,100,100.00\n1000,,cache-misses:u,100,100.00\n250000,,cycles:u,100,100.00\n",
              not_counted:
                "<not counted>,,instructions:u,0,0.00\n250000,,cycles:u,100,100.00\n",
              not_supported:
                "500000,,instructions:u,100,100.00\n<not supported>,,cycles:u,0,0.00\n",
              missing_cycles: "500000,,instructions:u,100,100.00\n",
              missing_instructions: "250000,,cycles:u,100,100.00\n",
              duplicate_instructions:
                "500000,,instructions:u,100,100.00\n500001,,instructions:u,100,100.00\n250000,,cycles:u,100,100.00\n",
              zero_instructions:
                "0,,instructions:u,100,100.00\n250000,,cycles:u,100,100.00\n",
              malformed_csv: "broken line without commas\n",
              empty: "",
            }[variant];
            const res = parsePerfStatOutput(text);
            const ok = variant === "valid" || variant === "valid_with_comments";
            assert.strictEqual(Result.isSuccess(res), ok, variant);
            if (Result.isSuccess(res)) {
              const counters: PerfStatCounters = res.success;
              assert.isTrue(counters.instructions > 0);
              assert.isTrue(counters.cycles > 0);
            }
          }),
      });
      assert.strictEqual(
        perfVerdict._tag,
        "Passed",
        JSON.stringify(perfVerdict)
      );

      const cgVerdict = yield* exhaustive({
        axes: {
          variant: [
            "valid",
            "missing_events",
            "wrong_events",
            "missing_summary",
            "duplicate_summary",
            "zero_summary",
            "non_int_summary",
          ] as const,
        },
        prop: ({ variant }) =>
          Effect.sync(() => {
            const text = {
              valid:
                "desc: I1 cache: none\ncmd: kcheck\nevents: Ir\nsummary: 987654321\n",
              missing_events: "summary: 987654321\n",
              wrong_events: "events: Dr\nsummary: 987654321\n",
              missing_summary: "events: Ir\n",
              duplicate_summary: "events: Ir\nsummary: 100\nsummary: 200\n",
              zero_summary: "events: Ir\nsummary: 0\n",
              non_int_summary: "events: Ir\nsummary: NaN\n",
            }[variant];
            const res = parseCachegrindOutput(text);
            assert.strictEqual(
              Result.isSuccess(res),
              variant === "valid",
              variant
            );
            if (Result.isSuccess(res)) {
              const cg: CachegrindCounters = res.success;
              assert.strictEqual(cg.instructions, 987_654_321);
              assert.strictEqual(cg.cycles, null);
            }
          }),
      });
      assert.strictEqual(cgVerdict._tag, "Passed", JSON.stringify(cgVerdict));

      const timeVerdict = yield* exhaustive({
        axes: {
          variant: [
            "valid_ms",
            "valid_hms",
            "missing_rss",
            "missing_wall",
            "bad_seconds",
            "bad_wall_format",
          ] as const,
        },
        prop: ({ variant }) =>
          Effect.sync(() => {
            const text = {
              valid_ms:
                "\tElapsed (wall clock) time (h:mm:ss or m:ss): 1:23.45\n\tMaximum resident set size (kbytes): 3500000\n",
              valid_hms:
                "\tElapsed (wall clock) time (h:mm:ss or m:ss): 1:02:03.50\n\tMaximum resident set size (kbytes): 4096\n",
              missing_rss:
                "\tElapsed (wall clock) time (h:mm:ss or m:ss): 0:12.00\n",
              missing_wall: "\tMaximum resident set size (kbytes): 4096\n",
              bad_seconds:
                "\tElapsed (wall clock) time (h:mm:ss or m:ss): 0:75.00\n\tMaximum resident set size (kbytes): 4096\n",
              bad_wall_format:
                "\tElapsed (wall clock) time (h:mm:ss or m:ss): nope\n\tMaximum resident set size (kbytes): 4096\n",
            }[variant];
            const res = parseTimeVerboseOutput(text);
            const ok = variant === "valid_ms" || variant === "valid_hms";
            assert.strictEqual(Result.isSuccess(res), ok, variant);
            if (Result.isSuccess(res)) {
              const metrics: RusageMetrics = res.success;
              assert.isTrue(
                Result.isSuccess(S.decodeResult(RusageMetricsSchema)(metrics))
              );
              if (variant === "valid_ms") {
                assert.isTrue(Math.abs(metrics.wallSeconds - 83.45) < 1e-9);
                assert.strictEqual(metrics.peakRssKib, 3_500_000);
              } else {
                assert.isTrue(Math.abs(metrics.wallSeconds - 3723.5) < 1e-9);
                assert.strictEqual(metrics.peakRssKib, 4096);
              }
            }
          }),
      });
      assert.strictEqual(
        timeVerdict._tag,
        "Passed",
        JSON.stringify(timeVerdict)
      );

      const rusageVerdict = yield* exhaustive({
        axes: {
          raw: [
            '{"wallSeconds": 12.5, "peakRssKib": 8192}',
            '{"wallSeconds": -1, "peakRssKib": 8192}',
            '{"wallSeconds": 12.5, "peakRssKib": 8192.5}',
            '{"wallSeconds": 12.5, "peakRssKib": 8192, "extra": 1}',
            '{"wallSeconds": 1, "wallSeconds": 2, "peakRssKib": 8192}',
            "{invalid",
          ] as const,
        },
        prop: ({ raw }) =>
          Effect.sync(() => {
            const res = parseRusageOutput(raw);
            assert.strictEqual(
              Result.isSuccess(res),
              raw === '{"wallSeconds": 12.5, "peakRssKib": 8192}',
              raw
            );
          }),
      });
      assert.strictEqual(
        rusageVerdict._tag,
        "Passed",
        JSON.stringify(rusageVerdict)
      );

      const trialVerdict = yield* exhaustive({
        axes: {
          profiler: ["perf", "cachegrind"] as const,
          exitCode: [0, 1, null] as const,
          signal: [null, "SIGKILL"] as const,
          timedOut: [false, true] as const,
          stdoutBytes: [0, 42] as const,
          cyclesKind: ["positive", "zero", "null"] as const,
        },
        prop: ({
          profiler,
          exitCode,
          signal,
          timedOut,
          stdoutBytes,
          cyclesKind,
        }) =>
          Effect.sync(() => {
            const activeProf: ActiveProfiler = profiler;
            assert.isTrue(
              Result.isSuccess(S.decodeResult(ActiveProfilerSchema)(activeProf))
            );
            const cyclesByKind: Record<
              "positive" | "zero" | "null",
              number | null
            > = {
              positive: 500,
              zero: 0,
              null: null,
            };
            const trial: TrialMeasurement = {
              role: "baseline",
              pairIndex: 0,
              profiler: activeProf,
              exitCode,
              signal,
              timedOut,
              instructions: 1000,
              cycles: cyclesByKind[cyclesKind],
              wallSeconds: 1.2,
              peakRssKib: 1024,
              stdoutSha256: sha256Text("ok"),
              stdoutBytes,
            };
            const res = validateTrialMeasurement({ trial });
            const cyclesOk =
              activeProf === "perf"
                ? cyclesKind === "positive"
                : cyclesKind === "null";
            const shouldPass =
              !timedOut &&
              signal === null &&
              exitCode === 0 &&
              stdoutBytes > 0 &&
              cyclesOk;
            assert.strictEqual(
              Result.isSuccess(res),
              shouldPass,
              JSON.stringify(trial)
            );
          }),
      });
      assert.strictEqual(
        trialVerdict._tag,
        "Passed",
        JSON.stringify(trialVerdict)
      );
    }),
  TIMEOUT
);

it.effect(
  "computeMedian, computeMetricDelta, summarizeDuelPairs, and formatDuelSummary satisfy algebraic invariants",
  () =>
    Effect.gen(function* () {
      assert.isTrue(Result.isFailure(computeMedian([])));
      assert.isTrue(Result.isFailure(computeMedian([1, Number.NaN])));
      assert.isTrue(
        Result.isFailure(
          computeMetricDelta({ baseline: [1], candidate: [1, 2] })
        )
      );
      assert.isTrue(Result.isFailure(summarizeDuelPairs([])));

      const evenMedian = computeMedian([10, 2, 8, 4]);
      assert.isTrue(Result.isSuccess(evenMedian));
      if (Result.isSuccess(evenMedian)) {
        assert.strictEqual(evenMedian.success, 6);
      }

      const verdict = yield* exhaustive({
        axes: {
          a: [100, 200] as const,
          b: [120, 240] as const,
          c: [80, 180] as const,
          shift: [-20, 0, 40] as const,
          profiler: ["perf", "cachegrind"] as const,
        },
        prop: ({ a, b, c, shift, profiler }) =>
          Effect.sync(() => {
            const baseVals = [a, b, c];
            const candVals = Arr.map(baseVals, (v) => v + shift);
            const deltaRes = computeMetricDelta({
              baseline: baseVals,
              candidate: candVals,
            });
            assert(Result.isSuccess(deltaRes));
            const summary: MetricDeltaSummary = deltaRes.success;
            assert.isTrue(summary.baselineMin <= summary.baselineMedian);
            assert.isTrue(summary.baselineMedian <= summary.baselineMax);
            assert.strictEqual(summary.deltaMedian, shift);
            assert.strictEqual(summary.medianDiff, shift);
            const expectedPct = (shift / summary.baselineMedian) * 100;
            assert.isTrue(Math.abs(summary.pctChange - expectedPct) < 1e-9);

            const digest = sha256Text("checked=492\n");
            const pairs: ReadonlyArray<DuelPairMeasurement> = Arr.map(
              baseVals,
              (val, idx) => ({
                pairIndex: idx,
                order:
                  idx % 2 === 0
                    ? (["baseline", "candidate"] as const)
                    : (["candidate", "baseline"] as const),
                baseline: {
                  role: "baseline",
                  pairIndex: idx,
                  profiler,
                  exitCode: 0,
                  signal: null,
                  timedOut: false,
                  instructions: val * 1000,
                  cycles: profiler === "perf" ? val * 500 : null,
                  wallSeconds: val / 100,
                  peakRssKib: 4096,
                  stdoutSha256: digest,
                  stdoutBytes: 12,
                },
                candidate: {
                  role: "candidate",
                  pairIndex: idx,
                  profiler,
                  exitCode: 0,
                  signal: null,
                  timedOut: false,
                  instructions: (val + shift) * 1000,
                  cycles: profiler === "perf" ? (val + shift) * 500 : null,
                  wallSeconds: (val + shift) / 100,
                  peakRssKib: 4096,
                  stdoutSha256: digest,
                  stdoutBytes: 12,
                },
              })
            );
            const duelSummaryRes = summarizeDuelPairs(pairs);
            assert(Result.isSuccess(duelSummaryRes));
            const duelSummary: DuelSummary = duelSummaryRes.success;
            assert.strictEqual(duelSummary.pairs, 3);
            assert.strictEqual(duelSummary.profiler, profiler);
            assert.strictEqual(duelSummary.stdoutMatchedAllPairs, true);
            assert.strictEqual(
              duelSummary.cycles === null,
              profiler === "cachegrind"
            );
            const formatted = formatDuelSummary(duelSummary);
            assert.isTrue(Str.includes(`profiler=${profiler}`)(formatted));
            assert.strictEqual(
              Str.includes("cycles:")(formatted),
              profiler === "perf"
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
