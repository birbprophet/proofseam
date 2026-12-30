import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import {
  ActiveProfilerSchema,
  BenchCommandSchema,
  DEFAULT_CONCURRENCY,
  DEFAULT_JOBS,
  DEFAULT_MIN_AVAILABLE_MEM_MIB,
  DEFAULT_PAIRS,
  DEFAULT_TIMEOUT_MS,
  DuelOptionsSchema,
  DuelRoleSchema,
  ExpectedOutcomeSchema,
  LARGE_INPUT_BYTES_THRESHOLD,
  MutateOptionsSchema,
  MutationEntrySchema,
  MutationManifestSchema,
  PERF_EVENTS,
  ProfilerKindSchema,
  RusageMetricsSchema,
  applyExactSingleMatch,
  buildInterleavedSchedule,
  checkDuelSafetyPolicy,
  computeMedian,
  computeMetricDelta,
  formatDuelSummary,
  formatMutationReport,
  parseBenchArgs,
  parseCachegrindOutput,
  parseMemAvailableKib,
  parseMutationManifest,
  parsePerfStatOutput,
  parseRusageOutput,
  parseTimeVerboseOutput,
  rejectPathTraversal,
  resolvePathWithinRoot,
  restoreExactSingleMatch,
  runBenchCli,
  runDuel,
  runMutationReplay,
  summarizeDuelPairs,
  validateDuelBinaries,
  validateSafeRelativePath,
  validateTrialMeasurement,
  type ActiveProfiler,
  type BenchCommand,
  type CachegrindCounters,
  type DuelOptions,
  type DuelPairMeasurement,
  type DuelRole,
  type DuelRunnerDeps,
  type DuelSummary,
  type ExpectedOutcome,
  type MetricDeltaSummary,
  type MutateCheckRun,
  type MutateOptions,
  type MutateRunnerDeps,
  type MutationEntry,
  type MutationManifest,
  type MutationReplayReport,
  type MutationResult,
  type PerfStatCounters,
  type ProfilerKind,
  type RusageMetrics,
  type TrialMeasurement,
} from "./kcheck-bench.ts";

const TIMEOUT = 60_000;

const sha256Text = (text: string): string =>
  createHash("sha256").update(text, "utf8").digest("hex");

const withTempDir = <A, E>(
  prefix: string,
  use: (dir: string) => Effect.Effect<A, E>
): Effect.Effect<A, E> =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), prefix)))
    ),
    use,
    (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

const makeExecutable = (filePath: string, content: string): void => {
  fs.writeFileSync(filePath, content, { mode: 0o755 });
  fs.chmodSync(filePath, 0o755);
};

it.effect(
  "parseBenchArgs decodes valid duel and mutate commands with Schema invariants and fails closed on invalid inputs",
  () =>
    Effect.gen(function* () {
      assert.strictEqual(PERF_EVENTS, "instructions:u,cycles:u");
      const verdict = yield* exhaustive({
        axes: {
          mode: ["duel", "mutate", "unknown", "empty"] as const,
          aliasStyle: ["long", "short"] as const,
          profiler: ["auto", "perf", "cachegrind", "bogus"] as const,
          json: [false, true] as const,
          badCase: [
            "none",
            "traversal",
            "duplicate",
            "zero_int",
            "float_int",
            "unknown_flag",
            "missing_value",
          ] as const,
        },
        prop: ({ mode, aliasStyle, profiler, json, badCase }) =>
          Effect.sync(() => {
            if (mode === "empty") {
              assert.isTrue(Result.isFailure(parseBenchArgs([])));
              return;
            }
            if (mode === "unknown") {
              assert.isTrue(Result.isFailure(parseBenchArgs(["compare"])));
              return;
            }
            if (mode === "duel") {
              const baseFlag = aliasStyle === "long" ? "--baseline" : "--ref";
              const candFlag = aliasStyle === "long" ? "--candidate" : "--bin";
              const args: Array<string> = [
                "duel",
                baseFlag,
                badCase === "traversal" ? "../stale/kcheck" : "/opt/bin/base",
                candFlag,
                "/opt/bin/cand",
                "--input",
                "/data/mathlib.ndjson",
                "--profiler",
                profiler,
              ];
              if (json) args.push("--json");
              if (badCase === "duplicate") args.push("--ref", "/opt/bin/other");
              if (badCase === "zero_int") args.push("--pairs", "0");
              if (badCase === "float_int") args.push("--jobs", "1.5");
              if (badCase === "unknown_flag") args.push("--bogus-flag");
              if (badCase === "missing_value") args.push("--timeout-ms");

              const res = parseBenchArgs(args);
              const shouldPass = badCase === "none" && profiler !== "bogus";
              assert.strictEqual(
                Result.isSuccess(res),
                shouldPass,
                JSON.stringify({ mode, aliasStyle, profiler, badCase, res })
              );
              if (Result.isSuccess(res)) {
                const cmd: BenchCommand = res.success;
                assert.strictEqual(cmd.mode, "duel");
                if (cmd.mode === "duel") {
                  const duel: DuelOptions = cmd;
                  assert.strictEqual(duel.pairs, DEFAULT_PAIRS);
                  assert.strictEqual(duel.jobs, DEFAULT_JOBS);
                  assert.strictEqual(duel.concurrency, DEFAULT_CONCURRENCY);
                  assert.strictEqual(
                    duel.minAvailableMemMib,
                    DEFAULT_MIN_AVAILABLE_MEM_MIB
                  );
                  assert.strictEqual(
                    duel.largeInputThresholdBytes,
                    LARGE_INPUT_BYTES_THRESHOLD
                  );
                  assert.strictEqual(duel.timeoutMs, DEFAULT_TIMEOUT_MS);
                  assert.strictEqual(duel.json, json);
                  assert.isTrue(
                    Result.isSuccess(S.decodeResult(DuelOptionsSchema)(duel))
                  );
                  assert.isTrue(
                    Result.isSuccess(S.decodeResult(BenchCommandSchema)(duel))
                  );
                  const prof: ProfilerKind = duel.profiler;
                  assert.isTrue(
                    Result.isSuccess(S.decodeResult(ProfilerKindSchema)(prof))
                  );
                }
              }
              return;
            }

            const args: Array<string> = [
              "mutate",
              "--manifest",
              badCase === "traversal"
                ? "/tmp/ok/../../etc/passwd"
                : "/tmp/mutants.json",
              "--source-root",
              "/tmp/repo",
              "--check-cmd",
              "/usr/bin/env",
              "--check-arg",
              "true",
            ];
            if (json) args.push("--json");
            if (badCase === "duplicate")
              args.push("--manifest", "/tmp/other.json");
            if (badCase === "zero_int") args.push("--timeout-ms", "0");
            if (badCase === "float_int") args.push("--timeout-ms", "2.5");
            if (badCase === "unknown_flag") args.push("--unknown");
            if (badCase === "missing_value") args.push("--check-arg");

            const res = parseBenchArgs(args);
            const shouldPass = badCase === "none";
            assert.strictEqual(
              Result.isSuccess(res),
              shouldPass,
              JSON.stringify({ mode, badCase, res })
            );
            if (Result.isSuccess(res) && res.success.mode === "mutate") {
              const mut: MutateOptions = res.success;
              assert.strictEqual(mut.timeoutMs, DEFAULT_TIMEOUT_MS);
              assert.strictEqual(mut.json, json);
              assert.isTrue(
                Result.isSuccess(S.decodeResult(MutateOptionsSchema)(mut))
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "path validators and root containment reject traversal, absolute paths, control chars, and symlinks",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          candidate: [
            "src/lib.rs",
            "a/b/c.ts",
            "",
            "   ",
            "../escape.rs",
            "a/../b.rs",
            "a/./b.rs",
            "/etc/passwd",
            "C:\\Windows\\win.ini",
            "a\\b.rs",
            "a//b.rs",
            "a/\u0000b.rs",
          ] as const,
        },
        prop: ({ candidate }) =>
          Effect.sync(() => {
            const relOk =
              candidate === "src/lib.rs" || candidate === "a/b/c.ts";
            assert.strictEqual(
              Result.isSuccess(validateSafeRelativePath(candidate)),
              relOk,
              candidate
            );
            const travOk =
              candidate === "src/lib.rs" ||
              candidate === "a/b/c.ts" ||
              candidate === "a/./b.rs" ||
              candidate === "/etc/passwd" ||
              candidate === "C:\\Windows\\win.ini" ||
              candidate === "a\\b.rs" ||
              candidate === "a//b.rs";
            assert.strictEqual(
              Result.isSuccess(rejectPathTraversal(candidate)),
              travOk,
              candidate
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      yield* withTempDir("proofseam-kbench-root-", (dir) =>
        Effect.gen(function* () {
          const root = path.join(dir, "root");
          const outside = path.join(dir, "outside.txt");
          fs.mkdirSync(path.join(root, "sub"), { recursive: true });
          fs.writeFileSync(path.join(root, "sub", "ok.rs"), "fn f() {}\n");
          fs.writeFileSync(outside, "secret\n");
          fs.symlinkSync(outside, path.join(root, "sub", "escape.rs"));
          fs.symlinkSync(
            path.join(root, "sub", "ok.rs"),
            path.join(root, "sub", "internal-link.rs")
          );

          const fsVerdict = yield* exhaustive({
            axes: {
              target: [
                "sub/ok.rs",
                "sub/escape.rs",
                "sub/internal-link.rs",
                "sub/missing.rs",
                "sub",
                "../outside.txt",
              ] as const,
            },
            prop: ({ target }) =>
              Effect.sync(() => {
                const resolved = resolvePathWithinRoot({
                  rootDir: root,
                  relPath: target,
                });
                assert.strictEqual(
                  Result.isSuccess(resolved),
                  target === "sub/ok.rs",
                  target
                );
              }),
          });
          assert.strictEqual(
            fsVerdict._tag,
            "Passed",
            JSON.stringify(fsVerdict)
          );
        })
      );
    }),
  TIMEOUT
);

it.effect(
  "memory and single-pair concurrency policy enforces fail-closed limits on large inputs and low memory",
  () =>
    Effect.gen(function* () {
      const memVerdict = yield* exhaustive({
        axes: {
          sample: [
            "MemTotal:       32768000 kB\nMemAvailable:   20000000 kB\n",
            "MemAvailable:        0 kB\n",
            "MemTotal:       32768000 kB\n",
            "MemAvailable:   -100 kB\n",
            "MemAvailable:   abc kB\n",
          ] as const,
        },
        prop: ({ sample }) =>
          Effect.sync(() => {
            const parsed = parseMemAvailableKib(sample);
            const valid =
              Str.includes("MemAvailable:   20000000 kB")(sample) ||
              Str.includes("MemAvailable:        0 kB")(sample);
            assert.strictEqual(Result.isSuccess(parsed), valid, sample);
            if (Result.isSuccess(parsed)) {
              assert.strictEqual(
                parsed.success,
                Str.includes("20000000")(sample) ? 20_000_000 : 0
              );
            }
          }),
      });
      assert.strictEqual(memVerdict._tag, "Passed", JSON.stringify(memVerdict));

      const policyVerdict = yield* exhaustive({
        axes: {
          concurrency: [0, 1, 2, 4] as const,
          inputSizeBytes: [
            1024,
            LARGE_INPUT_BYTES_THRESHOLD - 1,
            LARGE_INPUT_BYTES_THRESHOLD,
            6_740_000_000,
          ] as const,
          availableMemMib: [4096, 16_383, 16_384, 24_000] as const,
          minAvailableMemMib: [0, 16_384] as const,
        },
        prop: ({
          concurrency,
          inputSizeBytes,
          availableMemMib,
          minAvailableMemMib,
        }) =>
          Effect.sync(() => {
            const res = checkDuelSafetyPolicy({
              concurrency,
              inputSizeBytes,
              largeInputThresholdBytes: LARGE_INPUT_BYTES_THRESHOLD,
              availableMemMib,
              minAvailableMemMib,
            });
            const isLarge = inputSizeBytes >= LARGE_INPUT_BYTES_THRESHOLD;
            const memOk =
              minAvailableMemMib === 0 || availableMemMib >= minAvailableMemMib;
            const concOk = concurrency >= 1 && (!isLarge || concurrency === 1);
            assert.strictEqual(
              Result.isSuccess(res),
              concOk && memOk,
              JSON.stringify({
                concurrency,
                inputSizeBytes,
                availableMemMib,
                minAvailableMemMib,
              })
            );
          }),
      });
      assert.strictEqual(
        policyVerdict._tag,
        "Passed",
        JSON.stringify(policyVerdict)
      );
    }),
  TIMEOUT
);

it.effect(
  "validateDuelBinaries rejects missing, non-executable, same-path, symlink-aliased, and identical-SHA binaries",
  () =>
    withTempDir("proofseam-kbench-bins-", (dir) =>
      Effect.gen(function* () {
        const baseBin = path.join(dir, "base");
        const candBin = path.join(dir, "cand");
        const staleCopy = path.join(dir, "stale-copy");
        const symSame = path.join(dir, "sym-same");
        const nonExec = path.join(dir, "non-exec");
        const subDir = path.join(dir, "subdir");
        makeExecutable(baseBin, "#!/bin/sh\necho base-v1\n");
        makeExecutable(candBin, "#!/bin/sh\necho cand-v2\n");
        makeExecutable(staleCopy, "#!/bin/sh\necho base-v1\n");
        fs.symlinkSync(baseBin, symSame);
        fs.writeFileSync(nonExec, "#!/bin/sh\necho noexec\n", { mode: 0o644 });
        fs.mkdirSync(subDir);

        const verdict = yield* exhaustive({
          axes: {
            scenario: [
              "distinct",
              "same_path",
              "symlink_same",
              "identical_copy",
              "missing_base",
              "missing_cand",
              "non_exec_cand",
              "dir_cand",
            ] as const,
          },
          prop: ({ scenario }) =>
            Effect.sync(() => {
              const pair = {
                distinct: { baselinePath: baseBin, candidatePath: candBin },
                same_path: { baselinePath: baseBin, candidatePath: baseBin },
                symlink_same: { baselinePath: baseBin, candidatePath: symSame },
                identical_copy: {
                  baselinePath: baseBin,
                  candidatePath: staleCopy,
                },
                missing_base: {
                  baselinePath: path.join(dir, "nope"),
                  candidatePath: candBin,
                },
                missing_cand: {
                  baselinePath: baseBin,
                  candidatePath: path.join(dir, "nope"),
                },
                non_exec_cand: {
                  baselinePath: baseBin,
                  candidatePath: nonExec,
                },
                dir_cand: { baselinePath: baseBin, candidatePath: subDir },
              }[scenario];
              const res = validateDuelBinaries(pair);
              assert.strictEqual(
                Result.isSuccess(res),
                scenario === "distinct",
                scenario
              );
              if (Result.isSuccess(res)) {
                assert.notStrictEqual(
                  res.success.baselineRealPath,
                  res.success.candidateRealPath
                );
                assert.notStrictEqual(
                  res.success.baselineSha256,
                  res.success.candidateSha256
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  TIMEOUT
);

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
            assert.isTrue(Result.isSuccess(deltaRes));
            if (Result.isFailure(deltaRes)) return;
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
            assert.isTrue(Result.isSuccess(duelSummaryRes));
            if (Result.isFailure(duelSummaryRes)) return;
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

it.effect(
  "runDuel and runBenchCli enforce safety guards, interleaved order, cachegrind fallback, and stdout parity",
  () =>
    withTempDir("proofseam-kbench-duel-", (dir) =>
      Effect.gen(function* () {
        const baseBin = path.join(dir, "kcheck-base");
        const candBin = path.join(dir, "kcheck-cand");
        const inputFile = path.join(dir, "corpus.ndjson");
        makeExecutable(baseBin, "#!/bin/sh\necho base\n");
        makeExecutable(candBin, "#!/bin/sh\necho cand\n");
        fs.writeFileSync(inputFile, '{"decl":"a"}\n');
        const inputBytes = fs.statSync(inputFile).size;

        const verdict = yield* exhaustive({
          axes: {
            requestedProfiler: ["auto", "perf", "cachegrind"] as const,
            pmuAvailable: [true, false] as const,
            concurrency: [1, 2] as const,
            largeInput: [false, true] as const,
            memAvailableMib: [12_000, 20_000] as const,
            stdoutMatches: [true, false] as const,
            oomKilled: [false, true] as const,
          },
          prop: ({
            requestedProfiler,
            pmuAvailable,
            concurrency,
            largeInput,
            memAvailableMib,
            stdoutMatches,
            oomKilled,
          }) =>
            Effect.gen(function* () {
              const observed: Array<readonly [number, DuelRole]> = [];
              const deps: DuelRunnerDeps = {
                readMeminfo: () =>
                  Result.succeed(
                    `MemAvailable: ${String(memAvailableMib * 1024)} kB\n`
                  ),
                probeProfiler: (req) => {
                  if (req === "perf") {
                    return pmuAvailable
                      ? Result.succeed("perf")
                      : Result.fail("PMU unavailable");
                  }
                  if (req === "cachegrind") return Result.succeed("cachegrind");
                  return Result.succeed(pmuAvailable ? "perf" : "cachegrind");
                },
                executeTrial: (trialIn) => {
                  observed.push([trialIn.pairIndex, trialIn.role]);
                  const isCand = trialIn.role === "candidate";
                  const sha =
                    isCand && !stdoutMatches
                      ? sha256Text("diverged\n")
                      : sha256Text("ok\n");
                  if (isCand && oomKilled) {
                    return Result.succeed({
                      role: trialIn.role,
                      pairIndex: trialIn.pairIndex,
                      profiler: trialIn.profiler,
                      exitCode: null,
                      signal: "SIGKILL",
                      timedOut: false,
                      instructions: 0,
                      cycles: trialIn.profiler === "perf" ? 0 : null,
                      wallSeconds: 0.2,
                      peakRssKib: 0,
                      stdoutSha256: sha256Text(""),
                      stdoutBytes: 0,
                    });
                  }
                  const perfCycles = isCand ? 450_000 : 500_000;
                  return Result.succeed({
                    role: trialIn.role,
                    pairIndex: trialIn.pairIndex,
                    profiler: trialIn.profiler,
                    exitCode: 0,
                    signal: null,
                    timedOut: false,
                    instructions: isCand ? 900_000 : 1_000_000,
                    cycles: trialIn.profiler === "perf" ? perfCycles : null,
                    wallSeconds: isCand ? 0.9 : 1.0,
                    peakRssKib: 8192,
                    stdoutSha256: sha,
                    stdoutBytes: 3,
                  });
                },
              };

              const threshold = largeInput ? inputBytes : inputBytes + 1024;
              const options: DuelOptions = {
                mode: "duel",
                baselinePath: baseBin,
                candidatePath: candBin,
                inputPath: inputFile,
                pairs: 2,
                jobs: 1,
                concurrency,
                profiler: requestedProfiler,
                minAvailableMemMib: 16_384,
                largeInputThresholdBytes: threshold,
                timeoutMs: 10_000,
                extraArgs: [],
                json: true,
              };

              const res = yield* Effect.result(runDuel({ options, deps }));
              const policyOk =
                (!largeInput || concurrency === 1) && memAvailableMib >= 16_384;
              const profilerOk = requestedProfiler !== "perf" || pmuAvailable;
              const shouldPass =
                policyOk && profilerOk && stdoutMatches && !oomKilled;

              assert.strictEqual(
                Result.isSuccess(res),
                shouldPass,
                JSON.stringify({
                  requestedProfiler,
                  pmuAvailable,
                  concurrency,
                  largeInput,
                  memAvailableMib,
                  stdoutMatches,
                  oomKilled,
                })
              );

              if (!policyOk || !profilerOk) {
                assert.strictEqual(observed.length, 0);
              }
              if (Result.isSuccess(res)) {
                assert.deepStrictEqual(observed, [
                  [0, "baseline"],
                  [0, "candidate"],
                  [1, "candidate"],
                  [1, "baseline"],
                ]);
                const expectedProf: ActiveProfiler =
                  requestedProfiler === "cachegrind" || !pmuAvailable
                    ? "cachegrind"
                    : "perf";
                assert.strictEqual(res.success.profiler, expectedProf);
                assert.strictEqual(res.success.instructions.pctChange, -10);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const cliRes = yield* runBenchCli({
          argv: [
            "duel",
            "--baseline",
            baseBin,
            "--candidate",
            candBin,
            "--input",
            inputFile,
            "--pairs",
            "2",
            "--min-mem-mib",
            "0",
            "--json",
          ],
          deps: {
            duel: {
              probeProfiler: () => Result.succeed("cachegrind"),
              executeTrial: (t) =>
                Result.succeed({
                  role: t.role,
                  pairIndex: t.pairIndex,
                  profiler: "cachegrind",
                  exitCode: 0,
                  signal: null,
                  timedOut: false,
                  instructions: t.role === "candidate" ? 950_000 : 1_000_000,
                  cycles: null,
                  wallSeconds: 0.5,
                  peakRssKib: 4096,
                  stdoutSha256: sha256Text("ok\n"),
                  stdoutBytes: 3,
                }),
            },
          },
        });
        assert.strictEqual(cliRes.exitCode, 0);
        assert.isTrue(Str.includes('"profiler": "cachegrind"')(cliRes.stdout));
      })
    ),
  TIMEOUT
);

it.effect(
  "parseMutationManifest and apply/restore single-match invariants fail closed on ambiguity and invalid manifests",
  () =>
    Effect.gen(function* () {
      const manifestVerdict = yield* exhaustive({
        axes: {
          variant: [
            "valid",
            "duplicate_id",
            "traversal_file",
            "absolute_file",
            "noop_replace",
            "empty_mutations",
            "excess_field",
            "duplicate_json_key",
            "bad_outcome",
          ] as const,
        },
        prop: ({ variant }) =>
          Effect.sync(() => {
            const raw = {
              valid:
                '{"version":2,"mutations":[{"id":"m1","file":"src/a.rs","find":"x == 1","replace":"x != 1","ladder":"WontHold","oracle":"eq","expectedOutcome":"killed"}]}',
              duplicate_id:
                '{"version":2,"mutations":[{"id":"m1","file":"src/a.rs","find":"a","replace":"b","ladder":"WontHold","oracle":"eq","expectedOutcome":"killed"},{"id":"m1","file":"src/a.rs","find":"c","replace":"d","ladder":"WontHold","oracle":"eq","expectedOutcome":"killed"}]}',
              traversal_file:
                '{"version":2,"mutations":[{"id":"m1","file":"../a.rs","find":"a","replace":"b","ladder":"WontHold","oracle":"eq","expectedOutcome":"killed"}]}',
              absolute_file:
                '{"version":2,"mutations":[{"id":"m1","file":"/etc/passwd","find":"a","replace":"b","ladder":"WontHold","oracle":"eq","expectedOutcome":"killed"}]}',
              noop_replace:
                '{"version":2,"mutations":[{"id":"m1","file":"src/a.rs","find":"a","replace":"a","ladder":"WontHold","oracle":"eq","expectedOutcome":"killed"}]}',
              empty_mutations: '{"version":2,"mutations":[]}',
              excess_field:
                '{"version":2,"extra":true,"mutations":[{"id":"m1","file":"src/a.rs","find":"a","replace":"b","ladder":"WontHold","oracle":"eq","expectedOutcome":"killed"}]}',
              duplicate_json_key:
                '{"version":2,"version":2,"mutations":[{"id":"m1","file":"src/a.rs","find":"a","replace":"b","ladder":"WontHold","oracle":"eq","expectedOutcome":"killed"}]}',
              bad_outcome:
                '{"version":2,"mutations":[{"id":"m1","file":"src/a.rs","find":"a","replace":"b","ladder":"WontHold","oracle":"eq","expectedOutcome":"ignored"}]}',
            }[variant];
            const res = parseMutationManifest(raw);
            assert.strictEqual(
              Result.isSuccess(res),
              variant === "valid",
              variant
            );
            if (Result.isSuccess(res)) {
              const manifest: MutationManifest = res.success;
              const entry: MutationEntry = manifest.mutations[0];
              const outcome: ExpectedOutcome = entry.expectedOutcome;
              assert.isTrue(
                Result.isSuccess(
                  S.decodeResult(MutationManifestSchema)(manifest)
                )
              );
              assert.isTrue(
                Result.isSuccess(S.decodeResult(MutationEntrySchema)(entry))
              );
              assert.isTrue(
                Result.isSuccess(S.decodeResult(ExpectedOutcomeSchema)(outcome))
              );
            }
          }),
      });
      assert.strictEqual(
        manifestVerdict._tag,
        "Passed",
        JSON.stringify(manifestVerdict)
      );

      const matchVerdict = yield* exhaustive({
        axes: {
          source: ["alpha beta gamma", "alpha alpha", "delta", "aaa"] as const,
          find: ["alpha", "aa", ""] as const,
          replace: ["ALPHA", "alpha"] as const,
        },
        prop: ({ source, find, replace }) =>
          Effect.sync(() => {
            const applied = applyExactSingleMatch({ source, find, replace });
            const expectedOk =
              find !== "" &&
              find !== replace &&
              source === "alpha beta gamma" &&
              find === "alpha";
            assert.strictEqual(
              Result.isSuccess(applied),
              expectedOk,
              JSON.stringify({ source, find, replace })
            );
            if (Result.isSuccess(applied)) {
              const restored = restoreExactSingleMatch({
                mutated: applied.success,
                find,
                replace,
                original: source,
              });
              assert.isTrue(Result.isSuccess(restored));
              if (Result.isSuccess(restored)) {
                assert.strictEqual(restored.success, source);
              }
              assert.isTrue(
                Result.isFailure(
                  restoreExactSingleMatch({
                    mutated: `${applied.success}!`,
                    find,
                    replace,
                    original: source,
                  })
                )
              );
            }
          }),
      });
      assert.strictEqual(
        matchVerdict._tag,
        "Passed",
        JSON.stringify(matchVerdict)
      );
    }),
  TIMEOUT
);

it.effect(
  "runMutationReplay replays deterministically in an isolated copy without ever mutating live sourceRoot",
  () =>
    withTempDir("proofseam-kbench-mut-", (dir) =>
      Effect.gen(function* () {
        const sourceRoot = path.join(dir, "live-src");
        fs.mkdirSync(path.join(sourceRoot, "src"), { recursive: true });
        const targetFile = path.join(sourceRoot, "src", "kernel.rs");
        const originalCode = [
          "pub fn check(a: u32, b: u32) -> bool {",
          "    let eq = a == b;",
          "    let bound = a < 100;",
          "    eq && bound",
          "}",
          "",
        ];
        const originalText = Arr.join(originalCode, "\n");
        fs.writeFileSync(targetFile, originalText, "utf8");
        const liveShaBefore = sha256Text(fs.readFileSync(targetFile, "utf8"));

        const manifestPath = path.join(dir, "mutants.json");
        const manifestText = yield* S.encodeEffect(
          S.fromJsonString(MutationManifestSchema, { space: 2 })
        )({
          version: 2,
          mutations: [
            {
              id: "mut-eq",
              file: "src/kernel.rs",
              find: "a == b",
              replace: "a != b",
              expectedOutcome: "killed",
              ladder: "WontHold",
              oracle: "eq",
            },
            {
              id: "mut-bound",
              file: "src/kernel.rs",
              find: "a < 100",
              replace: "a <= 100",
              expectedOutcome: "killed",
              ladder: "WontHold",
              oracle: "eq",
            },
          ],
        });
        fs.writeFileSync(manifestPath, manifestText, "utf8");

        const eqOutcomes: Record<
          "kill_exit" | "kill_timeout" | "survive",
          MutateCheckRun
        > = {
          kill_exit: {
            exitCode: 1,
            signal: null,
            timedOut: false,
            evidence: '["WontHold","eq"]\n',
          },
          kill_timeout: { exitCode: null, signal: "SIGKILL", timedOut: true },
          survive: { exitCode: 0, signal: null, timedOut: false },
        };

        const verdict = yield* exhaustive({
          axes: {
            eqBehavior: ["kill_exit", "kill_timeout", "survive"] as const,
            boundBehavior: ["kill_exit", "survive"] as const,
          },
          prop: ({ eqBehavior, boundBehavior }) =>
            Effect.gen(function* () {
              const observedCwds: Array<string> = [];
              const deps: MutateRunnerDeps = {
                runCheck: (ctx) => {
                  observedCwds.push(ctx.cwd);
                  assert.notStrictEqual(ctx.cwd, sourceRoot);
                  const currentLive = fs.readFileSync(targetFile, "utf8");
                  assert.strictEqual(currentLive, originalText);
                  const mutatedCopy = fs.readFileSync(
                    path.join(ctx.cwd, "src", "kernel.rs"),
                    "utf8"
                  );
                  if (ctx.mutationId === "") {
                    assert.strictEqual(mutatedCopy, originalText);
                    return Result.succeed(eqOutcomes.survive);
                  }
                  if (ctx.mutationId === "mut-eq") {
                    assert.isTrue(Str.includes("a != b")(mutatedCopy));
                    assert.isTrue(Str.includes("a < 100")(mutatedCopy));
                    return Result.succeed(eqOutcomes[eqBehavior]);
                  }
                  assert.isTrue(Str.includes("a == b")(mutatedCopy));
                  assert.isTrue(Str.includes("a <= 100")(mutatedCopy));
                  const outcome: MutateCheckRun =
                    boundBehavior === "kill_exit"
                      ? eqOutcomes.kill_exit
                      : eqOutcomes.survive;
                  return Result.succeed(outcome);
                },
              };

              const res = yield* Effect.result(
                runMutationReplay({
                  options: {
                    mode: "mutate",
                    manifestPath,
                    sourceRoot,
                    checkCmd: process.execPath,
                    checkArgs: ["-e", "process.exit(1)"],
                    timeoutMs: 5000,
                    json: false,
                  },
                  deps,
                })
              );
              if (eqBehavior === "kill_timeout") {
                assert.isTrue(Result.isFailure(res));
                assert.strictEqual(
                  fs.readFileSync(targetFile, "utf8"),
                  originalText
                );
                for (const cwd of observedCwds)
                  assert.isFalse(fs.existsSync(cwd));
                return;
              }
              assert.isTrue(Result.isSuccess(res));
              if (Result.isFailure(res)) return;
              assert.strictEqual(new Set(observedCwds).size, 3);
              const report: MutationReplayReport = res.success;
              const eqKilled = eqBehavior !== "survive";
              const boundKilled = boundBehavior !== "survive";
              const expectedKilled = (eqKilled ? 1 : 0) + (boundKilled ? 1 : 0);
              const expectedSurvived = 2 - expectedKilled;
              assert.strictEqual(report.total, 2);
              assert.strictEqual(report.killed, expectedKilled);
              assert.strictEqual(report.survived, expectedSurvived);
              assert.strictEqual(report.timedOut, 0);
              assert.strictEqual(report.mismatchedExpected, expectedSurvived);
              assert.strictEqual(report.ok, expectedSurvived === 0);
              for (const item of report.results) {
                const entry: MutationResult = item;
                assert.strictEqual(entry.restoredExact, true);
              }
              for (const cwd of observedCwds) {
                assert.strictEqual(fs.existsSync(cwd), false);
              }
              assert.strictEqual(
                sha256Text(fs.readFileSync(targetFile, "utf8")),
                liveShaBefore
              );
              const text = formatMutationReport(report);
              assert.isTrue(
                Str.includes(`killed=${String(expectedKilled)}`)(text)
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const checkScript = path.join(dir, "check-mutant.mjs");
        fs.writeFileSync(
          checkScript,
          'import * as fs from "node:fs"; const s = fs.readFileSync("src/kernel.rs", "utf8"); if (s.includes("a == b") && s.includes("a < 100")) process.exit(0); fs.writeSync(3, JSON.stringify(["WontHold","eq"])+"\\n"); process.exit(1);\n',
          "utf8"
        );
        const realCli = yield* runBenchCli({
          argv: [
            "mutate",
            "--manifest",
            manifestPath,
            "--source-root",
            sourceRoot,
            "--check-cmd",
            process.execPath,
            "--check-arg",
            checkScript,
            "--timeout-ms",
            "10000",
          ],
        });
        assert.strictEqual(realCli.exitCode, 0, realCli.stderr);
        assert.isTrue(
          Str.includes("total=2 killed=2 survived=0")(realCli.stdout)
        );
        assert.strictEqual(
          sha256Text(fs.readFileSync(targetFile, "utf8")),
          liveShaBefore
        );
      })
    ),
  TIMEOUT
);
