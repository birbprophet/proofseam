import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  type BenchCommand,
  BenchCommandSchema,
  checkDuelSafetyPolicy,
  DEFAULT_CONCURRENCY,
  DEFAULT_JOBS,
  DEFAULT_MIN_AVAILABLE_MEM_MIB,
  DEFAULT_PAIRS,
  DEFAULT_TIMEOUT_MS,
  type DuelOptions,
  DuelOptionsSchema,
  LARGE_INPUT_BYTES_THRESHOLD,
  type MutateOptions,
  MutateOptionsSchema,
  parseBenchArgs,
  parseMemAvailableKib,
  PERF_EVENTS,
  type ProfilerKind,
  ProfilerKindSchema,
  rejectPathTraversal,
  resolvePathWithinRoot,
  validateDuelBinaries,
  validateSafeRelativePath,
} from "../kcheck-bench.ts";
import { kcheckBenchTestOps, TIMEOUT } from "./shared.fake.ts";

const { makeExecutable, withTempDir } = kcheckBenchTestOps;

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
