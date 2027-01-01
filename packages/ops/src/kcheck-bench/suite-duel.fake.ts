import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  type ActiveProfiler,
  type DuelOptions,
  type DuelRole,
  type DuelRunnerDeps,
  runBenchCli,
  runDuel,
} from "../kcheck-bench.ts";
import { kcheckBenchTestOps, sha256Text, TIMEOUT } from "./shared.fake.ts";

const { makeExecutable, withTempDir } = kcheckBenchTestOps;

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
