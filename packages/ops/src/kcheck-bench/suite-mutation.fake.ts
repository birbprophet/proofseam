import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  applyExactSingleMatch,
  type ExpectedOutcome,
  ExpectedOutcomeSchema,
  formatMutationReport,
  type MutateCheckRun,
  type MutateRunnerDeps,
  type MutationEntry,
  MutationEntrySchema,
  type MutationManifest,
  MutationManifestSchema,
  type MutationReplayReport,
  type MutationResult,
  parseMutationManifest,
  restoreExactSingleMatch,
  runBenchCli,
  runMutationReplay,
} from "../kcheck-bench.ts";
import {
  kcheckBenchTestOps,
  readUtf8,
  sha256Text,
  TIMEOUT,
} from "./shared.fake.ts";

const { withTempDir } = kcheckBenchTestOps;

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
        const liveShaBefore = sha256Text(readUtf8(targetFile));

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
                  const currentLive = readUtf8(targetFile);
                  assert.strictEqual(currentLive, originalText);
                  const mutatedCopy = readUtf8(
                    path.join(ctx.cwd, "src", "kernel.rs")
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
                assert.strictEqual(readUtf8(targetFile), originalText);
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
                sha256Text(readUtf8(targetFile)),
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
        assert.strictEqual(sha256Text(readUtf8(targetFile)), liveShaBefore);
      })
    ),
  TIMEOUT
);
