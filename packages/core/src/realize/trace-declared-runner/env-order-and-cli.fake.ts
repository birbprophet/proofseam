import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { encodeTraceJson, parseStrictJson } from "@proofseam/core/contract";
import {
  formatDeclaredTraceMarkdown,
  formatDeclaredTraceText,
  MAX_DECLARED_STDERR_BYTES,
  runDeclaredTraceSuite,
} from "@proofseam/core/realize";
import { runCli } from "@proofseam/core/realize/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as Sc from "effect/Schema";
import * as S from "effect/String";

import {
  makeToml,
  PRODUCER_SCRIPT,
  readUtf8,
  SH_BIN,
  traceDeclaredRunnerOps,
  withTempDir,
} from "./fixtures.fake.ts";

const { writeFile } = traceDeclaredRunnerOps;

export const registerEnvOrderAndCliTests = () => {
  it.live(
    "declared trace runner passes argv literally, shares identical env, and is order-independent",
    () =>
      withTempDir((dir) =>
        E.gen(function* () {
          const script = writeFile(dir, "producer.sh", PRODUCER_SCRIPT);
          const metaArg = "$(echo injected); exit 99 'quoted'";
          const refOut = path.join(dir, "ref-meta.json");
          const candOut = path.join(dir, "cand-meta.json");
          const envToml = makeToml({
            reference: [SH_BIN, script, "echo-env-arg", metaArg, refOut],
            candidate: [SH_BIN, script, "echo-env-arg", metaArg, candOut],
          });
          const envRes = yield* runDeclaredTraceSuite({
            source: envToml,
            configPath: "proofseam.toml",
            cwd: dir,
          });
          assert.isTrue(envRes.ok);
          const refMeta = parseStrictJson(readUtf8(refOut));
          const candMeta = parseStrictJson(readUtf8(candOut));
          assert.isTrue(R.isSuccess(refMeta) && R.isSuccess(candMeta));
          if (R.isSuccess(refMeta) && R.isSuccess(candMeta)) {
            assert.deepStrictEqual(refMeta.success, candMeta.success);
            const obs = yield* Sc.decodeUnknownEffect(
              Sc.Struct({
                arg: Sc.String,
                name: Sc.String,
                maxTicks: Sc.String,
                rowsMin: Sc.String,
                rowsMax: Sc.String,
              })
            )(refMeta.success);
            assert.strictEqual(obs.arg, metaArg);
            assert.strictEqual(obs.name, "sample");
            assert.strictEqual(obs.maxTicks, "3");
            assert.strictEqual(obs.rowsMin, "3");
            assert.strictEqual(obs.rowsMax, "3");
          }

          const cases = [
            makeToml({
              reference: [SH_BIN, script, "ok"],
              candidate: [SH_BIN, script, "ok"],
            }),
            makeToml({
              reference: [SH_BIN, script, "ok"],
              candidate: [SH_BIN, script, "mutate", "1:x"],
            }),
            makeToml({
              reference: [SH_BIN, script, "nonzero-after-complete"],
              candidate: [
                SH_BIN,
                script,
                "stderr-overflow",
                String(MAX_DECLARED_STDERR_BYTES),
              ],
            }),
          ];
          const parsedCases = yield* exhaustive({
            axes: { source: cases },
            prop: ({ source }) =>
              E.gen(function* () {
                const [r0, r1, r2] = yield* E.all(
                  [
                    runDeclaredTraceSuite({
                      source,
                      configPath: "proofseam.toml",
                      cwd: dir,
                      order: "parallel",
                    }),
                    runDeclaredTraceSuite({
                      source,
                      configPath: "proofseam.toml",
                      cwd: dir,
                      order: "ref-first",
                    }),
                    runDeclaredTraceSuite({
                      source,
                      configPath: "proofseam.toml",
                      cwd: dir,
                      order: "candidate-first",
                    }),
                  ],
                  { concurrency: 2 }
                );
                if (S.includes("nonzero-after-complete")(source))
                  assert.strictEqual(
                    r0.comparisons[0]?.refusal?.side,
                    "reference"
                  );
                const normalize = (r: typeof r0) =>
                  A.map(r.comparisons, (x) => ({
                    name: x.name,
                    verdict: x.verdict,
                    firstDifference: x.firstDifference,
                    coverage: x.coverage,
                    tolerances: x.tolerances,
                    plantedFaults: x.plantedFaults,
                    counts: x.counts,
                    refusalCode: x.refusal?.code ?? null,
                    refusalSide: x.refusal?.side ?? null,
                    refusalField: x.refusal?.field ?? null,
                  }));
                assert.deepStrictEqual(normalize(r1), normalize(r0));
                assert.deepStrictEqual(normalize(r2), normalize(r0));
              }),
          });
          assert.strictEqual(parsedCases._tag, "Passed");
        })
      )
  );

  it.live(
    "trace-diff CLI handles --config, --name, formats, errors, and preserves legacy flags",
    () =>
      withTempDir((dir) =>
        E.gen(function* () {
          const script = writeFile(dir, "producer.sh", PRODUCER_SCRIPT);
          const multiToml =
            makeToml({
              name: "passing_one",
              reference: [SH_BIN, script, "ok"],
              candidate: [SH_BIN, script, "ok"],
            }) +
            "\n" +
            makeToml({
              name: "failing_one",
              reference: [SH_BIN, script, "ok"],
              candidate: [SH_BIN, script, "stderr-only"],
            });
          writeFile(dir, "proofseam.toml", multiToml);
          writeFile(dir, "empty.toml", "");

          const [allRes, oneRes, textRes] = yield* E.all(
            [
              runCli([
                "trace-diff",
                "--cwd",
                dir,
                "--config",
                "proofseam.toml",
                "--json",
              ]),
              runCli([
                "trace-diff",
                "--cwd",
                dir,
                "--config",
                "proofseam.toml",
                "--name",
                "passing_one",
                "--json",
              ]),
              runCli([
                "trace-diff",
                "--cwd",
                dir,
                "--config",
                "proofseam.toml",
              ]),
            ],
            { concurrency: 2 }
          );
          assert.strictEqual(allRes.exitCode, 1);
          const parsedAllRes = parseStrictJson(allRes.output);
          assert.isTrue(R.isSuccess(parsedAllRes));
          if (R.isSuccess(parsedAllRes)) {
            const parsedAll = yield* Sc.decodeUnknownEffect(
              Sc.Struct({
                ok: Sc.Boolean,
                comparisons: Sc.Array(Sc.Struct({ name: Sc.String })),
              })
            )(parsedAllRes.success);
            assert.isFalse(parsedAll.ok);
            assert.strictEqual(parsedAll.comparisons.length, 2);
          }

          assert.strictEqual(oneRes.exitCode, 0);
          assert.isTrue(oneRes.declaredTraceDiff?.ok === true);

          assert.strictEqual(textRes.exitCode, 1);
          assert.include(textRes.output, "passing_one equivalent");
          assert.include(textRes.output, "failing_one refused");
          assert.include(textRes.output, "not read as trace");

          assert.isDefined(oneRes.declaredTraceDiff);
          assert.include(
            formatDeclaredTraceText(oneRes.declaredTraceDiff),
            "passing_one equivalent"
          );
          assert.include(
            formatDeclaredTraceMarkdown(oneRes.declaredTraceDiff),
            "PASS"
          );
          const firstComparison = oneRes.declaredTraceDiff.comparisons[0];
          assert.isDefined(firstComparison);
          const mdEscaped = formatDeclaredTraceMarkdown({
            ...oneRes.declaredTraceDiff,
            config: "a|b\nc.toml",
            comparisons: [
              {
                ...firstComparison,
                name: "n|1\nline",
                refusal: {
                  code: "producer",
                  reason: "err|pipe\r\nnext",
                  message: "err|pipe\r\nnext",
                },
              },
            ],
          });
          assert.include(mdEscaped, "`a\\|b c.toml`");
          assert.include(mdEscaped, "`n\\|1 line`");
          assert.include(mdEscaped, "`err\\|pipe next`");
          const tableLines = A.filter(S.split(mdEscaped, "\n"), (l) =>
            S.startsWith("|")(l)
          );
          assert.lengthOf(tableLines, 3);

          const usageCases: ReadonlyArray<ReadonlyArray<string>> = [
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "proofseam.toml",
              "--name",
              "missing",
            ],
            ["trace-diff", "--cwd", dir, "--config", "empty.toml"],
            ["trace-diff", "--cwd", dir, "--name", "passing_one"],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "proofseam.toml",
              "--json",
              "--markdown",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--ref-cmd",
              "a",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--port-cmd",
              "a",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--ref-trace",
              "a",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--port-trace",
              "a",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--tolerance",
              "exact",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--float32",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--min-ticks",
              "1",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--max-ticks",
              "1",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--seed",
              "1",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--timeout-ms",
              "1",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--audit-timeout-ms",
              "1000",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--require-state-revisit",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--seam",
              "s",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--out-receipt",
              "r",
            ],
            [
              "trace-diff",
              "--cwd",
              dir,
              "--config",
              "missing.toml",
              "--out-vector",
              "v",
            ],
          ];
          const usageCheck = yield* exhaustive({
            axes: { args: usageCases },
            prop: ({ args }) =>
              E.gen(function* () {
                const res = yield* E.result(runCli(args));
                assert.isTrue(R.isFailure(res), A.join(args, " "));
                if (R.isFailure(res)) {
                  assert.strictEqual(
                    res.failure.code,
                    "usage",
                    A.join(args, " ")
                  );
                  if (
                    A.contains(args, "--name") &&
                    !A.contains(args, "--config")
                  )
                    assert.include(
                      res.failure.message,
                      "--name requires --config"
                    );
                }
              }),
          });
          assert.strictEqual(usageCheck._tag, "Passed");

          const traceLine =
            encodeTraceJson({ tick: 0, state: { v: 1 } }) + "\n";
          writeFile(dir, "ref.jsonl", traceLine);
          writeFile(dir, "port.jsonl", traceLine);
          const legacyRes = yield* runCli([
            "trace-diff",
            "--cwd",
            dir,
            "--ref-trace",
            "ref.jsonl",
            "--port-trace",
            "port.jsonl",
            "--json",
          ]);
          assert.strictEqual(legacyRes.exitCode, 0);
          assert.strictEqual(legacyRes.traceDiff?.verdict, "equivalent");
        })
      )
  );
};
