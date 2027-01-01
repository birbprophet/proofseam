import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { encodeTraceJson } from "@proofseam/core/contract";
import { runDeclaredTraceSuite } from "@proofseam/core/realize";
import { runCli } from "@proofseam/core/realize/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/String";

import {
  makeToml,
  PRODUCER_SCRIPT,
  REPO_ROOT,
  SH_BIN,
  traceDeclaredRunnerOps,
  withTempDir,
} from "./fixtures.fake.ts";

const { runFaultScenarios, writeFile } = traceDeclaredRunnerOps;

export const registerRunnerAndFaultTests = () => {
  it.live(
    "declared trace runner accepts valid producers and localizes single-field divergences",
    () =>
      withTempDir((dir) =>
        E.gen(function* () {
          const script = writeFile(dir, "producer.sh", PRODUCER_SCRIPT);
          const rangedSource = makeToml({
            reference: [SH_BIN, script, "ok-ranged"],
            candidate: [SH_BIN, script, "ok-ranged"],
            rows: "{ min = 1, max = 4 }",
          });
          const exampleDir = path.join(
            REPO_ROOT,
            "examples/declared-trace-diff"
          );
          const [okRes, exampleRes] = yield* E.all(
            [
              runDeclaredTraceSuite({
                source: rangedSource,
                configPath: "proofseam.toml",
                cwd: dir,
              }),
              runCli([
                "trace-diff",
                "--cwd",
                exampleDir,
                "--config",
                "proofseam.toml",
                "--json",
              ]),
            ],
            { concurrency: 2 }
          );
          assert.isTrue(okRes.ok);
          assert.deepStrictEqual(okRes.counts, {
            total: 1,
            equivalent: 1,
            diverged: 0,
            incomplete: 0,
            refused: 0,
          });
          const entry = okRes.comparisons[0];
          assert.isDefined(entry);
          assert.strictEqual(entry.verdict, "equivalent");
          assert.isNull(entry.firstDifference);
          assert.isNull(entry.refusal);
          assert.deepStrictEqual(entry.counts, { reference: 3, candidate: 3 });
          assert.strictEqual(entry.coverage.length, 1);
          assert.strictEqual(entry.coverage[0]?.name, "start");
          assert.strictEqual(entry.tolerances.length, 5);
          assert.strictEqual(entry.plantedFaults.length, 1);
          assert.strictEqual(entry.plantedFaults[0]?.name, "scale");
          assert.strictEqual(entry.plantedFaults[0]?.field, "x");

          assert.strictEqual(exampleRes.exitCode, 0, exampleRes.output);
          const exampleJson = exampleRes.declaredTraceDiff;
          assert.isDefined(exampleJson);
          assert.isTrue(exampleJson.ok);
          assert.strictEqual(
            exampleJson.comparisons[0]?.name,
            "accumulator_step"
          );
          assert.strictEqual(
            exampleJson.comparisons[0]?.plantedFaults[0]?.name,
            "ratio_jump"
          );

          const divergenceTicks = [0, 1, 2] as const;
          const divergenceFields = ["u", "i", "x", "q", "hit"] as const;
          const divergenceCases = A.flatMap(divergenceTicks, (tick) =>
            A.map(divergenceFields, (field) => ({ tick, field }))
          );
          const divergenceOutcomes = new Map(
            yield* E.forEach(
              divergenceCases,
              (c) =>
                E.gen(function* () {
                  const key = `${String(c.tick)}:${c.field}`;
                  const src = makeToml({
                    reference: [SH_BIN, script, "ok"],
                    candidate: [SH_BIN, script, "mutate", key],
                  });
                  const res = yield* runDeclaredTraceSuite({
                    source: src,
                    configPath: "proofseam.toml",
                    cwd: dir,
                  });
                  return [key, res] as const;
                }),
              { concurrency: 2 }
            )
          );
          const divergenceVerdict = yield* exhaustive({
            axes: { tick: divergenceTicks, field: divergenceFields },
            prop: ({ tick, field }) =>
              E.sync(() => {
                const key = `${String(tick)}:${field}`;
                const res = divergenceOutcomes.get(key);
                assert.isDefined(res, key);
                assert.isFalse(res.ok);
                const c = res.comparisons[0];
                assert.isDefined(c);
                if (tick === 0 && field === "hit") {
                  assert.strictEqual(res.counts.refused, 1);
                  assert.strictEqual(c.verdict, "refused");
                  assert.strictEqual(c.refusal?.code, "coverage");
                  assert.strictEqual(c.refusal?.side, "candidate");
                  assert.strictEqual(c.refusal?.field, "hit");
                } else {
                  assert.strictEqual(res.counts.diverged, 1);
                  assert.strictEqual(c.verdict, "diverged");
                  assert.isNotNull(c.firstDifference);
                  assert.strictEqual(c.firstDifference.tick, tick);
                  assert.isTrue(
                    c.firstDifference.fieldPath === `state.${field}` ||
                      S.startsWith(`state.${field}[`)(
                        c.firstDifference.fieldPath
                      )
                  );
                }
              }),
          });
          assert.strictEqual(
            divergenceVerdict._tag,
            "Passed",
            encodeTraceJson(divergenceVerdict)
          );
        })
      )
  );

  it.live(
    "declared trace runner refuses every framing, truncation, and UTF-8 fault",
    () =>
      withTempDir((dir) =>
        E.gen(function* () {
          const script = writeFile(dir, "producer.sh", PRODUCER_SCRIPT);
          yield* runFaultScenarios(dir, script, [
            { mode: "empty-output", code: "framing", ranged: false },
            { mode: "mid-row", code: "framing", ranged: false },
            { mode: "missing-newline", code: "framing", ranged: false },
            { mode: "missing-trailer", code: "framing", ranged: true },
            { mode: "wrong-trailer", code: "framing", ranged: true },
            { mode: "after-trailer-row", code: "framing", ranged: true },
            { mode: "after-trailer-blank", code: "framing", ranged: true },
            { mode: "after-trailer-garbage", code: "framing", ranged: true },
            { mode: "too-few-rows", code: "framing", ranged: false },
            { mode: "too-many-rows", code: "framing", ranged: false },
            { mode: "invalid-utf8", code: "output", ranged: false },
            { mode: "stderr-only", code: "framing", ranged: false },
          ]);
        })
      )
  );

  it.live(
    "declared trace runner refuses every exit, signal, timeout, overflow, and orphan fault",
    () =>
      withTempDir((dir) =>
        E.gen(function* () {
          const script = writeFile(dir, "producer.sh", PRODUCER_SCRIPT);
          yield* runFaultScenarios(dir, script, [
            { mode: "nonzero-after-complete", code: "producer", ranged: false },
            { mode: "killed-after-complete", code: "producer", ranged: false },
            { mode: "slow-timeout", code: "producer", ranged: false },
            { mode: "silent-timeout", code: "producer", ranged: false },
            { mode: "stdout-overflow", code: "producer", ranged: false },
            { mode: "stdout-infinite", code: "producer", ranged: false },
            { mode: "stderr-overflow", code: "producer", ranged: false },
            { mode: "orphan-with-stdout", code: "producer", ranged: false },
            { mode: "orphan-detached-stdio", code: "producer", ranged: false },
          ]);

          const longErr = makeToml({
            reference: [SH_BIN, script, "ok"],
            candidate: [SH_BIN, script, "stderr-long-ok"],
          });
          const waited = makeToml({
            reference: [SH_BIN, script, "ok"],
            candidate: [SH_BIN, script, "waited-child-ok"],
          });
          const [longRes, waitedRes] = yield* E.all(
            [
              runDeclaredTraceSuite({
                source: longErr,
                configPath: "proofseam.toml",
                cwd: dir,
              }),
              runDeclaredTraceSuite({
                source: waited,
                configPath: "proofseam.toml",
                cwd: dir,
              }),
            ],
            { concurrency: 2 }
          );
          assert.isTrue(longRes.ok);
          const longC = longRes.comparisons[0];
          assert.isDefined(longC);
          assert.isTrue(longC.stderr?.truncated?.candidate === true);
          assert.include(longC.stderr?.candidate ?? "", "ERR_HEAD:");
          assert.include(longC.stderr?.candidate ?? "", ":ERR_TAIL");
          assert.isBelow((longC.stderr?.candidate ?? "").length, 2500);
          assert.isTrue(waitedRes.ok);
        })
      )
  );
};
