import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  assignEvalSplits,
  type BugReplayExecutionReport,
  DEFAULT_BUG_REPLAY_MANIFEST_PATH,
  matchesReplayIds,
  matchesScoredOutcomes,
  parseBugReplayManifest,
  runBugReplay,
  runBugReplayCli,
} from "../bug-replay.ts";
import { parseMutationManifest, runBenchCli } from "../kcheck-bench.ts";
import {
  bugReplayOps,
  equivalentIds,
  makeSampleManifest,
  observedCheck,
  REPO_ROOT,
} from "./support.fake.ts";

const { withTempDir } = bugReplayOps;

const readUtf8 = (filePath: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(filePath));

export const testReplayIsolationAndLadder = () =>
  withTempDir("proofseam-bug-replay-test-", (dir) =>
    Effect.gen(function* () {
      const sample = makeSampleManifest();
      const manifestPath = path.join(dir, "manifest.json");
      const exportedPath = path.join(dir, "exported.json");
      const srcDir = path.join(dir, "src");
      fs.mkdirSync(srcDir, { recursive: true });
      fs.writeFileSync(manifestPath, JSON.stringify(sample, null, 2), "utf8");
      for (const entry of sample.mutations) {
        fs.writeFileSync(
          path.join(dir, entry.file),
          `HEADER\n${entry.find}\nFOOTER\n`,
          "utf8"
        );
      }

      const summaryCli = yield* runBugReplayCli({
        argv: ["summary", "--manifest", manifestPath, "--json"],
      });
      assert.strictEqual(summaryCli.exitCode, 0);
      assert.strictEqual(
        Str.includes('"evalCount": 1')(summaryCli.stdout),
        true
      );
      assert.strictEqual(Str.includes("holdout")(summaryCli.stdout), false);

      const verifyCli = yield* runBugReplayCli({
        argv: [
          "verify",
          "--manifest",
          manifestPath,
          "--source-root",
          dir,
          "--split",
          "all",
        ],
      });
      assert.strictEqual(verifyCli.exitCode, 0);

      const exportCli = yield* runBugReplayCli({
        argv: [
          "export-manifest",
          "--manifest",
          manifestPath,
          "--split",
          "dev",
          "--out",
          exportedPath,
        ],
      });
      assert.strictEqual(exportCli.exitCode, 0);
      const exportedRaw = readUtf8(exportedPath);
      assert.strictEqual(
        Result.isSuccess(parseMutationManifest(exportedRaw)),
        true
      );

      const link = path.join(dir, "export-link");
      fs.symlinkSync(exportedPath, link);
      const refused = yield* runBugReplayCli({
        argv: [
          "export-manifest",
          "--manifest",
          manifestPath,
          "--split",
          "all",
          "--out",
          link,
        ],
      });
      assert.strictEqual(refused.exitCode, 1);
      assert.strictEqual(readUtf8(exportedPath), exportedRaw);
      fs.unlinkSync(link);
      const first = sample.mutations[0];
      const firstPath = path.join(dir, first.file);
      const bytes = fs.readFileSync(firstPath);
      fs.writeFileSync(firstPath, Buffer.concat([bytes, Buffer.from([255])]));
      const invalid = yield* runBugReplayCli({
        argv: ["verify", "--manifest", manifestPath, "--source-root", dir],
      });
      assert.strictEqual(invalid.exitCode, 1);
      fs.writeFileSync(firstPath, bytes);
      const badCli = yield* runBugReplayCli({ argv: ["unknown"] });
      assert.strictEqual(badCli.exitCode, 2);

      const killed = yield* Effect.result(
        runBugReplay({
          options: {
            mode: "replay",
            manifestPath,
            sourceRoot: dir,
            split: "all",
            checkCmd: "check",
            checkArgs: [],
            timeoutMs: 5000,
            json: true,
          },
          deps: {
            runCheck: ({ mutationId }) =>
              observedCheck(
                Arr.findFirst(
                  sample.mutations,
                  (e) => e.id === mutationId
                ).pipe(Option.getOrUndefined)
              ),
          },
        })
      );
      assert.isTrue(Result.isSuccess(killed));
      if (Result.isFailure(killed)) return;
      const killedReport: BugReplayExecutionReport = killed.success;
      assert.strictEqual(killedReport.ok, true);
      assert.strictEqual(killedReport.replay.killed, 5);
      assert.isTrue(killedReport.replay.sourceUnchanged);
      assert.strictEqual(killedReport.byLadder.WontCompile.killed, 1);
      assert.strictEqual(killedReport.byLadder.WontLint.killed, 1);
      assert.strictEqual(killedReport.byLadder.WontHold.killed, 3);

      const survivorCli = yield* runBugReplayCli({
        argv: [
          "replay",
          "--manifest",
          manifestPath,
          "--source-root",
          dir,
          "--split",
          "eval",
          "--check-cmd",
          "check",
        ],
        deps: {
          runCheck: () =>
            Result.succeed({ exitCode: 0, signal: null, timedOut: false }),
        },
      });
      assert.strictEqual(survivorCli.exitCode, 1);
      const argv = [
        "replay",
        "--manifest",
        manifestPath,
        "--source-root",
        dir,
        "--split",
        "all",
        "--check-cmd",
        "check",
        "--compare-recorded",
        "--json",
      ];
      const incomplete = yield* runBugReplayCli({ argv });
      assert.strictEqual(incomplete.exitCode, 1);
      assert.include(incomplete.stderr, "missing recorded outcome");
      const parsed = parseBugReplayManifest(
        fs.readFileSync(
          path.join(REPO_ROOT, DEFAULT_BUG_REPLAY_MANIFEST_PATH),
          "utf8"
        )
      );
      if (Result.isFailure(parsed)) return assert.fail(parsed.failure);
      const corpus = parsed.success;
      const rows = corpus.mutations;
      const unchanged = equivalentIds;
      const original = new Map(Arr.map(rows, (e) => [e.id, e] as const));
      const reduced = path.join(dir, "reduced");
      for (const e of rows) {
        const file = path.join(reduced, e.file);
        fs.mkdirSync(path.dirname(file), { recursive: true });
        fs.copyFileSync(path.join(REPO_ROOT, e.file), file);
      }
      const replayArgs = [
        "replay",
        "--manifest",
        manifestPath,
        "--source-root",
        reduced,
        "--check-cmd",
        "check",
        "--json",
        "--split",
      ];
      for (const entries of [
        Arr.map(rows, (e, i) => (i === 0 ? { ...e, id: "renamed626" } : e)),
        Arr.take(rows, 20),
        [
          ...rows,
          ...Arr.map(Arr.take(rows, 5), (e) => ({
            ...e,
            id: e.id + "-extra",
          })),
        ],
        [...rows, rows[0]],
        [...Arr.drop(rows, 1), rows[1] ?? rows[0]],
      ]) {
        assert.isFalse(
          matchesReplayIds({ rows: entries, expected: original })
        );
        const labels = assignEvalSplits({
          ids: Arr.map(entries, (e) => e.id),
          seed: corpus.evalSeed,
        });
        const mutations = Result.isSuccess(labels)
          ? Arr.map(entries, (e) => ({
              ...e,
              split: labels.success.get(e.id),
            }))
          : entries;
        const raw = JSON.stringify({ ...corpus, mutations });
        fs.writeFileSync(manifestPath, raw);
        assert.strictEqual(
          Result.isSuccess(parseBugReplayManifest(raw)),
          Result.isSuccess(labels)
        );
        let invoked = false;
        const invalidIds = yield* runBugReplayCli({
          argv: [...replayArgs, "all", "--compare-recorded"],
          deps: {
            runCheck: () => {
              invoked = true;
              return observedCheck();
            },
          },
        });
        assert.strictEqual(invalidIds.exitCode, 1);
        assert.isFalse(invoked);
      }
      fs.writeFileSync(manifestPath, JSON.stringify(corpus));
      const extra = rows[0].id;
      for (const survivors of [
        unchanged,
        [],
        Arr.drop(unchanged, 1),
        [...unchanged, extra],
        [...Arr.drop(unchanged, 1), extra],
      ]) {
        for (const compare of [true, false]) {
          const res = yield* runBugReplayCli({
            argv: [
              ...replayArgs,
              "all",
              ...(compare ? ["--compare-recorded"] : []),
            ],
            deps: {
              runCheck: ({ mutationId }) =>
                observedCheck(
                  survivors.includes(mutationId)
                    ? undefined
                    : original.get(mutationId)
                ),
            },
          });
          const rejected = !survivors.includes("pr590-fit-bvar-ignore-none");
          const misses = Arr.filter(
            survivors,
            (id) => !unchanged.includes(id)
          ).length;
          const expected = !rejected && misses === 0;
          assert.include(res.stdout, '"equivalent": 1');
          assert.strictEqual(res.exitCode, expected ? 0 : 1, res.stderr);
          assert.include(res.stdout, '"survived": ' + String(misses));
          assert.include(res.stdout, '"killed": ' + String(24 - misses));
          assert.include(
            res.stdout,
            '"mismatchedExpected": ' + String(misses + Number(rejected))
          );
          const changed = Arr.filter(
            rows,
            (e) => unchanged.includes(e.id) !== survivors.includes(e.id)
          );
          assert.deepStrictEqual(
            (yield* S.decodeEffect(
              S.fromJsonString(S.Struct({ changedOutcomes: S.Array(S.String) }))
            )(res.stdout)).changedOutcomes,
            Arr.map(changed, (e) => e.id)
          );
        }
      }
      for (const compare of [true, false]) {
        for (const caught of [23, 24]) {
          assert.strictEqual(
            matchesScoredOutcomes({
              replay: { killed: caught, total: 24 },
              changedOutcomes: [extra],
              compareRecorded: compare,
            }),
            !compare && caught === 24
          );
        }
      }
      const repaired = yield* runBugReplayCli({
        argv: [...replayArgs, "dev"],
        deps: {
          runCheck: ({ mutationId }) => observedCheck(original.get(mutationId)),
        },
      });
      assert.strictEqual(repaired.exitCode, 0, repaired.stderr);
      assert.include(repaired.stdout, '"killed": 20');

      const exported = yield* runBugReplayCli({
        argv: [
          "export-manifest",
          "--manifest",
          manifestPath,
          "--split",
          "dev",
          "--out",
          exportedPath,
        ],
      });
      assert.strictEqual(exported.exitCode, 0);
      const decoded = parseMutationManifest(
        readUtf8(exportedPath)
      );
      if (Result.isFailure(decoded)) return assert.fail(decoded.failure);
      assert.strictEqual(decoded.success.version, 2);
      assert.strictEqual(decoded.success.mutations.length, 20);
      for (const e of decoded.success.mutations) {
        assert.strictEqual(e.ladder, original.get(e.id)?.ladder);
        assert.strictEqual(e.oracle, original.get(e.id)?.oracle);
      }
      const benchArgs = [
        "mutate",
        "--manifest",
        exportedPath,
        "--source-root",
        reduced,
        "--check-cmd",
        "false",
      ];
      const failed = yield* runBenchCli({ argv: benchArgs });
      assert.strictEqual(failed.exitCode, 1);
      assert.include(failed.stderr, "baseline failed");
      assert.strictEqual(failed.stdout, "");
      for (const kind of ["valid", "stage", "oracle", "absent"]) {
        const bench = yield* runBenchCli({
          argv: benchArgs,
          deps: {
            mutate: {
              runCheck: ({ mutationId }) => {
                const e = original.get(mutationId);
                if (e === undefined) return observedCheck();
                if (kind === "absent")
                  return Result.succeed({
                    exitCode: 1,
                    signal: null,
                    timedOut: false,
                  });
                if (kind === "stage")
                  return observedCheck({
                    ...e,
                    ladder:
                      e.ladder === "WontHold" ? "WontCompile" : "WontHold",
                  });
                if (kind === "oracle")
                  return observedCheck({ ...e, oracle: "wrong" });
                return observedCheck(e);
              },
            },
          },
        });
        assert.strictEqual(
          bench.exitCode,
          kind === "valid" ? 0 : 1,
          bench.stderr
        );
        if (kind !== "valid") assert.strictEqual(bench.stdout, "");
      }
      for (const version of [1, 2]) {
        const stripped = Arr.map(
          decoded.success.mutations,
          ({ id, file, find, replace, expectedOutcome }) => ({
            id,
            file,
            find,
            replace,
            expectedOutcome,
          })
        );
        fs.writeFileSync(
          exportedPath,
          JSON.stringify({ version, mutations: stripped })
        );
        const refusedExport = yield* runBenchCli({ argv: benchArgs });
        assert.strictEqual(refusedExport.exitCode, 1);
        assert.include(refusedExport.stderr, "schema");
        assert.strictEqual(refusedExport.stdout, "");
      }
      const fifo = path.join(dir, "out.fifo");
      assert.strictEqual(spawnSync("mkfifo", [fifo]).status, 0);
      const reader = fs.openSync(
        fifo,
        fs.constants.O_RDONLY | fs.constants.O_NONBLOCK
      );
      try {
        const refusedPipe = yield* runBugReplayCli({
          argv: ["export-manifest", "--manifest", manifestPath, "--out", fifo],
        });
        assert.strictEqual(refusedPipe.exitCode, 1);
      } finally {
        fs.closeSync(reader);
      }
      const target = path.join(reduced, rows[0].file);
      fs.chmodSync(target, 0o644);
      const chmod = yield* runBugReplayCli({
        argv: [...replayArgs, "all"],
        deps: {
          runCheck: ({ mutationId }) => {
            if (mutationId !== "") fs.chmodSync(target, 0o600);
            return observedCheck(original.get(mutationId));
          },
        },
      });
      assert.strictEqual(chmod.exitCode, 1);
      assert.include(chmod.stderr, "source bytes changed");

      for (const entry of sample.mutations) {
        const live = fs.readFileSync(path.join(dir, entry.file), "utf8");
        assert.strictEqual(live, `HEADER\n${entry.find}\nFOOTER\n`);
      }
    })
  );
