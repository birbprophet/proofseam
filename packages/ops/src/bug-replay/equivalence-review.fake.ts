import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import {
  assignEvalSplits,
  type BugReplayEntry,
  DEFAULT_BUG_REPLAY_MANIFEST_PATH,
  parseBugReplayManifest,
  runBugReplayCli,
} from "../bug-replay.ts";
import {
  equivalenceSummary,
  parseMutationManifest,
  runBenchCli,
} from "../kcheck-bench.ts";
import { bugReplayOps, observedCheck, REPO_ROOT } from "./support.fake.ts";

const { withTempDir } = bugReplayOps;

const readUtf8 = (filePath: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(filePath));

export const testEquivalenceReview = () =>
  withTempDir("proofseam-equivalence-", (root) =>
    Effect.gen(function* () {
      const source = path.join(REPO_ROOT, DEFAULT_BUG_REPLAY_MANIFEST_PATH);
      const corpus = yield* Effect.fromResult(
        parseBugReplayManifest(readUtf8(source))
      );
      const rows = corpus.mutations;
      const reviewed = Arr.findFirst(
        rows,
        (row) => row.id === "pr590-fit-bvar-ignore-none"
      );
      if (Option.isNone(reviewed))
        return assert.fail("missing reviewed edit");
      const entry = reviewed.value;
      assert.strictEqual(entry.label, "equivalent-mutant");
      const reason = entry.reason ?? "";
      const review = entry.review ?? "";
      assert.isAtLeast(reason.length, 120);
      assert.include(review, "#issuecomment-8229022559");
      const file = path.join(root, "manifest.json");
      const args = [
        "--manifest",
        file,
        "--source-root",
        root,
        "--split",
        "all",
      ];
      for (const row of rows) {
        const target = path.join(root, row.file);
        fs.mkdirSync(path.dirname(target), { recursive: true });
        fs.copyFileSync(path.join(REPO_ROOT, row.file), target);
      }
      const patch = (fields: Partial<BugReplayEntry>) =>
        Arr.map(rows, (e) => (e.id === entry.id ? { ...e, ...fields } : e));
      for (const entries of [
        patch({ reason: "" }),
        patch({ reason: "   " }),
        patch({
          reason:
            "Val::NONE value.rs can_push_slot fits_ready new_app1 new_app2 new_app_fixed new_app_n",
        }),
        patch({ reason: Str.repeat(150)("x") }),
        patch({ review: "" }),
        patch({ review: review + "0" }),
        patch({ find: "other edit" }),
        patch({ id: "renamed" }),
        Arr.take(
          Arr.filter(rows, (e) => e.id !== entry.id),
          20
        ),
        Arr.map(rows, (e, i) =>
          i === 0 ? { ...e, label: entry.label, reason, review } : e
        ),
        Arr.map(rows, (e) =>
          e.id === entry.id
            ? { ...e, label: undefined, reason: undefined, review: undefined }
            : e
        ),
      ]) {
        const assignment = yield* Effect.fromResult(
          assignEvalSplits({
            ids: Arr.map(entries, (e) => e.id),
            seed: corpus.evalSeed,
          })
        );
        const mutations = Arr.map(entries, (e) => ({
          ...e,
          split: assignment.get(e.id),
        }));
        fs.writeFileSync(file, JSON.stringify({ ...corpus, mutations }));
        for (const compare of [true, false]) {
          const calls: Array<string> = [];
          const out = yield* runBugReplayCli({
            argv: [
              "replay",
              ...args,
              "--check-cmd",
              "check",
              ...(compare ? ["--compare-recorded"] : []),
            ],
            deps: {
              runCheck: ({ mutationId }) => {
                calls.push(mutationId);
                return observedCheck();
              },
            },
          });
          assert.strictEqual(out.exitCode, 1);
          assert.deepStrictEqual(calls, []);
        }
      }
      fs.writeFileSync(file, JSON.stringify(corpus));
      const byId = new Map(Arr.map(rows, (e) => [e.id, e] as const));
      const exported = yield* runBugReplayCli({
        argv: ["export-manifest", "--manifest", file, "--split", "all"],
      });
      assert.strictEqual(exported.exitCode, 0);
      const projected = yield* Effect.fromResult(
        parseMutationManifest(exported.stdout)
      );
      const exportedPath = path.join(root, "export.json");
      fs.writeFileSync(exportedPath, exported.stdout);
      assert.strictEqual(equivalenceSummary(projected.mutations).equivalent, 1);
      for (const json of [true, false]) {
        const flags = json ? ["--json"] : [];
        for (const caught of [true, false]) {
          for (const mode of ["ordinary", "compare", "exported"]) {
            const calls: Array<string> = [];
            const runCheck = ({
              mutationId,
            }: {
              readonly mutationId: string;
            }) => {
              calls.push(mutationId);
              return observedCheck(
                !caught && mutationId === entry.id
                  ? undefined
                  : byId.get(mutationId)
              );
            };
            const out =
              mode === "exported"
                ? yield* runBenchCli({
                    argv: [
                      "mutate",
                      "--manifest",
                      exportedPath,
                      "--source-root",
                      root,
                      "--check-cmd",
                      "check",
                      ...flags,
                    ],
                    deps: { mutate: { runCheck } },
                  })
                : yield* runBugReplayCli({
                    argv: [
                      "replay",
                      ...args,
                      "--check-cmd",
                      "check",
                      ...flags,
                      ...(mode === "compare" ? ["--compare-recorded"] : []),
                    ],
                    deps: { runCheck },
                  });
            assert.deepStrictEqual(calls, ["", ...Arr.map(rows, (e) => e.id)]);
            assert.strictEqual(out.exitCode, caught ? 1 : 0, out.stderr);
            assert.include(out.stdout, entry.id);
            assert.include(out.stdout, reason);
            assert.include(out.stdout, review);
            assert.include(
              out.stdout,
              json ? '"equivalent": 1' : "equivalent=1"
            );
            assert.include(out.stdout, json ? '"killed": 24' : "killed=24");
            assert.include(out.stdout, json ? '"survived": 0' : "survived=0");
          }
        }
        for (const argv of [
          ["summary", "--manifest", file],
          ["verify", ...args],
        ]) {
          const out = yield* runBugReplayCli({ argv: [...argv, ...flags] });
          assert.strictEqual(out.exitCode, 0, out.stderr);
          assert.include(out.stdout, json ? '"equivalent": 1' : "equivalent=1");
          assert.include(out.stdout, reason);
          assert.include(out.stdout, review);
        }
      }
    })
  );
