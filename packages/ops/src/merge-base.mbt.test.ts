import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { readAtBase } from "./merge-base.ts";
import {
  git,
  importCommits,
  place,
  withRoot,
} from "./specs-anchors-harness.fake.ts";

const TIMEOUT = 60_000;
const FILE = "lean/baseline.json";

const HEADS = ["branch", "rewritten", "pushed", "root"] as const;
const BEFORES = ["none", "old", "head", "zero", "option"] as const;

it.effect(
  "reads a file at the merge base, before a push, or at the parent, and fails when it cannot",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          head: HEADS,
          file: ["present", "absent"] as const,
          main: ["known", "unknown"] as const,
        },
        prop: ({ head, file, main }) =>
          Effect.acquireUseRelease(
            Effect.sync(() =>
              fs.realpathSync(
                fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-base-"))
              )
            ),
            (root) =>
              Effect.sync(() => {
                const run = (...args: ReadonlyArray<string>) =>
                  Str.trim(
                    execFileSync("git", args, { cwd: root, encoding: "utf8" })
                  );
                run("init", "-q", "-b", "main");
                fs.mkdirSync(path.join(root, "lean"));
                const commit = (text: string) => {
                  const target = file === "present" ? FILE : "lean/other.json";
                  fs.writeFileSync(path.join(root, target), text);
                  run("add", "-A");
                  run(
                    "-c",
                    "user.name=t",
                    "-c",
                    "user.email=t@example.com",
                    "commit",
                    "-qm",
                    text
                  );
                  return run("rev-parse", "HEAD");
                };
                const point = (sha: string) => {
                  if (main === "known")
                    run("update-ref", "refs/remotes/origin/main", sha);
                };
                const old = commit("old");
                if (head === "root") point(old);
                else {
                  const base = commit("base");
                  point(base);
                  const last = commit("last");
                  if (head === "pushed") point(last);
                  if (head === "rewritten") {
                    run("checkout", "-q", "--detach", old);
                    commit("other main");
                    point(run("rev-parse", "HEAD"));
                    run("checkout", "-q", "--detach", last);
                  }
                }
                for (const before of BEFORES) {
                  const result = readAtBase({
                    root,
                    file: FILE,
                    before: {
                      none: undefined,
                      old,
                      head: run("rev-parse", "HEAD"),
                      zero: Str.repeat(40)("0"),
                      option: "--independent",
                    }[before],
                  });
                  const pushed = {
                    none: "base",
                    old: "old",
                    head: "base",
                    zero: undefined,
                    option: undefined,
                  }[before];
                  const base = {
                    branch: "base",
                    rewritten: "old",
                    pushed,
                    root: undefined,
                  }[head];
                  const label = JSON.stringify({ head, before, file, main });
                  if (main === "unknown" || base === undefined) {
                    assert.isTrue(Result.isFailure(result), label);
                    continue;
                  }
                  assert.isTrue(Result.isSuccess(result), label);
                  if (Result.isSuccess(result))
                    assert.strictEqual(
                      result.success,
                      file === "present" ? base : undefined,
                      label
                    );
                }
              }),
            (root) =>
              Effect.sync(() =>
                fs.rmSync(root, { recursive: true, force: true })
              )
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "fails when the merge base lists a file whose contents are gone",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { lost: ["none", "blob", "tree"] as const },
        prop: ({ lost }) =>
          Effect.acquireUseRelease(
            Effect.sync(() =>
              fs.realpathSync(
                fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-base-"))
              )
            ),
            (root) =>
              Effect.sync(() => {
                const run = (...args: ReadonlyArray<string>) =>
                  Str.trim(
                    execFileSync("git", args, { cwd: root, encoding: "utf8" })
                  );
                run("init", "-q", "-b", "main");
                const commit = (text: string) => {
                  fs.mkdirSync(path.join(root, "lean"), { recursive: true });
                  fs.writeFileSync(path.join(root, FILE), text);
                  run("add", "-A");
                  run(
                    "-c",
                    "user.name=t",
                    "-c",
                    "user.email=t@example.com",
                    "commit",
                    "-qm",
                    text
                  );
                };
                commit("base");
                run("update-ref", "refs/remotes/origin/main", "HEAD");
                const objects = {
                  blob: run("rev-parse", `HEAD:${FILE}`),
                  tree: run("rev-parse", "HEAD:lean"),
                };
                commit("last");
                if (lost !== "none") {
                  const sha = objects[lost];
                  fs.rmSync(
                    path.join(
                      root,
                      ".git/objects",
                      Str.slice(0, 2)(sha),
                      Str.slice(2)(sha)
                    )
                  );
                }
                const result = readAtBase({
                  root,
                  before: undefined,
                  file: FILE,
                });
                assert.strictEqual(Result.isSuccess(result), lost === "none");
              }),
            (root) =>
              Effect.sync(() =>
                fs.rmSync(root, { recursive: true, force: true })
              )
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "requires a readable main and full shared history before admitting a first file",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          history: [
            "both absent",
            "added",
            "pushed",
            "lost tree",
            "unrelated",
            "shallow",
          ] as const,
        },
        prop: ({ history }) =>
          withRoot((root) => {
            const sha = importCommits({
              root,
              commits: {
                bare: {},
                branch: { parent: "bare", specs: "head" },
                main: { parent: "bare", specs: "main" },
                other: { specs: "other" },
              },
            });
            const main = {
              "both absent": "bare",
              added: "main",
              pushed: "branch",
              "lost tree": "main",
              unrelated: "other",
              shallow: "bare",
            }[history];
            place({ root, head: sha("branch"), main: sha(main) });
            if (history === "lost tree") {
              const tree = Str.trim(
                git({ root, args: ["rev-parse", "origin/main^{tree}"] })
              );
              fs.unlinkSync(
                path.join(
                  root,
                  ".git/objects",
                  Str.slice(0, 2)(tree),
                  Str.slice(2)(tree)
                )
              );
            }
            if (history === "shallow")
              fs.writeFileSync(
                path.join(root, ".git/shallow"),
                `${sha("bare")}\n`
              );
            const result = readAtBase({
              root,
              before: undefined,
              file: "specs.json",
            });
            assert.strictEqual(
              Result.isSuccess(result),
              history === "both absent",
              history
            );
            if (Result.isSuccess(result)) assert.isUndefined(result.success);
            else if (history === "added" || history === "pushed")
              assert.include(result.failure, "Update the branch from main");
            else if (history === "lost tree")
              assert.include(
                result.failure,
                "cannot list specs.json at origin/main"
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
