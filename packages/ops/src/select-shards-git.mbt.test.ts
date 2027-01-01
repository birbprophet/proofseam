import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { runPushAndNonDiffCases } from "./select-shards-git/push-cases.fake.ts";
import {
  BREAKS,
  decodeMatrix,
  execFileAsync,
  FIXTURE_TSCONFIG,
  readPath,
  readSelectShardsSources,
  SCRIPT,
  SCRIPT_FILES,
  UNLOADABLE_SOURCES,
  WITNESS,
} from "./select-shards-git/shared.fake.ts";

it.live(
  "selects suites from committed helper edits in full and blobless sparse clones",
  () =>
    Effect.gen(function* () {
      const suite = (name: string): string => `${WITNESS}/${name}.mbt.test.ts`;
      const sources = {
        "tsconfig.json": FIXTURE_TSCONFIG,
        "docs/a.md": "a",
        "docs/b.md": "b",
        ...readSelectShardsSources(),
        [suite("wide")]: "export {};",
        [suite("deep")]: 'import { a } from "./direct.ts";',
        [suite("alias")]: 'import "@proofseam/core/witness/aliased";',
        [`${WITNESS}/direct.ts`]: 'export * from "./second.ts";',
        [`${WITNESS}/second.ts`]: 'import "./cycle.ts"; export const a = 1;',
        [`${WITNESS}/cycle.ts`]: 'import "./second.ts"; import "./plain.js";',
        [`${WITNESS}/plain.js`]:
          'const of = 12; const n = of / [await import("./hidden.js")].length / 2;',
        [`${WITNESS}/hidden.js`]: "export {};",
        [`${WITNESS}/plain.ts`]: "export {};",
        [`${WITNESS}/plain.js?raw`]: 'module.exports = require("./far.js");',
        [`${WITNESS}/far.js`]: "export {};",
        [`${WITNESS}/deep.js`]: "export {};",
        [`${WITNESS}/actual.js`]: 'require("./deep.js");',
        [`${WITNESS}/linked.ts`]: "export {};",
        [`${WITNESS}/opaque`]: 'module.exports = require("./hidden.js");',
        [`${WITNESS}/aliased.ts`]: "export {};",
        "specs.json": JSON.stringify({
          mbt: {
            [suite("wide")]: {
              covers: ["docs/a.md"],
              breaks: Arr.take(BREAKS, 3),
            },
            [suite("deep")]: {
              covers: [suite("deep")],
              breaks: Arr.map(Arr.take(BREAKS, 2), (edit) => ({
                ...edit,
                file: suite("deep"),
              })),
            },
            [suite("alias")]: { covers: [suite("alias")] },
          },
        }),
      };
      const unscoped = (slots: string) => ({ scoped: false, slots, total: 3 });
      const cases = [
        [`${WITNESS}/direct.ts`, " ", unscoped("1 2 3"), undefined, true],
        [`${WITNESS}/second.ts`, " ", unscoped("1 2 3"), undefined, true],
        [`${WITNESS}/cycle.ts`, " ", unscoped("1 2 3"), undefined, true],
        [`${WITNESS}/aliased.ts`, " ", unscoped("1 2 3"), undefined, true],
        [`${WITNESS}/cycle.ts`, 'import "./missing.ts";', unscoped("1 2 3")],
        ...Arr.map(
          UNLOADABLE_SOURCES,
          (source) =>
            [`${WITNESS}/cycle.ts`, source, unscoped("1 2 3")] as const
        ),
        [`${WITNESS}/plain.js`, " ", unscoped("1 2 3"), undefined, true],
        [`${WITNESS}/hidden.js`, " ", unscoped("1 2 3"), undefined, true],
        [`${WITNESS}/plain.js`, undefined, unscoped("1 2 3")],
        [`${WITNESS}/plain.ts`, undefined, unscoped("1 2 3")],
        [
          `${WITNESS}/plain.js`,
          'const helper = require("./opaque");',
          unscoped("1 2 3"),
        ],
        [
          `${WITNESS}/far.js`,
          " ",
          unscoped("1 2 3"),
          'require("./plain.js?raw");',
        ],
        [
          `${WITNESS}/deep.js`,
          " ",
          unscoped("1 2 3"),
          'require("./linked.js");',
        ],
        [`${WITNESS}/hidden.js`, undefined, unscoped("1 2 3")],
        [
          `${WITNESS}/plain.js`,
          "export interface Bad { value: number }",
          unscoped("1 2 3"),
        ],
        ["docs/a.md", " ", { scoped: true, slots: "1", total: 1 }],
        ["docs/b.md", " ", undefined],
      ] as const;
      const verdict = yield* exhaustive({
        axes: { blobless: [false, true] },
        prop: ({ blobless }) =>
          Effect.scoped(
            Effect.gen(function* () {
              const root = yield* Effect.acquireRelease(
                Effect.sync(() =>
                  fs.mkdtempSync(path.join(os.tmpdir(), "select-imports-mbt-"))
                ),
                (dir) =>
                  Effect.sync(() =>
                    fs.rmSync(dir, { recursive: true, force: true })
                  )
              );
              const env = {
                PATH: readPath,
                HOME: root,
                GIT_CONFIG_GLOBAL: "/dev/null",
                GIT_CONFIG_NOSYSTEM: "1",
                GIT_AUTHOR_NAME: "t",
                GIT_AUTHOR_EMAIL: "t@example.com",
                GIT_COMMITTER_NAME: "t",
                GIT_COMMITTER_EMAIL: "t@example.com",
              };
              const git = (
                cwd: string,
                ...args: ReadonlyArray<string>
              ): Effect.Effect<string> =>
                Effect.map(
                  Effect.promise(() =>
                    execFileAsync("git", [...args], {
                      cwd,
                      env,
                      encoding: "utf8",
                    })
                  ),
                  ({ stdout }) => Str.trim(stdout)
                );
              const origin = path.join(root, "origin");
              fs.mkdirSync(origin);
              yield* git(origin, "init", "-q", "-b", "main");
              yield* git(origin, "config", "uploadpack.allowFilter", "true");
              for (const [file, source] of R.toEntries(sources)) {
                fs.mkdirSync(path.join(origin, path.dirname(file)), {
                  recursive: true,
                });
                fs.writeFileSync(path.join(origin, file), source);
              }
              fs.symlinkSync(
                "actual.js",
                path.join(origin, `${WITNESS}/linked.js`)
              );
              yield* git(origin, "add", "-A");
              yield* git(origin, "commit", "-q", "-m", "base");
              const select = (input: {
                readonly cwd: string;
                readonly label: string;
                readonly from: string;
              }) =>
                Effect.map(
                  Effect.promise(() =>
                    execFileAsync(process.execPath, [SCRIPT], {
                      cwd: input.cwd,
                      env: {
                        ...env,
                        EVENT_NAME: "pull_request",
                        BASE: input.from,
                        GIT_NO_LAZY_FETCH: "1",
                      },
                      encoding: "utf8",
                    })
                  ),
                  ({ stdout, stderr }) => {
                    const matrix = /^matrix=(.*)$/mu.exec(stdout)?.[1] ?? "";
                    const formal = Arr.filter(
                      decodeMatrix(matrix),
                      (entry) => entry.formal
                    );
                    assert.isAtMost(formal.length, 1, input.label);
                    return {
                      fallback: Str.includes("selecting every shard")(stderr),
                      formal: Arr.map(formal, (entry) => ({
                        scoped: entry.formal_scoped,
                        slots: entry.formal_slots,
                        total: entry.formal_total,
                      }))[0],
                    };
                  }
                );
              const selected = Arr.filter(
                Arr.map(cases, (entry, index) => ({ entry, index })),
                ({ index }) => !blobless || index === 1 || index === 5
              );
              yield* Effect.forEach(
                selected,
                ({ entry: [file, extra, formal, setup, mismatch], index }) =>
                  Effect.gen(function* () {
                    const work = path.join(root, `work-${String(index)}`);
                    fs.cpSync(origin, work, {
                      recursive: true,
                      verbatimSymlinks: true,
                    });
                    if (setup !== undefined) {
                      fs.appendFileSync(
                        path.join(work, `${WITNESS}/aliased.ts`),
                        `\n${setup}\n`
                      );
                      yield* git(work, "commit", "-q", "-a", "-m", "setup");
                    }
                    const from = yield* git(work, "rev-parse", "HEAD");
                    if (extra === undefined) fs.rmSync(path.join(work, file));
                    else
                      fs.appendFileSync(path.join(work, file), `\n${extra}\n`);
                    yield* git(work, "commit", "-q", "-a", "-m", "edit");
                    const clone = path.join(root, `clone-${String(index)}`);
                    if (blobless) {
                      yield* git(
                        root,
                        "clone",
                        "-q",
                        "--filter=blob:none",
                        "--no-checkout",
                        `file://${work}`,
                        clone
                      );
                      yield* git(
                        clone,
                        "sparse-checkout",
                        "set",
                        "--no-cone",
                        "specs.json",
                        ...SCRIPT_FILES
                      );
                      yield* git(clone, "checkout", "-q", "main");
                      assert.isFalse(
                        fs.existsSync(path.join(clone, "tsconfig.json"))
                      );
                    }
                    assert.deepStrictEqual(
                      yield* select({
                        cwd: blobless ? clone : work,
                        label: file,
                        from,
                      }),
                      {
                        fallback:
                          formal?.slots === "1 2 3" && mismatch !== true,
                        formal,
                      },
                      file
                    );
                  }),
                { concurrency: 4, discard: true }
              );
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  { timeout: 60_000 }
);

it.live(
  "scopes ancestor-verified push diffs and fails closed on every unsafe push or non-diff event",
  () => runPushAndNonDiffCases(),
  { timeout: 60_000 }
);
