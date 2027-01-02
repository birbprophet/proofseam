import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  BREAKS,
  decodeMatrix,
  execFileAsync,
  FIXTURE_TSCONFIG,
  readPath,
  SCRIPT,
  WITNESS,
} from "./shared.fake.ts";

export const runPushAndNonDiffCases = () =>
  Effect.scoped(
    Effect.gen(function* () {
      const suite = (name: string): string => `${WITNESS}/${name}.mbt.test.ts`;
      const root = yield* Effect.acquireRelease(
        Effect.sync(() =>
          fs.mkdtempSync(path.join(os.tmpdir(), "select-push-mbt-"))
        ),
        (dir) =>
          Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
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
      const repo = path.join(root, "repo");
      fs.mkdirSync(repo);
      yield* git(repo, "init", "-q", "-b", "main");
      yield* git(repo, "config", "uploadpack.allowFilter", "true");
      const initialFiles = {
        "tsconfig.json": FIXTURE_TSCONFIG,
        "docs/a.md": "a\n",
        "docs/b.md": "b\n",
        [suite("wide")]: 'import "./h.js";\n',
        [`${WITNESS}/h.js`]: "export {};\n",
        [`${WITNESS}/h.ts`]: "export {};\n",
        [suite("deep")]: "export {};\n",
        [suite("alias")]: "export {};\n",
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
      for (const [file, source] of R.toEntries(initialFiles)) {
        fs.mkdirSync(path.join(repo, path.dirname(file)), {
          recursive: true,
        });
        fs.writeFileSync(path.join(repo, file), source);
      }
      yield* git(repo, "add", "-A");
      yield* git(repo, "commit", "-q", "-m", "base");
      const [c0 = "", c0Tree = ""] = Str.split("\n")(
        yield* git(repo, "rev-parse", "HEAD", "HEAD^{tree}")
      );

      yield* git(repo, "checkout", "-q", "-b", "diverged");
      fs.appendFileSync(path.join(repo, "docs/b.md"), "diverged\n");
      yield* git(repo, "commit", "-q", "-a", "-m", "diverged");
      const diverged = yield* git(repo, "rev-parse", "HEAD");

      yield* git(repo, "checkout", "-q", "main");
      fs.appendFileSync(path.join(repo, "docs/a.md"), "edit1\n");
      yield* git(repo, "commit", "-q", "-a", "-m", "edit1");
      const c1 = yield* git(repo, "rev-parse", "HEAD");

      fs.appendFileSync(path.join(repo, "docs/b.md"), "edit2\n");
      yield* git(repo, "commit", "-q", "-a", "-m", "edit2");
      const c2 = yield* git(repo, "rev-parse", "HEAD");

      const helper = `${WITNESS}/h.js`;
      const sparse = path.join(root, "sparse");
      const deleted = path.join(root, "deleted");
      const renamed = path.join(root, "renamed");
      const rollbackRepo = path.join(root, "rollback");
      const failFileRepo = path.join(root, "fail-file");
      const sidecarRepo = path.join(root, "sidecar");
      yield* Effect.all(
        [
          Effect.gen(function* () {
            yield* git(
              root,
              "clone",
              "-q",
              "--filter=blob:none",
              "--no-checkout",
              `file://${repo}`,
              sparse
            );
            yield* git(
              sparse,
              "sparse-checkout",
              "set",
              "--no-cone",
              "specs.json"
            );
            yield* git(sparse, "checkout", "-q", "main");
          }),
          Effect.gen(function* () {
            fs.cpSync(repo, deleted, { recursive: true });
            yield* git(deleted, "rm", helper);
            yield* git(deleted, "commit", "-q", "-m", "remove one resolution");
          }),
          Effect.gen(function* () {
            fs.cpSync(repo, renamed, { recursive: true });
            yield* git(renamed, "mv", helper, `${WITNESS}/moved.js`);
            yield* git(renamed, "commit", "-q", "-m", "remove one resolution");
          }),
          Effect.gen(function* () {
            fs.cpSync(repo, rollbackRepo, { recursive: true });
            yield* git(rollbackRepo, "checkout", "-q", c0);
          }),
          Effect.gen(function* () {
            fs.cpSync(repo, failFileRepo, { recursive: true });
            fs.mkdirSync(path.join(failFileRepo, "scripts"), {
              recursive: true,
            });
            fs.writeFileSync(
              path.join(failFileRepo, "scripts/unknown.ts"),
              "export const x = 1;\n"
            );
            yield* git(failFileRepo, "add", "-A");
            yield* git(failFileRepo, "commit", "-q", "-m", "unknown");
          }),
          Effect.gen(function* () {
            fs.cpSync(repo, sidecarRepo, { recursive: true });
            fs.writeFileSync(
              path.join(sidecarRepo, "docs/extra.spec.json"),
              "{}"
            );
            yield* git(sidecarRepo, "add", "-A");
            yield* git(sidecarRepo, "commit", "-q", "-m", "sidecar");
          }),
        ],
        { concurrency: 4, discard: true }
      );

      const runSelect = (input: {
        readonly cwd: string;
        readonly event: string;
        readonly base: string;
        readonly ref?: string;
      }) =>
        Effect.map(
          Effect.promise(() =>
            execFileAsync(process.execPath, [SCRIPT], {
              cwd: input.cwd,
              env: {
                ...env,
                EVENT_NAME: input.event,
                GITHUB_REF: input.ref ?? "refs/heads/topic",
                BASE: input.base,
                GIT_NO_LAZY_FETCH: "1",
              },
              encoding: "utf8",
            })
          ),
          ({ stdout, stderr }) => {
            const matrix = decodeMatrix(
              /^matrix=(.*)$/mu.exec(stdout)?.[1] ?? "[]"
            );
            const formal = Arr.filter(matrix, (entry) => entry.formal);
            return {
              stderr,
              ref: input.ref,
              result: {
                formal: Arr.map(formal, (entry) => ({
                  scoped: entry.formal_scoped,
                  slots: entry.formal_slots,
                  total: entry.formal_total,
                }))[0],
                lean: Arr.some(matrix, (entry) => entry.lean),
                core: Arr.some(matrix, (entry) => entry.core_mbt),
                dogfood: Arr.some(matrix, (entry) => entry.dogfood),
                packages: /^packages=(.*)$/mu.exec(stdout)?.[1] === "true",
                rust: /^rust=(.*)$/mu.exec(stdout)?.[1] === "true",
              },
            };
          }
        );

      const scopedWide = {
        formal: { scoped: true, slots: "1", total: 1 },
        lean: false,
        core: false,
        dogfood: false,
        packages: false,
        rust: false,
      };
      const scopedNone = {
        formal: undefined,
        lean: false,
        core: false,
        dogfood: false,
        packages: false,
        rust: false,
      };
      const fullFallback = {
        formal: { scoped: false, slots: "1 2 3", total: 3 },
        lean: true,
        core: true,
        dogfood: true,
        packages: true,
        rust: true,
      };

      const cases = [
        {
          label: "deleted helper with surviving resolution",
          cwd: deleted,
          event: "pull_request",
          base: c2,
          want: fullFallback,
        },
        {
          label: "renamed helper with surviving resolution",
          cwd: renamed,
          event: "pull_request",
          base: c2,
          want: fullFallback,
        },
        {
          label: "main push with valid ancestor",
          cwd: repo,
          event: "push",
          ref: "refs/heads/main",
          base: c0,
          want: fullFallback,
        },
        {
          label: "push ancestor c0..c2 full clone",
          cwd: repo,
          event: "push",
          base: c0,
          want: scopedWide,
        },
        {
          label: "push ancestor c0..c2 uppercase hex",
          cwd: repo,
          event: "push",
          base: Str.toUpperCase(c0),
          want: scopedWide,
        },
        {
          label: "push ancestor c1..c2 docs-only",
          cwd: repo,
          event: "push",
          base: c1,
          want: scopedNone,
        },
        {
          label: "push ancestor c0..c2 blobless sparse clone",
          cwd: sparse,
          event: "push",
          base: c0,
          want: scopedWide,
        },
        {
          label: "pull_request diverged base still diffs from merge-base",
          cwd: repo,
          event: "pull_request",
          base: diverged,
          want: scopedWide,
        },
        {
          label: "push diverged base (force-push) fails closed",
          cwd: repo,
          event: "push",
          base: diverged,
          want: fullFallback,
        },
        {
          label: "push descendant base (force-push rollback) fails closed",
          cwd: rollbackRepo,
          event: "push",
          base: c1,
          want: fullFallback,
        },
        {
          label: "push zero SHA fails closed",
          cwd: repo,
          event: "push",
          base: Str.repeat("0", 40),
          want: fullFallback,
        },
        {
          label: "push missing base fails closed",
          cwd: repo,
          event: "push",
          base: "",
          want: fullFallback,
        },
        {
          label: "push short hex base fails closed",
          cwd: repo,
          event: "push",
          base: Str.slice(0, 12)(c0),
          want: fullFallback,
        },
        {
          label: "push nonexistent 40-hex base fails closed",
          cwd: repo,
          event: "push",
          base: Str.repeat("a", 40),
          want: fullFallback,
        },
        {
          label: "push tree SHA fails closed",
          cwd: repo,
          event: "push",
          base: c0Tree,
          want: fullFallback,
        },
        {
          label: "push empty diff (BASE === HEAD) fails closed",
          cwd: repo,
          event: "push",
          base: c2,
          want: fullFallback,
        },
        {
          label: "schedule fails closed even with valid ancestor base",
          cwd: repo,
          event: "schedule",
          base: c0,
          want: fullFallback,
        },
        {
          label: "workflow_dispatch fails closed even with valid ancestor base",
          cwd: repo,
          event: "workflow_dispatch",
          base: c0,
          want: fullFallback,
        },
        {
          label: "push with unrecognized file fails closed",
          cwd: failFileRepo,
          event: "push",
          base: c2,
          want: fullFallback,
        },
        {
          label: "push with sidecar spec.json fails closed",
          cwd: sidecarRepo,
          event: "push",
          base: c2,
          want: fullFallback,
        },
      ] as const;

      const outcomes = yield* Effect.forEach(cases, runSelect, {
        concurrency: 4,
      });
      const verdict = yield* exhaustive({
        axes: { index: Arr.range(0, cases.length - 1) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const entry = cases[index];
            const outcome = outcomes[index];
            assert.isDefined(entry);
            assert.isDefined(outcome);
            assert.include(outcome.stderr, "formal ");
            if (outcome.ref === "refs/heads/main")
              assert.include(outcome.stderr, "main push");
            assert.deepStrictEqual(outcome.result, entry.want, entry.label);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
  );
