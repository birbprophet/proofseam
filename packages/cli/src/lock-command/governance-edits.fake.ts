import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { makeContractLockManifest } from "../index.ts";
import {
  CI,
  GOV_AGENTS,
  inRepo,
  LOCK,
  lockCommandOps,
  lockOf,
  lockText,
  usageError,
} from "./fixtures.fake.ts";

const { lock, put, tamper } = lockCommandOps;

export const registerGovernanceEditTests = (): void => {
  it.effect(
    "lock creates governance-only manifest without .github/workflows and rejects oversized pretty-printed output",
    () =>
      Effect.acquireUseRelease(
        Effect.sync(() =>
          fs.realpathSync(
            fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-lock-govonly-"))
          )
        ),
        (root) =>
          Effect.gen(function* () {
            put(root, GOV_AGENTS, "# Only governance\n");
            assert.strictEqual(yield* usageError(["--cwd", root]), "io");
            assert.isFalse(fs.existsSync(path.join(root, LOCK)));

            const created = yield* lock(root, "--governance", GOV_AGENTS);
            assert.isTrue(created.ok, JSON.stringify(created.refusals));
            assert.deepStrictEqual(created.workflows, []);
            assert.deepStrictEqual(created.governanceFiles, [GOV_AGENTS]);
            assert.isTrue((yield* lock(root, "--check")).ok);

            const bigRoot = fs.realpathSync(
              fs.mkdtempSync(
                path.join(os.tmpdir(), "proofseam-lock-oversized-")
              )
            );
            try {
              const jobCount = 120;
              const stepsPerJob = 160;
              const yamlParts = [
                "name: big",
                "on: [push]",
                "permissions: { contents: read }",
                "concurrency: { group: big, cancel-in-progress: true }",
                "jobs:",
              ];
              for (let j = 0; j < jobCount; j += 1) {
                yamlParts.push(
                  `  j${String(j)}:`,
                  "    runs-on: ubuntu-latest",
                  "    permissions: { contents: read }",
                  "    steps:"
                );
                for (let s = 0; s < stepsPerJob; s += 1) {
                  yamlParts.push(
                    `      - name: s${String(s)}`,
                    `        run: echo ${String(j)}_${String(s)}`
                  );
                }
              }
              put(bigRoot, CI, `${Arr.join(yamlParts, "\n")}\n`);
              const bigResult = yield* lock(bigRoot);
              assert.isFalse(bigResult.ok);
              assert.include(
                Arr.join(bigResult.refusals, "\n"),
                "maximum size"
              );
              assert.isFalse(fs.existsSync(path.join(bigRoot, LOCK)));
            } finally {
              fs.rmSync(bigRoot, { recursive: true, force: true });
            }
          }),
        (root) =>
          Effect.sync(() => fs.rmSync(root, { recursive: true, force: true }))
      ).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.effect(
    "governance edits preserve every unrelated workflow and invariant",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            pinned: [true, false],
            edit: [
              "add",
              "replace",
              "mixed",
              "pin",
              "multiple",
              "missing",
              "linked",
              "large",
              "duplicate",
              "unknown",
              "drift",
            ] as const,
          },
          prop: ({ pinned, edit }) =>
            inRepo((root) =>
              Effect.gen(function* () {
                const security = "SECURITY.md";
                const ready = ".github/workflows/ready.yml";
                put(
                  root,
                  ready,
                  "name: ready\non: [push, pull_request]\npermissions: { contents: read }\njobs:\n  ready:\n    runs-on: ubuntu-latest\n    steps:\n      - run: npm test\n"
                );
                if (edit === "multiple")
                  fs.copyFileSync(path.join(root, ready), path.join(root, CI));
                put(root, security, "old");
                put(root, GOV_AGENTS, "stable");
                const created = yield* lock(
                  root,
                  "--script",
                  "test",
                  "--governance",
                  GOV_AGENTS,
                  ...(edit === "add" ? [] : ["--governance", security])
                );
                assert.isTrue(created.ok, JSON.stringify(created));
                const initial = lockOf(root);
                const custom = {
                  id: "custom",
                  category: "security",
                  oracleDigest: initial.manifestDigest,
                  sourcePath: "package.json",
                  minAssertions: 1,
                  description: "Custom.",
                } as const;
                const before = yield* Effect.fromResult(
                  makeContractLockManifest({
                    ...initial,
                    workflows: Arr.map(initial.workflows, ({ pins, ...rule }) =>
                      !pinned && (rule.id === "ready" || edit === "multiple")
                        ? rule
                        : { ...rule, ...(pins === undefined ? {} : { pins }) }
                    ),
                    invariants: [...initial.invariants, custom],
                  })
                );
                const bytes = JSON.stringify(before);
                put(root, LOCK, bytes);
                put(
                  root,
                  "observed.json",
                  JSON.stringify([
                    {
                      id: custom.id,
                      oracleDigest: custom.oracleDigest,
                      assertions: 1,
                      passed: true,
                    },
                  ])
                );
                put(root, security, "new");
                const target = path.join(root, security);
                if (edit === "missing" || edit === "linked")
                  fs.unlinkSync(target);
                if (edit === "linked") fs.symlinkSync(GOV_AGENTS, target);
                if (edit === "large")
                  fs.truncateSync(target, C.MAX_GOVERNANCE_FILE_BYTES + 1);
                if (edit === "drift") put(root, GOV_AGENTS, "changed");
                if (edit === "mixed") tamper(root, "condition");
                const args = [
                  "--update",
                  ...(edit === "pin" ? [ready] : []),
                  "--observed",
                  path.join(root, "observed.json"),
                  ...(edit === "add"
                    ? ["--governance", security]
                    : [
                        "--replace",
                        edit === "unknown"
                          ? "governance:unknown"
                          : "governance:SECURITY.md",
                      ]),
                  ...(edit === "duplicate" ? ["--governance", security] : []),
                  ...(edit === "mixed" ? ["--replace", "ci"] : []),
                ];
                if (edit === "duplicate" || edit === "unknown")
                  assert.strictEqual(
                    yield* usageError([...args, "--cwd", root]),
                    "usage"
                  );
                else {
                  const report = yield* lock(root, ...args);
                  assert.strictEqual(
                    report.ok,
                    edit === "add" ||
                      edit === "replace" ||
                      edit === "mixed" ||
                      edit === "pin" ||
                      edit === "multiple",
                    JSON.stringify(report)
                  );
                  if (report.ok) {
                    const skipped = Arr.filter(
                      before.workflows,
                      (rule) => rule.pins === undefined && edit !== "pin"
                    );
                    assert.deepStrictEqual(
                      Arr.filter(
                        report.notes,
                        Str.startsWith("Skipped unpinned workflow")
                      ),
                      Arr.map(
                        skipped,
                        (rule) =>
                          `Skipped unpinned workflow ${rule.id}. Pass ${rule.path} to --update to add its first pins.`
                      )
                    );
                    const after = lockOf(root);
                    if (edit === "mixed")
                      assert.notDeepEqual(
                        after.workflows[0],
                        before.workflows[0]
                      );
                    const expected = yield* Effect.fromResult(
                      makeContractLockManifest({
                        ...before,
                        workflows: Arr.map(before.workflows, (rule, i) => {
                          if (edit === "pin" && rule.id === "ready")
                            return initial.workflows[i] ?? rule;
                          return edit === "mixed" && rule.id === "ci"
                            ? (after.workflows[i] ?? rule)
                            : rule;
                        }),
                        governanceFiles: [
                          ...Arr.filter(
                            before.governanceFiles ?? [],
                            (entry) => entry.path !== security
                          ),
                          {
                            path: security,
                            sha256: C.computeGovernanceSha256(
                              Buffer.from("new")
                            ),
                          },
                        ],
                      })
                    );
                    assert.deepStrictEqual(after, expected);
                    return;
                  }
                }
                assert.strictEqual(lockText(root), bytes);
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );
};
