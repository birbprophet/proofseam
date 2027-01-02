import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { runCli } from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { readAtBase } from "../merge-base.ts";
import { git, inTempRoot, write } from "../specs-anchors-harness.fake.ts";
import {
  enforceLock,
  lockResult,
  parseLockArgs,
  writeLock,
} from "../workflow-lock.ts";
import { LOCK_PATH, LOCK_SOURCES, observeLock } from "../workflow-observer.ts";
import { EDITS } from "./edits.fake.ts";
import {
  contractLockSelfOps,
  MANIFEST,
  read,
  readFileUtf8,
  REAL,
  remake,
  ROOT,
  settled,
  TIMEOUT,
} from "./shared.fake.ts";

const { mutate } = contractLockSelfOps;

const eachWorkflow = (edit: Partial<C.WorkflowContractRule>) =>
  remake({
    workflows: Arr.map(MANIFEST.workflows, (w) => ({ ...w, ...edit })),
  });
const LOOSER = {
  none: MANIFEST,
  invariant: remake({ invariants: Arr.drop(MANIFEST.invariants, 1) }),
  invariants: remake({ invariants: [] }),
  permission: eachWorkflow({ maxPermissions: { contents: "write" } }),
  tag: undefined,
} as const;

it.effect(
  "enforces the files on disk against their own lock and the merge-base lock",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          manifest: Rec.keys(LOOSER),
          base: ["absent", "same", "corrupt"] as const,
          edit: ["timeout", "swallowed", "weakScript"] as const,
          rewrite: ["none", "default", "replace"] as const,
        },
        prop: ({ manifest, base, edit, rewrite }) =>
          Effect.acquireUseRelease(
            Effect.sync(() =>
              fs.realpathSync(
                fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-lock-"))
              )
            ),
            (root) =>
              Effect.gen(function* () {
                const raw = mutate(REAL, edit);
                assert.isDefined(raw);
                const put = (file: string, text: string) => {
                  const target = path.join(root, file);
                  fs.mkdirSync(path.dirname(target), { recursive: true });
                  fs.writeFileSync(target, text);
                };
                const chosen = LOOSER[manifest];
                put(
                  LOCK_PATH,
                  JSON.stringify(chosen ?? { ...MANIFEST, invariants: [] })
                );
                for (const kind of [
                  "workflow",
                  "checks",
                  "scripts",
                  "tasks",
                ] as const)
                  put(LOCK_SOURCES[kind], raw[kind]);
                for (const entry of MANIFEST.governanceFiles ?? []) {
                  const target = path.join(root, entry.path);
                  fs.mkdirSync(path.dirname(target), { recursive: true });
                  fs.writeFileSync(
                    target,
                    fs.readFileSync(path.join(ROOT, entry.path))
                  );
                }
                if (rewrite !== "none")
                  yield* Effect.result(
                    writeLock({
                      root,
                      add: [],
                      replace:
                        rewrite === "replace" ? [...EDITS[edit].breaks] : [],
                    })
                  );
                const result = yield* Effect.result(
                  enforceLock({
                    root,
                    base: {
                      absent: undefined,
                      same: JSON.stringify(MANIFEST),
                      corrupt: "{}",
                    }[base],
                  })
                );
                const matches =
                  manifest !== "invariants" &&
                  edit !== "swallowed" &&
                  (edit === "timeout" || rewrite === "replace");
                const kept = manifest === "none" && edit === "timeout";
                const accepted =
                  chosen !== undefined &&
                  matches &&
                  { absent: true, same: kept, corrupt: false }[base];
                assert.strictEqual(
                  Result.isSuccess(result),
                  accepted,
                  JSON.stringify({ manifest, base, edit, rewrite })
                );
              }),
            (root) =>
              Effect.sync(() =>
                fs.rmSync(root, { recursive: true, force: true })
              )
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.effect(
  "only explicit governance replacements change the repository lock",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          pinned: [true, false],
          edit: [
            "cli",
            "replace",
            "both",
            "stale",
            "other",
            "missing",
            "linked",
            "large",
            "unknown",
            "typo",
            "partial",
            "duplicate",
          ] as const,
        },
        prop: ({ pinned, edit }) =>
          Effect.acquireUseRelease(
            Effect.sync(() =>
              fs.realpathSync(
                fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-governance-"))
              )
            ),
            (root) =>
              Effect.gen(function* () {
                const put = (file: string, text: string) => {
                  const target = path.join(root, file);
                  fs.mkdirSync(path.dirname(target), { recursive: true });
                  fs.writeFileSync(target, text);
                };
                for (const file of Rec.values(LOCK_SOURCES))
                  put(file, read(file));
                const before = settled(
                  C.makeContractLockManifest({
                    ...MANIFEST,
                    workflows: Arr.map(MANIFEST.workflows, (rule) =>
                      pinned
                        ? settled(
                            C.pinWorkflow({
                              rule,
                              source: { path: rule.path, yaml: REAL.workflow },
                            })
                          )
                        : rule
                    ),
                    governanceFiles: Arr.filter(
                      MANIFEST.governanceFiles ?? [],
                      (entry) =>
                        edit !== "replace" || entry.path === "SECURITY.md"
                    ),
                  })
                );
                for (const entry of before.governanceFiles ?? [])
                  put(entry.path, read(entry.path));
                const bytes = JSON.stringify(before);
                put(LOCK_PATH, bytes);
                const target = path.join(root, "SECURITY.md");
                if (edit === "other" || edit === "both")
                  put("AGENTS.md", "edited");
                if (edit !== "unknown" && edit !== "typo")
                  put("SECURITY.md", "updated");
                if (edit === "missing" || edit === "linked")
                  fs.unlinkSync(target);
                if (edit === "linked") fs.symlinkSync("AGENTS.md", target);
                if (edit === "large")
                  fs.truncateSync(target, C.MAX_GOVERNANCE_FILE_BYTES + 1);
                const id = "governance:SECURITY.md";
                const typo = "Governance:SECURITY.md";
                const readLock = () => readFileUtf8(path.join(root, LOCK_PATH));
                if (edit === "cli") {
                  put(
                    "observed.json",
                    JSON.stringify(
                      settled(observeLock({ manifest: before, raw: REAL }))
                    )
                  );
                  const result = yield* runCli([
                    "lock",
                    "--update",
                    "--replace",
                    id,
                    "--cwd",
                    root,
                    "--observed",
                    path.join(root, "observed.json"),
                  ]);
                  assert.strictEqual(result.exitCode, 0, result.output);
                } else {
                  const requested = edit === "typo" ? typo : id;
                  const args = settled(
                    parseLockArgs([
                      "--write",
                      ...(edit === "stale"
                        ? []
                        : [
                            "--replace",
                            edit === "unknown"
                              ? "governance:absent"
                              : requested,
                            ...(edit === "partial" ? [typo] : []),
                          ]),
                      ...(edit === "duplicate" ? [id] : []),
                      ...(edit === "both" ? ["governance:AGENTS.md"] : []),
                    ])
                  );
                  assert.isDefined(args);
                  const result = yield* Effect.result(
                    writeLock({ root, ...args })
                  );
                  assert.strictEqual(
                    Result.isSuccess(result),
                    edit === "replace" || edit === "both",
                    edit
                  );
                  if (Result.isFailure(result)) {
                    assert.strictEqual(readLock(), bytes);
                    if (edit === "typo" || edit === "partial")
                      assert.include(result.failure.message, typo);
                    if (edit === "stale" || edit === "other")
                      assert.include(
                        result.failure.message,
                        `vp run contract:lock --write --replace governance:${edit === "stale" ? "SECURITY.md" : "AGENTS.md"}`
                      );
                    return;
                  }
                }
                const after = settled(
                  C.decodeContractLockManifestJson(readLock())
                );
                const expected = settled(
                  C.makeContractLockManifest({
                    ...before,
                    governanceFiles: Arr.map(
                      before.governanceFiles ?? [],
                      (entry) => ({
                        ...entry,
                        sha256: C.computeGovernanceSha256(
                          fs.readFileSync(path.join(root, entry.path))
                        ),
                      })
                    ),
                  })
                );
                assert.notStrictEqual(
                  after.manifestDigest,
                  before.manifestDigest
                );
                assert.deepStrictEqual(after, expected);
              }),
            (root) =>
              Effect.sync(() =>
                fs.rmSync(root, { recursive: true, force: true })
              )
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.effect(
  "admits only first locks or real base comparisons across branch and push histories",
  () =>
    Effect.gen(function* () {
      const pins = MANIFEST.governanceFiles ?? [];
      const equal = remake({ governanceFiles: Arr.take(pins, 2) });
      const heads = {
        weaker: remake({ governanceFiles: Arr.take(pins, 1) }),
        equal,
        stronger: MANIFEST,
      };
      const verdict = yield* exhaustive({
        axes: {
          base: [false, true],
          main: [false, true],
          head: Rec.keys(heads),
          history: ["branch", "parent", "before"] as const,
        },
        prop: ({ base, main, head, history }) =>
          inTempRoot((root) =>
            Effect.gen(function* () {
              const run = (...args: ReadonlyArray<string>) =>
                Str.trim(git({ root, args }));
              run("init", "-q", "-b", "main");
              const put = (manifest: C.ContractLockManifest) =>
                write({
                  root,
                  file: LOCK_PATH,
                  text: JSON.stringify(manifest),
                });
              const commit = (
                name: string,
                manifest: C.ContractLockManifest | undefined
              ) => {
                if (manifest === undefined)
                  fs.rmSync(path.join(root, LOCK_PATH), { force: true });
                else put(manifest);
                run("add", "-A");
                run(
                  "-c",
                  "user.name=t",
                  "-c",
                  "user.email=t@example.com",
                  "commit",
                  "--allow-empty",
                  "-qm",
                  name
                );
                return run("rev-parse", "HEAD");
              };
              const old = commit("base", base ? equal : undefined);
              const chosen = heads[head];
              if (history === "branch") {
                const tip = commit("tip", main ? equal : undefined);
                run("update-ref", "refs/remotes/origin/main", tip);
                run("checkout", "-q", "--detach", old);
                commit("topic", chosen);
              } else {
                if (history === "before") commit("intermediate", MANIFEST);
                const tip = commit("push", main ? chosen : undefined);
                run("update-ref", "refs/remotes/origin/main", tip);
              }
              put(chosen);
              for (const file of Rec.values(LOCK_SOURCES))
                write({ root, file, text: read(file) });
              for (const entry of pins) {
                const target = path.join(root, entry.path);
                fs.mkdirSync(path.dirname(target), { recursive: true });
                fs.copyFileSync(path.join(ROOT, entry.path), target);
              }
              const comparison = readAtBase({
                root,
                file: LOCK_PATH,
                before: history === "before" ? old : undefined,
              });
              for (const matching of [false, true]) {
                const label = JSON.stringify({
                  base,
                  main,
                  head,
                  history,
                  matching,
                });
                const approved = {
                  base: equal.manifestDigest,
                  head: matching
                    ? chosen.manifestDigest
                    : C.sha256Digest("other"),
                };
                const previous = !base || head !== "weaker" || matching;
                const expected = previous && (base || !main);
                const result = yield* Effect.result(
                  Effect.gen(function* () {
                    const raw = yield* lockResult(comparison);
                    return yield* enforceLock({ root, base: raw, approved });
                  })
                );
                assert.strictEqual(Result.isSuccess(result), expected, label);
                if (Result.isSuccess(result))
                  assert.strictEqual(
                    result.success.relocked,
                    base && matching,
                    label
                  );
              }
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);
