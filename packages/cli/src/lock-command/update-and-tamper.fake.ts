import * as fs from "node:fs";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { makeContractLockManifest, runCli } from "../index.ts";
import {
  EXTRA,
  EXTRA_YAML,
  inRepo,
  LOCK,
  lockCommandOps,
  lockOf,
  lockText,
  TAMPERS,
  usageError,
} from "./fixtures.fake.ts";

const { gate, lock, put, tamper } = lockCommandOps;

export const registerUpdateAndTamperTests = (): void => {
  it.effect(
    "update adds workflows, scripts, and first pins without touching other entries",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x256_0004,
          runs: 40,
          gen: (t) => ({
            workflow: t.int(0, 1) === 1,
            script: t.pick([undefined, "test", "lint", "absent"] as const),
            legacy: t.int(0, 1) === 1,
            foreign: t.pick(["none", "unseen", "holds", "fails"] as const),
            text: t.int(0, 1) === 1,
          }),
          prop: ({ workflow, script, legacy, foreign, text }) =>
            inRepo((root) =>
              Effect.gen(function* () {
                const label = JSON.stringify({ workflow, script, foreign });
                assert.isTrue((yield* lock(root)).ok);
                const created = lockOf(root);
                const entry = {
                  id: "custom",
                  category: "security",
                  oracleDigest: created.manifestDigest,
                  sourcePath: "package.json",
                  minAssertions: 1,
                  description: "Custom.",
                } as const;
                const edited = makeContractLockManifest({
                  workflows: Arr.map(
                    created.workflows,
                    ({ pins, ...rule }) => ({
                      ...rule,
                      ...(legacy || pins === undefined ? {} : { pins }),
                    })
                  ),
                  invariants: foreign === "none" ? [] : [entry],
                });
                assert.isTrue(Result.isSuccess(edited));
                if (Result.isFailure(edited)) return;
                put(root, LOCK, JSON.stringify(edited.success));
                put(root, EXTRA, EXTRA_YAML);
                const seen = path.join(root, "observed.json");
                fs.writeFileSync(
                  seen,
                  JSON.stringify([
                    {
                      id: "custom",
                      oracleDigest: entry.oracleDigest,
                      assertions: 1,
                      passed: foreign === "holds",
                    },
                  ])
                );
                const observed =
                  foreign === "holds" || foreign === "fails"
                    ? ["--observed", seen]
                    : [];
                const args = [
                  "--update",
                  ...(workflow ? [EXTRA] : []),
                  ...(script === undefined ? [] : ["--script", script]),
                  ...observed,
                ];
                const before = lockText(root);
                const expected =
                  script !== "absent" &&
                  foreign !== "fails" &&
                  foreign !== "unseen";
                if (text) {
                  const plain = yield* runCli(["lock", ...args, "--cwd", root]);
                  assert.strictEqual(plain.exitCode, expected ? 0 : 2, label);
                  assert.include(
                    plain.output,
                    expected ? "lock: updated" : "lock: did not update"
                  );
                } else {
                  const report = yield* lock(root, ...args);
                  assert.strictEqual(report.ok, expected, label);
                  assert.strictEqual(
                    Arr.some(
                      report.refusals,
                      Str.includes("[locked-invariant-missing]")
                    ),
                    foreign === "unseen" && script !== "absent",
                    label
                  );
                }
                if (!expected) {
                  assert.strictEqual(lockText(root), before, label);
                  return;
                }
                const after = lockOf(root);
                assert.deepStrictEqual(
                  after.workflows[0],
                  created.workflows[0]
                );
                assert.deepStrictEqual(
                  Arr.map(after.workflows, (w) => w.id),
                  workflow ? ["ci", "extra"] : ["ci"]
                );
                assert.deepStrictEqual(
                  Arr.map(after.invariants, (i) => i.id),
                  [
                    ...(foreign === "none" ? [] : ["custom"]),
                    ...(script === undefined ? [] : [`script:${script}`]),
                  ]
                );
                const checked = yield* lock(root, "--check", ...observed);
                assert.isTrue(checked.ok, label);
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.effect(
    "a generated lock is accepted by its own check and by the gate, and every tampering is refused until replaced",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { name: TAMPERS, scripts: [true, false] },
          prop: ({ name, scripts }) =>
            inRepo((root) =>
              Effect.gen(function* () {
                const label = JSON.stringify({ name, scripts });
                const created = yield* lock(
                  root,
                  ...(scripts ? ["--script", "test"] : [])
                );
                assert.isTrue(created.ok, label);
                assert.deepStrictEqual([...created.workflows], ["ci"]);
                assert.deepStrictEqual(
                  [...created.invariants],
                  scripts ? ["script:test"] : []
                );
                const manifest = lockOf(root);
                assert.strictEqual(
                  created.manifestDigest,
                  manifest.manifestDigest
                );
                assert.isTrue((yield* lock(root, "--check")).ok, label);
                assert.strictEqual(yield* gate(root), scripts ? 2 : 0, label);

                tamper(root, name);
                const onScript = Str.endsWith("script")(Str.toLowerCase(name));
                const touchesScript = onScript && name !== "actionScript";
                const holds = name === "none" || (touchesScript && !scripts);
                const checked = yield* lock(root, "--check");
                assert.strictEqual(checked.ok, holds, label);
                const before = lockText(root);
                const updated = yield* lock(root, "--update");
                assert.strictEqual(updated.ok, holds, label);
                assert.strictEqual(lockText(root), before, label);

                const id = touchesScript && scripts ? "script:test" : "ci";
                const replaced = yield* lock(root, "--update", "--replace", id);
                const refused =
                  name === "ignored" ||
                  name === "skipped" ||
                  (name === "droppedScript" && scripts);
                assert.strictEqual(replaced.ok, !refused, label);
                assert.strictEqual(
                  (yield* lock(root, "--check")).ok,
                  !refused || holds,
                  label
                );
                if (refused) assert.strictEqual(lockText(root), before, label);
                const base = path.join(root, "base.json");
                fs.writeFileSync(base, before);
                const weaker = yield* lock(
                  root,
                  "--check",
                  "--base-manifest",
                  base
                );
                assert.strictEqual(weaker.ok, holds, label);
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.effect(
    "replacing a workflow or script keeps every other invariant, even one with the same id",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            id: ["ci", "other"] as const,
            replace: ["ci", "script:test"] as const,
            observed: ["absent", "holds", "fails"] as const,
            changed: [true, false],
          },
          prop: ({ id, replace, observed, changed }) =>
            inRepo((root) =>
              Effect.gen(function* () {
                const label = JSON.stringify({
                  id,
                  replace,
                  observed,
                  changed,
                });
                assert.isTrue((yield* lock(root, "--script", "test")).ok);
                const created = lockOf(root);
                const entry = {
                  id,
                  category: "security",
                  oracleDigest: created.manifestDigest,
                  sourcePath: "package.json",
                  minAssertions: 1,
                  description: "Custom.",
                } as const;
                const collided = makeContractLockManifest({
                  workflows: created.workflows,
                  invariants: [...created.invariants, entry],
                });
                assert.isTrue(Result.isSuccess(collided));
                if (Result.isFailure(collided)) return;
                put(root, LOCK, JSON.stringify(collided.success));
                const before = lockText(root);
                const seen = path.join(root, "observed.json");
                fs.writeFileSync(
                  seen,
                  JSON.stringify([
                    {
                      id,
                      oracleDigest: entry.oracleDigest,
                      assertions: 1,
                      passed: observed === "holds",
                    },
                  ])
                );
                if (changed)
                  tamper(root, replace === "ci" ? "condition" : "script");
                const report = yield* lock(
                  root,
                  "--update",
                  "--replace",
                  replace,
                  ...(observed === "absent" ? [] : ["--observed", seen])
                );
                assert.strictEqual(report.ok, observed === "holds", label);
                if (!report.ok) {
                  assert.strictEqual(lockText(root), before, label);
                  return;
                }
                const after = lockOf(root);
                assert.deepStrictEqual(
                  Arr.filter(after.invariants, (i) => i.id === id),
                  [entry],
                  label
                );
                assert.strictEqual(
                  after.manifestDigest === collided.success.manifestDigest,
                  !changed,
                  label
                );
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        yield* inRepo((root) =>
          Effect.gen(function* () {
            assert.isTrue((yield* lock(root, "--script", "test")).ok);
            const { workflows, invariants } = lockOf(root);
            const clash = makeContractLockManifest({
              workflows: Arr.map(workflows, (w) => ({
                ...w,
                id: "script:test",
              })),
              invariants,
            });
            assert.isTrue(Result.isSuccess(clash));
            if (Result.isFailure(clash)) return;
            put(root, LOCK, JSON.stringify(clash.success));
            const before = lockText(root);
            assert.strictEqual(
              yield* usageError([
                "--update",
                "--replace",
                "script:test",
                "--cwd",
                root,
              ]),
              "usage"
            );
            assert.strictEqual(lockText(root), before);
          })
        );
      }).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );
};
