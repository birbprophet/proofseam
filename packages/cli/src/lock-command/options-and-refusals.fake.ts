import * as fs from "node:fs";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { makeContractLockManifest, runCli } from "../index.ts";
import {
  ACTION,
  CI,
  FILES,
  inRepo,
  LOCK,
  lockCommandOps,
  lockOf,
  lockText,
  usageError,
} from "./fixtures.fake.ts";

const { gate, lock, put, tamper } = lockCommandOps;

const REFUSALS = {
  ignored: [
    "continue-on-error",
    Str.replace(
      "run: npm test",
      "run: npm test\n        continue-on-error: true"
    ),
  ],
  never: [
    "always false or nests too deeply",
    Str.replace("github.actor != 'bot'", "false"),
  ],
  noPermissions: [
    "missing explicit permissions",
    Str.replace("permissions: { contents: read }\n", ""),
  ],
  noJobs: ["defines no jobs", () => "name: ci\n"],
  invalid: ["line", () => "name: &a ci\n"],
  missingAction: ["no readable definition", Str.replace(ACTION, "absent")],
} as const satisfies Record<
  string,
  readonly [string, (yaml: string) => string]
>;

const GENUINE = {
  category: "workflow",
  sourcePath: "package.json",
  minAssertions: 1,
  description: "Package script test keeps its exact command.",
} as const;

const CUSTOM = {
  none: {},
  category: { category: "security" },
  description: { description: "Custom." },
  minAssertions: { minAssertions: 2 },
  sourcePath: { sourcePath: CI },
} as const;

export const registerOptionsAndRefusalTests = (): void => {
  it.effect(
    "lock never overwrites a lock by accident and rejects misused options",
    () =>
      inRepo((root) =>
        Effect.gen(function* () {
          const at = ["--cwd", root];
          assert.isTrue((yield* lock(root)).ok);
          const before = lockText(root);
          const usage = [
            at,
            ["--check", "--update", ...at],
            ["--check", CI, ...at],
            ["--check", "--script", "test", ...at],
            ["--check", "--replace", "ci", ...at],
            ["--check", "--allow-continue-on-error", ...at],
            ["--update", "--replace", "absent", ...at],
            ["--update", "--base-manifest", path.join(root, LOCK), ...at],
            [
              "--replace",
              "ci",
              "--manifest",
              path.join(root, "new.json"),
              ...at,
            ],
            [
              "--observed",
              LOCK,
              "--manifest",
              path.join(root, "new.json"),
              ...at,
            ],
            ["--script"],
            ["--force"],
          ];
          const verdict = yield* exhaustive({
            axes: { args: usage },
            prop: ({ args }) =>
              Effect.map(usageError(args), (code) =>
                assert.strictEqual(code, "usage", Arr.join(args, " "))
              ),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          assert.strictEqual(lockText(root), before);
          assert.isFalse(
            (yield* lock(root, "--check", "--observed", path.join(root, "no")))
              .ok
          );
          assert.isFalse(
            (yield* lock(
              root,
              "--check",
              "--base-manifest",
              path.join(root, "no")
            )).ok
          );
          const elsewhere = path.join(root, "linked.json");
          fs.symlinkSync(path.join(root, "target.json"), elsewhere);
          assert.strictEqual(
            yield* usageError(["--manifest", elsewhere, ...at]),
            "usage"
          );
          const linkedBase = path.join(root, "linked-base.json");
          fs.symlinkSync(path.join(root, LOCK), linkedBase);
          assert.isFalse(
            (yield* lock(root, "--check", "--base-manifest", linkedBase)).ok
          );
          fs.rmSync(path.join(root, LOCK));
          assert.isFalse((yield* lock(root, "--check")).ok);
          assert.strictEqual(yield* usageError(["--update", ...at]), "io");
          const help = yield* runCli(["lock", "--help"]);
          assert.include(help.output, "proofseam lock --check");
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.effect(
    "lock refuses workflows that its lock could not hold, and pins the rest with a note",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            name: Rec.keys(REFUSALS),
          },
          prop: ({ name }) =>
            inRepo((root) =>
              Effect.gen(function* () {
                const [reason, change] = REFUSALS[name];
                put(root, CI, change(FILES[CI]));
                const report = yield* lock(root);
                assert.isFalse(report.ok, name);
                assert.include(Arr.join(report.refusals, "\n"), reason, name);
                assert.isFalse(fs.existsSync(path.join(root, LOCK)), name);
                const allowed = yield* lock(root, "--allow-continue-on-error");
                assert.strictEqual(allowed.ok, name === "ignored", name);
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        yield* inRepo((root) =>
          Effect.gen(function* () {
            put(
              root,
              CI,
              Str.replace(
                "      - run: npm run lint\n",
                "      - uses: acme/tool@v1\n      - run: npm run lint || true\n"
              )(FILES[CI])
            );
            const { ok, notes } = yield* lock(root);
            assert.isTrue(ok);
            assert.strictEqual(notes.length, 2);
            assert.include(notes[0], "not pinned to a commit");
            assert.include(notes[1], "npm run lint || true");
            const [rule] = lockOf(root).workflows;
            assert.isFalse(rule?.requirePinnedActionShas);
          })
        );
      }).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.effect(
    "only an entry shaped like a generated script lock is observed or replaced as one",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            custom: Rec.keys(CUSTOM),
            action: ["update", "replace", "relock", "check"] as const,
            observed: [true, false],
          },
          prop: ({ custom, action, observed }) =>
            inRepo((root) =>
              Effect.gen(function* () {
                const label = JSON.stringify({ custom, action, observed });
                assert.isTrue((yield* lock(root)).ok, label);
                const { workflows, manifestDigest } = lockOf(root);
                const entry = {
                  id: "script:test",
                  oracleDigest: manifestDigest,
                  ...GENUINE,
                  ...CUSTOM[custom],
                };
                const made = makeContractLockManifest({
                  workflows,
                  invariants: [entry],
                });
                assert.isTrue(Result.isSuccess(made), label);
                if (Result.isFailure(made)) return;
                put(root, LOCK, JSON.stringify(made.success));
                const before = lockText(root);
                const seen = path.join(root, "observed.json");
                fs.writeFileSync(
                  seen,
                  JSON.stringify([
                    {
                      id: entry.id,
                      oracleDigest: entry.oracleDigest,
                      assertions: 2,
                      passed: true,
                    },
                  ])
                );
                const genuine = custom === "none";
                const args = [
                  action === "check" ? "--check" : "--update",
                  ...(action === "replace" ? ["--replace", entry.id] : []),
                  ...(action === "relock" ? ["--script", "test"] : []),
                  ...(observed ? ["--observed", seen] : []),
                ];
                if (action === "replace" && !genuine) {
                  assert.strictEqual(
                    yield* usageError([...args, "--cwd", root]),
                    "usage",
                    label
                  );
                  assert.strictEqual(lockText(root), before, label);
                  return;
                }
                const report = yield* lock(root, ...args);
                assert.strictEqual(
                  report.ok,
                  genuine
                    ? action === "replace"
                    : observed && action !== "relock",
                  label
                );
                if (genuine && report.ok) {
                  const [after] = lockOf(root).invariants;
                  assert.notStrictEqual(
                    after?.oracleDigest,
                    entry.oracleDigest
                  );
                  assert.isTrue((yield* lock(root, "--check")).ok, label);
                } else
                  assert.deepStrictEqual(
                    lockOf(root).invariants,
                    [entry],
                    label
                  );
                if (!report.ok)
                  assert.strictEqual(lockText(root), before, label);
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.effect(
    "the gate reads source files and local actions from disk, whatever the envelope claims",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            source: [
              "package.json",
              "absent.ts",
              "linked.ts",
              ".github",
            ] as const,
            mode: ["flags", "envelope"] as const,
            action: ["intact", "gutted", "linked"] as const,
          },
          prop: ({ source, mode, action }) =>
            inRepo((root) =>
              Effect.gen(function* () {
                assert.isTrue((yield* lock(root)).ok);
                const { workflows, manifestDigest } = lockOf(root);
                const locked = makeContractLockManifest({
                  workflows,
                  invariants: [
                    {
                      id: "custom",
                      category: "security",
                      oracleDigest: manifestDigest,
                      sourcePath: source,
                      minAssertions: 1,
                      description: "Custom.",
                    },
                  ],
                });
                assert.isTrue(Result.isSuccess(locked));
                if (Result.isFailure(locked)) return;
                const observedInvariants = [
                  {
                    id: "custom",
                    oracleDigest: manifestDigest,
                    sourcePath: source,
                    assertions: 1,
                    passed: true,
                  },
                ];
                fs.symlinkSync(
                  path.join(root, "package.json"),
                  path.join(root, "linked.ts")
                );
                if (action === "gutted") tamper(root, "actionScript");
                if (action === "linked")
                  fs.symlinkSync(
                    path.join(root, "package.json"),
                    path.join(root, ACTION, "lib/link")
                  );
                put(root, LOCK, JSON.stringify(locked.success));
                put(root, "observed.json", JSON.stringify(observedInvariants));
                put(
                  root,
                  "envelope.json",
                  JSON.stringify({
                    manifest: locked.success,
                    observedInvariants,
                    sourcePaths: [source],
                    localFiles: Rec.fromEntries(
                      Arr.filter(Rec.toEntries(FILES), ([file]) =>
                        Str.startsWith(ACTION)(file)
                      )
                    ),
                  })
                );
                const exitCode =
                  mode === "flags"
                    ? yield* gate(
                        root,
                        "--observed",
                        path.join(root, "observed.json")
                      )
                    : (yield* runCli([
                        "gate",
                        "contract-lock",
                        path.join(root, "envelope.json"),
                        "--cwd",
                        root,
                        "--json",
                      ])).exitCode;
                assert.strictEqual(
                  exitCode,
                  source === "package.json" && action === "intact" ? 0 : 2,
                  JSON.stringify({ source, mode, action })
                );
              })
            ),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );
};
