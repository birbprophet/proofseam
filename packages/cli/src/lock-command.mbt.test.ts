import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import {
  type ContractLockManifest,
  decodeContractLockManifestJson,
  LockReport,
  makeContractLockManifest,
  runCli,
} from "./index.ts";

const LOCK = ".github/contract-lock.json";
const CI = ".github/workflows/ci.yml";
const EXTRA = ".github/workflows/extra.yaml";
const ACTION = ".github/actions/setup";
const FILES = {
  [CI]: `name: ci
on: [pull_request, push]
permissions: { contents: read }
concurrency: { group: ci, cancel-in-progress: true }
jobs:
  gate:
    runs-on: ubuntu-latest
    steps:
      - uses: ./${ACTION}
      - name: Test
        if: github.actor != 'bot'
        run: npm test
      - run: npm run lint
`,
  [`${ACTION}/action.yml`]: `name: setup
runs:
  using: composite
  steps:
    - run: ./lib/install.sh
      shell: bash
`,
  [`${ACTION}/lib/install.sh`]: "npm ci\n",
  [`${ACTION}/lib/data.bin`]: "data\n",
  "package.json": `{"scripts":{"test":"vitest run","lint":"oxlint"}}\n`,
} as const;
const EXTRA_YAML = Str.replace("name: ci", "name: extra")(FILES[CI]);

const TAMPER = {
  none: [CI, "", ""],
  ignored: [
    CI,
    "        run: npm test\n",
    "        run: npm test\n        continue-on-error: true\n",
  ],
  skipped: [CI, "github.actor != 'bot'", "false"],
  condition: [CI, "!= 'bot'", "== 'bot'"],
  triggers: [CI, "[pull_request, push]", "workflow_dispatch"],
  swallowed: [CI, "run: npm test", "run: npm test || true"],
  echoed: [CI, "run: npm test", "run: echo npm test"],
  action: [`${ACTION}/action.yml`, "./lib/install.sh", "echo skipped"],
  actionScript: [`${ACTION}/lib/install.sh`, "npm ci", "true"],
  actionData: [`${ACTION}/lib/data.bin`, "data", "\u0000\u0001"],
  script: ["package.json", "vitest run", "true"],
  droppedScript: ["package.json", '"test":', '"other":'],
} as const;
type Tamper = keyof typeof TAMPER;
const TAMPERS = Rec.keys(TAMPER);

const put = (root: string, file: string, text: string) => {
  const target = path.join(root, file);
  fs.mkdirSync(path.dirname(target), { recursive: true });
  fs.writeFileSync(target, text);
};
const tamper = (root: string, name: Tamper) => {
  const [file, find, replace] = TAMPER[name];
  if (name === "none") return;
  const before = fs.readFileSync(path.join(root, file), "utf8");
  const after = Str.replace(find, replace)(before);
  assert.notStrictEqual(after, before, name);
  put(root, file, after);
};
const inRepo = <A, E, R>(use: (root: string) => Effect.Effect<A, E, R>) =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      const root = fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-lock-cli-"))
      );
      for (const [file, text] of Rec.toEntries(FILES)) put(root, file, text);
      return root;
    }),
    use,
    (root) =>
      Effect.sync(() => fs.rmSync(root, { recursive: true, force: true }))
  );

const decodeReport = Schema.decodeUnknownEffect(
  Schema.fromJsonString(LockReport)
);
const lock = (root: string, ...args: ReadonlyArray<string>) =>
  Effect.gen(function* () {
    const { output, exitCode } = yield* runCli([
      "lock",
      ...args,
      "--cwd",
      root,
      "--json",
    ]);
    const report = yield* decodeReport(output);
    assert.strictEqual(exitCode, report.ok ? 0 : 2, output);
    assert.strictEqual(report.ok, report.refusals.length === 0, output);
    return report;
  });
const gate = (root: string, ...args: ReadonlyArray<string>) =>
  Effect.map(
    runCli([
      "gate",
      "contract-lock",
      ...args,
      "--manifest",
      path.join(root, LOCK),
      "--cwd",
      root,
      "--json",
    ]),
    ({ exitCode }) => exitCode
  );
const lockText = (root: string) =>
  fs.readFileSync(path.join(root, LOCK), "utf8");
const lockOf = (root: string): ContractLockManifest => {
  const decoded = decodeContractLockManifestJson(lockText(root));
  return Result.isFailure(decoded)
    ? assert.fail(decoded.failure)
    : decoded.success;
};
const usageError = (args: ReadonlyArray<string>) =>
  Effect.map(Effect.result(runCli(["lock", ...args])), (result) =>
    Result.isFailure(result) ? result.failure.code : undefined
  );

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
          ["--replace", "ci", "--manifest", path.join(root, "new.json"), ...at],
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
          (yield* lock(root, "--check", "--observed", path.join(root, "no"))).ok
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
  60_000
);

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
  60_000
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
                assert.notStrictEqual(after?.oracleDigest, entry.oracleDigest);
                assert.isTrue((yield* lock(root, "--check")).ok, label);
              } else
                assert.deepStrictEqual(lockOf(root).invariants, [entry], label);
              if (!report.ok) assert.strictEqual(lockText(root), before, label);
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }).pipe(Effect.provide(NodeServices.layer)),
  60_000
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
  60_000
);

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
                workflows: Arr.map(created.workflows, ({ pins, ...rule }) => ({
                  ...rule,
                  ...(legacy || pins === undefined ? {} : { pins }),
                })),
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
              assert.deepStrictEqual(after.workflows[0], created.workflows[0]);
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
  60_000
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
  60_000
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
              const label = JSON.stringify({ id, replace, observed, changed });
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
            workflows: Arr.map(workflows, (w) => ({ ...w, id: "script:test" })),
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
  60_000
);

const GOV_AGENTS = "AGENTS.md";
const GOV_SKILL = "skills/proofseam/SKILL.md";

it.effect(
  "lock pins governance files by SHA-256, rejects drift and symlinks on disk, and requires explicit --replace governance:PATH",
  () =>
    inRepo((root) =>
      Effect.gen(function* () {
        put(root, GOV_AGENTS, "# Agents v1\n");
        put(root, GOV_SKILL, "# Skill v1\n");
        const created = yield* lock(
          root,
          "--governance",
          GOV_SKILL,
          "--governance",
          GOV_AGENTS
        );
        assert.isTrue(created.ok, JSON.stringify(created.refusals));
        assert.deepStrictEqual(created.governanceFiles, [
          GOV_AGENTS,
          GOV_SKILL,
        ]);
        const manifest = lockOf(root);
        assert.deepStrictEqual(
          Arr.map(manifest.governanceFiles ?? [], (g) => g.path),
          [GOV_AGENTS, GOV_SKILL]
        );
        for (const g of manifest.governanceFiles ?? []) {
          assert.match(g.sha256, /^[0-9a-f]{64}$/u);
        }
        assert.isTrue((yield* lock(root, "--check")).ok);
        assert.strictEqual(yield* gate(root), 0);

        const baseFile = path.join(root, "base-gov.json");
        fs.writeFileSync(baseFile, lockText(root));
        assert.isTrue(
          (yield* lock(root, "--check", "--base-manifest", baseFile)).ok
        );

        assert.strictEqual(
          yield* usageError([
            "--check",
            "--governance",
            GOV_AGENTS,
            "--cwd",
            root,
          ]),
          "usage"
        );
        assert.strictEqual(
          yield* usageError([
            "--update",
            "--replace",
            "governance:absent.md",
            "--cwd",
            root,
          ]),
          "usage"
        );

        const before = lockText(root);
        put(root, GOV_AGENTS, "# Agents tampered\n");

        const driftedCheck = yield* lock(root, "--check");
        assert.isFalse(driftedCheck.ok);
        assert.include(
          Arr.join(driftedCheck.refusals, "\n"),
          "[governance-digest-drift]"
        );

        const spoofedEnvelope = path.join(root, "spoof-gov.json");
        fs.writeFileSync(
          spoofedEnvelope,
          JSON.stringify({
            manifest,
            governanceFileContents: {
              [GOV_AGENTS]: "# Agents v1\n",
              [GOV_SKILL]: "# Skill v1\n",
            },
            governanceFileStatuses: {
              [GOV_AGENTS]: {
                status: "present",
                sha256: manifest.governanceFiles?.[0]?.sha256,
              },
              [GOV_SKILL]: {
                status: "present",
                sha256: manifest.governanceFiles?.[1]?.sha256,
              },
            },
          })
        );
        const spoofedGate = yield* runCli([
          "gate",
          "contract-lock",
          spoofedEnvelope,
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(spoofedGate.exitCode, 2);
        assert.include(spoofedGate.output, "governance-digest-drift");

        const updateWithoutReplace = yield* lock(
          root,
          "--update",
          "--governance",
          GOV_AGENTS
        );
        assert.isFalse(updateWithoutReplace.ok);
        assert.strictEqual(lockText(root), before);

        const relocked = yield* lock(
          root,
          "--update",
          "--replace",
          `governance:${GOV_AGENTS}`
        );
        assert.isTrue(relocked.ok, JSON.stringify(relocked.refusals));
        assert.notStrictEqual(
          lockOf(root).governanceFiles?.[0]?.sha256,
          manifest.governanceFiles?.[0]?.sha256
        );
        assert.strictEqual(
          lockOf(root).governanceFiles?.[1]?.sha256,
          manifest.governanceFiles?.[1]?.sha256
        );
        assert.isTrue((yield* lock(root, "--check")).ok);

        const weakenedCheck = yield* lock(
          root,
          "--check",
          "--base-manifest",
          baseFile
        );
        assert.isFalse(weakenedCheck.ok);
        assert.include(
          Arr.join(weakenedCheck.refusals, "\n"),
          "[governance-lock-weakened]"
        );

        fs.rmSync(path.join(root, GOV_AGENTS));
        const missingCheck = yield* lock(root, "--check");
        assert.isFalse(missingCheck.ok);
        assert.include(
          Arr.join(missingCheck.refusals, "\n"),
          "[governance-file-missing]"
        );

        fs.symlinkSync(path.join(root, GOV_SKILL), path.join(root, GOV_AGENTS));
        const symlinkCheck = yield* lock(root, "--check");
        assert.isFalse(symlinkCheck.ok);
        assert.include(
          Arr.join(symlinkCheck.refusals, "\n"),
          "[governance-symlink-escape]"
        );

        const dupEnvelope = path.join(root, "dup-gov.json");
        fs.writeFileSync(
          dupEnvelope,
          JSON.stringify({
            manifest: {
              ...manifest,
              governanceFiles: [
                ...(manifest.governanceFiles ?? []),
                ...(manifest.governanceFiles ?? []).slice(0, 1),
              ],
            },
          })
        );
        const dupGate = yield* runCli([
          "gate",
          "contract-lock",
          dupEnvelope,
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(dupGate.exitCode, 2);
        assert.include(dupGate.output, "duplicate-governance-path");

        const badPaths = [
          "../outside.md",
          "./AGENTS.md",
          "skills/../AGENTS.md",
          "/etc/passwd",
        ];
        for (const bad of badPaths) {
          const refused = yield* lock(root, "--update", "--governance", bad);
          assert.isFalse(refused.ok, bad);
        }

        const dirLink = path.join(root, "linked-dir");
        fs.symlinkSync(path.join(root, "skills"), dirLink);
        const linkedDirLock = yield* lock(
          root,
          "--update",
          "--governance",
          "linked-dir/proofseam/SKILL.md"
        );
        assert.isFalse(linkedDirLock.ok);
        assert.include(Arr.join(linkedDirLock.refusals, "\n"), "symlink");

        const beforeSelf = lockText(root);
        const selfDefault = yield* lock(root, "--update", "--governance", LOCK);
        assert.isFalse(selfDefault.ok);
        assert.include(
          Arr.join(selfDefault.refusals, "\n"),
          "destination manifest"
        );
        assert.strictEqual(lockText(root), beforeSelf);

        const customLockPath = path.join(root, "custom.lock.json");
        const selfCustom = yield* lock(
          root,
          "--manifest",
          customLockPath,
          "--governance",
          "custom.lock.json"
        );
        assert.isFalse(selfCustom.ok);
        assert.include(
          Arr.join(selfCustom.refusals, "\n"),
          "destination manifest"
        );
        assert.isFalse(fs.existsSync(customLockPath));

        const carriedSelf = yield* Effect.fromResult(
          makeContractLockManifest({
            workflows: lockOf(root).workflows,
            invariants: lockOf(root).invariants,
            governanceFiles: [
              ...(lockOf(root).governanceFiles ?? []),
              {
                path: LOCK,
                sha256: Str.repeat(64)("0"),
              },
            ],
          })
        );
        fs.writeFileSync(path.join(root, LOCK), JSON.stringify(carriedSelf));
        const carriedSelfUpdate = yield* lock(root, "--update");
        assert.isFalse(carriedSelfUpdate.ok);
        assert.include(
          Arr.join(carriedSelfUpdate.refusals, "\n"),
          "destination manifest"
        );
        assert.strictEqual(lockText(root), JSON.stringify(carriedSelf));
        fs.writeFileSync(path.join(root, LOCK), beforeSelf);

        assert.strictEqual(
          yield* usageError([
            "--governance",
            GOV_AGENTS,
            "--governance",
            GOV_AGENTS,
            "--cwd",
            root,
          ]),
          "usage"
        );
        assert.strictEqual(
          yield* usageError([
            "--governance",
            `./${GOV_AGENTS}`,
            "--governance",
            GOV_AGENTS,
            "--cwd",
            root,
          ]),
          "usage"
        );
        assert.strictEqual(
          yield* usageError([
            "--update",
            "--replace",
            `governance:${GOV_SKILL}`,
            "--replace",
            `governance:${GOV_SKILL}`,
            "--cwd",
            root,
          ]),
          "usage"
        );
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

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
            fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-lock-oversized-"))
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
            assert.include(Arr.join(bigResult.refusals, "\n"), "maximum size");
            assert.isFalse(fs.existsSync(path.join(bigRoot, LOCK)));
          } finally {
            fs.rmSync(bigRoot, { recursive: true, force: true });
          }
        }),
      (root) =>
        Effect.sync(() => fs.rmSync(root, { recursive: true, force: true }))
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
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
                    rule.id === "ready" && !pinned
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
                  edit === "add" || edit === "replace" || edit === "mixed",
                  JSON.stringify(report)
                );
                if (report.ok) {
                  const after = lockOf(root);
                  if (edit === "mixed")
                    assert.notDeepEqual(
                      after.workflows[0],
                      before.workflows[0]
                    );
                  const expected = yield* Effect.fromResult(
                    makeContractLockManifest({
                      ...before,
                      workflows: Arr.map(before.workflows, (rule, i) =>
                        edit === "mixed" && rule.id === "ci"
                          ? (after.workflows[i] ?? rule)
                          : rule
                      ),
                      governanceFiles: [
                        ...Arr.filter(
                          before.governanceFiles ?? [],
                          (entry) => entry.path !== security
                        ),
                        {
                          path: security,
                          sha256: C.computeGovernanceSha256(Buffer.from("new")),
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
  60_000
);
