import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import {
  type FormalSuite,
  type RuntimeDependents,
  type SourceTree,
  buildSelectOutput,
  closeFormalSuites,
  closeTriggers,
  deriveRuntimeDependents,
  leanImportClosure,
  readModules,
  runtimeSuitesForFile,
  rustTargetClosure,
  selectPlan,
} from "./select-shards.ts";
import { auditRuntimeInputs } from "./specs-anchor-runtime.ts";

const makeTree = (files: Readonly<Record<string, string>>): SourceTree => {
  const keys = new Set(R.keys(files));
  return {
    files: keys,
    symlinks: new Set(),
    read: (file) => {
      const content = files[file];
      if (content === undefined)
        throw new Error(`missing fixture file: ${file}`);
      return content;
    },
  };
};

const BASE_FILES = {
  "tsconfig.json": JSON.stringify({ compilerOptions: { paths: {} } }),
  "specs.json": JSON.stringify({ mbt: {} }),
  "docs/note.md": "hello\n",
} satisfies Readonly<Record<string, string>>;

const makeSuite = (
  path: string,
  inputs: ReadonlyArray<string> = [],
  breaks = 2
): FormalSuite => ({
  path,
  breaks,
  inputs: new Set([path, ...inputs]),
});

const referenceAffected = ({
  suites,
  directDeps,
  ruleDeps,
  changed,
}: {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly directDeps: ReadonlyMap<string, ReadonlySet<string>>;
  readonly ruleDeps: ReadonlyArray<{
    readonly match: (file: string) => boolean;
    readonly suites: ReadonlySet<string>;
  }>;
  readonly changed: ReadonlyArray<string>;
}): ReadonlySet<string> => {
  const wanted = new Set<string>();
  for (const file of changed) {
    for (const suite of suites) {
      if (file === suite.path || suite.inputs.has(file)) wanted.add(suite.path);
    }
    const directHit = directDeps.get(file);
    if (directHit !== undefined) for (const s of directHit) wanted.add(s);
    for (const rule of ruleDeps)
      if (rule.match(file)) for (const s of rule.suites) wanted.add(s);
  }
  return wanted;
};

it.effect(
  "refuses undeclared direct, helper, compiled, listed-dir, unresolved, and stale runtime inputs while accepting declared ones",
  () =>
    Effect.gen(function* () {
      const directSuitePath = "packages/ops/src/direct.mbt.test.ts";
      const helperSuitePath = "packages/ops/src/helper.mbt.test.ts";
      const helperPath = "packages/ops/src/helper.fake.ts";
      const rustSuitePath =
        "packages/core/src/verifier/kcheck-arena-mutants.mbt.test.ts";
      const leanSuitePath = "packages/core/src/realize/sdf-equiv.mbt.test.ts";
      const dirSuitePath = "packages/ops/src/dir-scan.mbt.test.ts";
      const dynSuitePath = "packages/ops/src/dyn.mbt.test.ts";
      const staleSuitePath = "packages/ops/src/stale.mbt.test.ts";

      const cases = [
        "direct-undeclared",
        "direct-declared",
        "helper-undeclared",
        "helper-declared",
        "rust-include-undeclared",
        "rust-include-declared",
        "lean-import-undeclared",
        "lean-import-declared",
        "dir-undeclared",
        "dir-declared",
        "unresolved-path",
        "relative-read",
        "dynamic-read",
        "computed-include",
        "stale-cover",
      ] as const;

      const verdict = yield* exhaustive({
        axes: { kind: cases },
        prop: ({ kind }) =>
          Effect.sync(() => {
            if (kind === "direct-undeclared" || kind === "direct-declared") {
              const declared = kind === "direct-declared";
              const tree = makeTree({
                ...BASE_FILES,
                "data/golden.jsonl": "{}\n",
                [directSuitePath]: `import fs from "node:fs";\nimport path from "node:path";\nconst ROOT = path.resolve(import.meta.dirname, "../../..");\nexport const x = fs.readFileSync(path.join(ROOT, "data/golden.jsonl"), "utf8");\n`,
              });
              const suite = makeSuite(
                directSuitePath,
                declared ? ["data/golden.jsonl"] : []
              );
              const problems = auditRuntimeInputs({
                suites: [suite],
                tree,
                runtime: { direct: new Map(), rules: [] },
                specsRaw: {
                  mbt: {
                    [directSuitePath]: {
                      covers: declared
                        ? ["data/golden.jsonl"]
                        : [directSuitePath],
                    },
                  },
                },
              });
              if (declared) {
                assert.deepStrictEqual(problems, []);
              } else {
                assert.strictEqual(problems.length, 1);
                assert.strictEqual(problems[0]?.kind, "undeclared");
                assert.strictEqual(problems[0]?.suite, directSuitePath);
                assert.strictEqual(problems[0]?.target, "data/golden.jsonl");
                assert.include(problems[0]?.suggest ?? "", "data/golden.jsonl");
              }
              return;
            }
            if (kind === "helper-undeclared" || kind === "helper-declared") {
              const declared = kind === "helper-declared";
              const tree = makeTree({
                ...BASE_FILES,
                "data/secret.txt": "ok\n",
                [helperPath]: `import fs from "node:fs";\nimport path from "node:path";\nconst ROOT = path.resolve(import.meta.dirname, "../../..");\nexport const load = () => fs.readFileSync(path.join(ROOT, "data/secret.txt"), "utf8");\n`,
                [helperSuitePath]: `import { load } from "./helper.fake.ts";\nexport const y = load();\n`,
              });
              const suite = makeSuite(
                helperSuitePath,
                declared ? ["data/secret.txt"] : []
              );
              const closed = closeFormalSuites({ suites: [suite], tree });
              const problems = auditRuntimeInputs({
                suites: closed,
                tree,
                runtime: { direct: new Map(), rules: [] },
              });
              if (declared) {
                assert.deepStrictEqual(problems, []);
              } else {
                assert.isTrue(
                  Arr.some(
                    problems,
                    (p) =>
                      p.kind === "undeclared" &&
                      p.file === helperPath &&
                      p.target === "data/secret.txt"
                  ),
                  JSON.stringify(problems)
                );
              }
              return;
            }
            if (
              kind === "rust-include-undeclared" ||
              kind === "rust-include-declared"
            ) {
              const declared = kind === "rust-include-declared";
              const tree = makeTree({
                ...BASE_FILES,
                "rust/proofseam-kcheck/tests/arena_boundary.rs": `#[path = "support/xorshift.rs"]\nmod xorshift;\nconst V: &str = include_str!("../vectors/arena-boundary.ndjson");\n`,
                "rust/proofseam-kcheck/tests/support/xorshift.rs":
                  "pub fn seed() {}\n",
                "rust/proofseam-kcheck/vectors/arena-boundary.ndjson": "{}\n",
                [rustSuitePath]: `describeRustSuite({ suite: "arena_boundary" });\n`,
              });
              const suite = makeSuite(rustSuitePath);
              const runtime: RuntimeDependents = declared
                ? deriveRuntimeDependents({ tree, suites: [suite] })
                : { direct: new Map(), rules: [] };
              const problems = auditRuntimeInputs({
                suites: [suite],
                tree,
                runtime,
              });
              if (declared) {
                assert.deepStrictEqual(problems, []);
              } else {
                const targets = Arr.map(problems, (p) => p.target);
                assert.include(
                  targets,
                  "rust/proofseam-kcheck/vectors/arena-boundary.ndjson"
                );
                assert.include(
                  targets,
                  "rust/proofseam-kcheck/tests/support/xorshift.rs"
                );
              }
              return;
            }
            if (
              kind === "lean-import-undeclared" ||
              kind === "lean-import-declared"
            ) {
              const declared = kind === "lean-import-declared";
              const tree = makeTree({
                ...BASE_FILES,
                "lean/proofseam/sdf.lean": "import proofseam.helper\n",
                "lean/proofseam/helper.lean": "def h : Nat := 1\n",
                [leanSuitePath]: "export const ok = true;\n",
              });
              const suite = makeSuite(leanSuitePath, [
                "lean/proofseam/sdf.lean",
              ]);
              const runtime: RuntimeDependents = declared
                ? deriveRuntimeDependents({ tree, suites: [suite] })
                : { direct: new Map(), rules: [] };
              const problems = auditRuntimeInputs({
                suites: [suite],
                tree,
                runtime,
              });
              if (declared) {
                assert.deepStrictEqual(problems, []);
              } else {
                assert.isTrue(
                  Arr.some(
                    problems,
                    (p) =>
                      p.kind === "undeclared" &&
                      p.target === "lean/proofseam/helper.lean"
                  ),
                  JSON.stringify(problems)
                );
              }
              return;
            }
            if (kind === "dir-undeclared" || kind === "dir-declared") {
              const declared = kind === "dir-declared";
              const tree = makeTree({
                ...BASE_FILES,
                "fixtures/a.txt": "a",
                "fixtures/b.txt": "b",
                [dirSuitePath]: `import fs from "node:fs";\nimport path from "node:path";\nconst ROOT = path.resolve(import.meta.dirname, "../../..");\nexport const list = fs.readdirSync(path.join(ROOT, "fixtures"));\n`,
              });
              const suite = makeSuite(dirSuitePath);
              const runtime: RuntimeDependents = declared
                ? {
                    direct: new Map(),
                    rules: [
                      {
                        label: "fixtures",
                        match: (f) => Str.startsWith("fixtures/")(f),
                        suites: new Set([dirSuitePath]),
                      },
                    ],
                  }
                : { direct: new Map(), rules: [] };
              const problems = auditRuntimeInputs({
                suites: [suite],
                tree,
                runtime,
              });
              if (declared) {
                assert.deepStrictEqual(problems, []);
              } else {
                assert.strictEqual(problems.length, 1);
                assert.strictEqual(problems[0]?.kind, "undeclared");
                assert.strictEqual(problems[0]?.target, "fixtures");
              }
              return;
            }
            if (kind === "relative-read" || kind === "dynamic-read") {
              const arg =
                kind === "relative-read"
                  ? '"data/golden.jsonl"'
                  : 'process.env["SOURCE"]';
              const tree = makeTree({
                ...BASE_FILES,
                "data/golden.jsonl": "{}",
                [directSuitePath]: `import {readFile as load} from "node:fs/promises"; await load(${arg});`,
              });
              const problems = auditRuntimeInputs({
                suites: [makeSuite(directSuitePath)],
                tree,
                runtime: { direct: new Map(), rules: [] },
              });
              assert.strictEqual(problems.length, 1);
              assert.strictEqual(
                problems[0]?.kind,
                kind === "relative-read" ? "undeclared" : "unresolved"
              );
              assert.strictEqual(problems[0]?.file, directSuitePath);
              return;
            }
            if (kind === "computed-include") {
              const targetFile =
                "rust/proofseam-kcheck/tests/arena_boundary.rs";
              const tree = makeTree({
                [targetFile]: 'const V: &str = include_str!(env!("VECTOR"));',
              });
              assert.throws(
                () => rustTargetClosure({ tree, targetFile }),
                /unresolved include_str!/u
              );
              return;
            }
            if (kind === "unresolved-path") {
              const tree = makeTree({
                ...BASE_FILES,
                [dynSuitePath]: `import fs from "node:fs";\nimport path from "node:path";\nconst ROOT = path.resolve(import.meta.dirname, "../../..");\nexport const read = (k: string) => fs.readFileSync(path.join(ROOT, k), "utf8");\nexport const out = read(process.env["UNKNOWN"] ?? "x");\n`,
              });
              const suite = makeSuite(dynSuitePath);
              const problems = auditRuntimeInputs({
                suites: [suite],
                tree,
                runtime: { direct: new Map(), rules: [] },
              });
              assert.isTrue(
                Arr.some(
                  problems,
                  (p) => p.kind === "unresolved" && p.suite === dynSuitePath
                ),
                JSON.stringify(problems)
              );
              return;
            }
            const tree = makeTree({
              ...BASE_FILES,
              [staleSuitePath]: "export const ok = true;\n",
            });
            const suite = makeSuite(staleSuitePath, ["data/deleted.txt"]);
            const problems = auditRuntimeInputs({
              suites: [suite],
              tree,
              runtime: { direct: new Map(), rules: [] },
              specsRaw: {
                mbt: { [staleSuitePath]: { covers: ["data/deleted.txt"] } },
              },
            });
            assert.strictEqual(problems.length, 1);
            assert.strictEqual(problems[0]?.kind, "stale-cover");
            assert.strictEqual(problems[0]?.target, "data/deleted.txt");
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "matches independent reference model over generated suites, runtime inputs, and changes",
  () =>
    Effect.gen(function* () {
      const helpers = Arr.makeBy(
        6,
        (i) => `packages/ops/src/h-${String(i)}.fake.ts`
      );
      const variants = Arr.makeBy(7, (i) =>
        i === 0
          ? "export const x = 1;\n"
          : `import "./h-${String(i - 1)}.fake.ts";\n`
      );
      const parsed = readModules(
        Arr.map(
          variants,
          (source, i) => [`variant-${String(i)}.ts`, source] as const
        )
      );
      const verdict = yield* checkTape({
        seed: 0x222_0641,
        runs: 120,
        gen: (t) => {
          const suiteCount = t.int(2, 6);
          const assetCount = t.int(2, 6);
          const suitePaths = Arr.makeBy(
            suiteCount,
            (i) => `packages/ops/src/gen-${String(i)}.mbt.test.ts`
          );
          const assets = Arr.makeBy(
            assetCount,
            (i) => `rust/proofseam-kcheck/vectors/v-${String(i)}.ndjson`
          );
          const dirPrefix = "apps/web/src/";
          const dirFiles = [`${dirPrefix}a.css`, `${dirPrefix}b.ts`];
          const coversBySuite = Arr.map(suitePaths, () => {
            const count = t.int(0, 2);
            return Arr.makeBy(
              count,
              () => assets[t.int(0, assetCount - 1)] ?? ""
            );
          });
          const directEdges = Arr.makeBy(t.int(0, 4), () => ({
            file: assets[t.int(0, assetCount - 1)] ?? "",
            suite: suitePaths[t.int(0, suiteCount - 1)] ?? "",
          }));
          const ruleSuite = suitePaths[t.int(0, suiteCount - 1)] ?? "";
          const pool = [...suitePaths, ...assets, ...dirFiles];
          const changeCount = t.int(1, 3);
          const changed = Arr.dedupe(
            Arr.makeBy(
              changeCount,
              () => pool[t.int(0, pool.length - 1)] ?? pool[0] ?? ""
            )
          );
          const imports = Arr.map(suitePaths, () => t.int(0, 6));
          const transit = Arr.map(helpers, () => t.int(0, 6));
          const helperChange = helpers[t.int(0, 5)] ?? "";
          return {
            imports,
            transit,
            helperChange,
            suitePaths,
            coversBySuite,
            directEdges,
            ruleSuite,
            dirPrefix,
            changed,
          };
        },
        prop: ({
          imports,
          transit,
          helperChange,
          suitePaths,
          coversBySuite,
          directEdges,
          ruleSuite,
          dirPrefix,
          changed,
        }) =>
          Effect.sync(() => {
            const fileMap = new Map<string, string>(R.toEntries(BASE_FILES));
            const modules = new Map<
              string,
              {
                readonly error: string;
                readonly specifiers: ReadonlyArray<string>;
              }
            >();
            const edges = new Map<string, string>();
            const register = (path: string, index: number) => {
              const source = variants[index];
              const parsedModule = parsed.get(`variant-${String(index)}.ts`);
              assert.isDefined(source);
              assert.isDefined(parsedModule);
              fileMap.set(path, source);
              modules.set(path, parsedModule);
              const target = helpers[index - 1];
              if (target !== undefined) edges.set(path, target);
            };
            for (const [i, path] of suitePaths.entries())
              register(path, imports[i] ?? 0);
            for (const [i, path] of helpers.entries())
              register(path, transit[i] ?? 0);
            for (const e of directEdges) fileMap.set(e.file, "{}\n");
            for (const covers of coversBySuite)
              for (const c of covers) fileMap.set(c, "{}\n");
            fileMap.set(`${dirPrefix}a.css`, "");
            fileMap.set(`${dirPrefix}b.ts`, "export const b = 1;\n");
            const tree: SourceTree = {
              files: new Set(fileMap.keys()),
              symlinks: new Set(),
              read: (file) => {
                const content = fileMap.get(file);
                if (content === undefined)
                  throw new Error(`missing fixture file: ${file}`);
                return content;
              },
            };
            const suites = Arr.map(suitePaths, (path, idx) =>
              makeSuite(path, coversBySuite[idx] ?? [])
            );
            const closed = closeFormalSuites({ suites, tree, modules });
            const baseTriggers = new Set(
              Arr.flatMap(closed, (s) => [...s.inputs])
            );
            const triggers = closeTriggers({
              triggers: baseTriggers,
              suites: closed,
            });
            const directMap = new Map<string, Set<string>>();
            for (const { file, suite } of directEdges) {
              const set = directMap.get(file) ?? new Set<string>();
              set.add(suite);
              directMap.set(file, set);
            }
            const ruleDeps = [
              {
                label: "gen-dir",
                match: (file: string) => Str.startsWith(dirPrefix)(file),
                suites: new Set([ruleSuite]),
              },
            ];
            const runtime: RuntimeDependents = {
              direct: directMap,
              rules: ruleDeps,
            };
            for (const changedFiles of [changed, [...changed, helperChange]]) {
              const imported = new Set<string>();
              for (const path of suitePaths) {
                const seen = new Set<string>();
                let current = edges.get(path);
                while (current !== undefined && !seen.has(current)) {
                  seen.add(current);
                  if (Arr.contains(changedFiles, current)) imported.add(path);
                  current = edges.get(current);
                }
              }
              const basePlan = selectPlan({
                files: changedFiles,
                triggers,
                context: { tree },
              });
              const plan = selectPlan({
                files: changedFiles,
                triggers,
                context: { tree, suites: closed, runtimeDependents: runtime },
              });
              const expected = referenceAffected({
                suites: closed,
                directDeps: directMap,
                ruleDeps,
                changed: changedFiles,
              });
              if (expected.size > 0 || imported.size > 0) {
                assert.include(plan.ids, "formal");
                const out = buildSelectOutput({
                  ...plan,
                  suites: closed,
                  changed: changedFiles,
                });
                const formalEntries = Arr.filter(out.matrix, (m) => m.formal);
                assert.isAbove(formalEntries.length, 0);
                const targetArg = formalEntries[0]?.formal_targets;
                const scoped = formalEntries[0]?.formal_scoped === true;
                if (scoped) {
                  const effectiveTargets =
                    targetArg !== undefined
                      ? Str.split(targetArg, " ")
                      : changedFiles;
                  const selected = Arr.filter(closed, (s) =>
                    Arr.some(
                      effectiveTargets,
                      (f) => f === s.path || (s.closure ?? s.inputs).has(f)
                    )
                  );
                  const selectedPaths = new Set(
                    Arr.map(selected, (s) => s.path)
                  );
                  const runnerPool = Arr.filter(closed, (s) =>
                    Arr.some(effectiveTargets, (target) => s.inputs.has(target))
                  );
                  assert.strictEqual(
                    formalEntries[0]?.formal_total,
                    runnerPool.length
                  );
                  for (const path of imported)
                    assert.isTrue(Arr.some(runnerPool, (s) => s.path === path));
                  for (const wanted of expected)
                    assert.isTrue(
                      selectedPaths.has(wanted),
                      `missing ${wanted} for changed=${JSON.stringify(changed)}`
                    );
                }
              }
              for (const id of basePlan.ids)
                assert.include(plan.ids, id, `lost shard id ${id}`);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.effect(
  "derives Rust mod/include_str!, Lean imports, manifests, and directory rules from source",
  () =>
    Effect.sync(() => {
      const kcheckArena =
        "packages/core/src/verifier/kcheck-arena-mutants.mbt.test.ts";
      const kcheckStream =
        "packages/core/src/verifier/kcheck-stream-mutants.mbt.test.ts";
      const sdf = "packages/core/src/realize/sdf-equiv.mbt.test.ts";
      const tcb = "packages/ops/src/tcb-manifest-guard.mbt.test.ts";
      const eager = "packages/ops/src/eager-import-guard.mbt.test.ts";
      const lockSelf = "packages/ops/src/contract-lock-self.mbt.test.ts";
      const bugReplay = "packages/ops/src/bug-replay.mbt.test.ts";
      const coverageDrop =
        "packages/core/src/contract/coverage-drop.mbt.test.ts";
      const selectShards = "packages/ops/src/select-shards.mbt.test.ts";
      const selectImports =
        "packages/ops/src/select-shards-imports.mbt.test.ts";
      const suites = Arr.map(
        [
          kcheckArena,
          kcheckStream,
          sdf,
          tcb,
          eager,
          lockSelf,
          bugReplay,
          coverageDrop,
          selectShards,
          selectImports,
        ],
        (p) => makeSuite(p)
      );
      const tree = makeTree({
        ...BASE_FILES,
        "rust/proofseam-kcheck/tests/arena_boundary.rs": `#[path = "support/xorshift.rs"]\nmod xorshift;\nconst A: &str = include_str!("../vectors/arena-boundary.ndjson");\n`,
        "rust/proofseam-kcheck/tests/support/xorshift.rs": "pub fn x() {}\n",
        "rust/proofseam-kcheck/vectors/arena-boundary.ndjson": "{}\n",
        "rust/proofseam-kcheck/tests/cli.rs": `const B: &str = include_str!("../vectors/scaling.ndjson");\n`,
        "rust/proofseam-kcheck/vectors/scaling.ndjson": "{}\n",
        "rust/proofseam-kcheck-core/src/lib.rs": "pub mod limits;\n",
        "rust/proofseam-kcheck-core/src/limits.rs": "pub const L: usize = 1;\n",
        "lean/proofseam/sdf.lean": "import proofseam.extra\n",
        "lean/proofseam/extra.lean": "def e : Nat := 1\n",
        "packages/ops/src/tcb-manifest-guard/tcb.manifest.json": JSON.stringify(
          { files: [{ path: "packages/core/src/verifier/sample.ts" }] }
        ),
        "packages/core/src/verifier/sample.ts": "export const s = 1;\n",
        "packages/core/src/widget.ts": "export const w = 1;\n",
        ".github/contract-lock.json": JSON.stringify({
          governanceFiles: [{ path: "AGENTS.md" }],
        }),
        "AGENTS.md": "# agents\n",
        "packages/ops/src/bug-replay.manifest.json": JSON.stringify({
          mutations: [{ file: "rust/proofseam-core/src/lib.rs" }],
        }),
        "rust/proofseam-core/src/lib.rs": "pub fn f() {}\n",
        "apps/web/src/site.css": "body {}\n",
      });

      const arenaClosure = rustTargetClosure({
        tree,
        targetFile: "rust/proofseam-kcheck/tests/arena_boundary.rs",
        crateSrcRoots: ["rust/proofseam-kcheck-core/src"],
      });
      assert.isTrue(
        arenaClosure.has("rust/proofseam-kcheck/vectors/arena-boundary.ndjson")
      );
      assert.isTrue(
        arenaClosure.has("rust/proofseam-kcheck/tests/support/xorshift.rs")
      );
      assert.isTrue(
        arenaClosure.has("rust/proofseam-kcheck-core/src/limits.rs")
      );

      const leanClosure = leanImportClosure({
        tree,
        rootFile: "lean/proofseam/sdf.lean",
      });
      assert.isTrue(leanClosure.has("lean/proofseam/extra.lean"));

      const runtime = deriveRuntimeDependents({ tree, suites });
      const check = (file: string, expectedSuite: string): void => {
        assert.isTrue(
          runtimeSuitesForFile({ file, runtime }).has(expectedSuite),
          `expected ${file} -> ${expectedSuite}`
        );
      };
      check("rust/proofseam-kcheck/vectors/arena-boundary.ndjson", kcheckArena);
      check("rust/proofseam-kcheck/tests/support/xorshift.rs", kcheckArena);
      check("rust/proofseam-kcheck/vectors/scaling.ndjson", kcheckStream);
      check("rust/proofseam-kcheck/src/new-module.rs", kcheckArena);
      check("rust/proofseam-kcheck-core/src/new-module.rs", kcheckArena);
      check("rust/proofseam-core/src/new-module.rs", sdf);
      check("lean/proofseam/extra.lean", sdf);
      check("packages/core/src/verifier/sample.ts", tcb);
      check("packages/core/src/verifier/brand-new.ts", tcb);
      check("packages/core/src/widget.ts", eager);
      check("AGENTS.md", lockSelf);
      check("rust/proofseam-core/src/lib.rs", bugReplay);
      check("specs.json", coverageDrop);
      check("specs.json", selectShards);
      check("specs.json", selectImports);
      check("packages/ops/src/any.ts", selectShards);
      check("apps/web/src/site.css", selectImports);

      const specsPlan = selectPlan({
        files: ["specs.json"],
        triggers: new Set([coverageDrop]),
        context: {
          tree,
          suites,
          runtimeDependents: runtime,
          specsAffected: [coverageDrop],
        },
      });
      assert.include(specsPlan.formalTargets ?? [], coverageDrop);
      assert.include(specsPlan.formalTargets ?? [], selectShards);
      assert.include(specsPlan.formalTargets ?? [], selectImports);

      const helper = "packages/ops/src/deep.fake.ts";
      const fallbackSuite = {
        ...makeSuite(selectShards),
        closure: new Set([helper, selectShards]),
      };
      const protectedPlan = selectPlan({
        files: [helper],
        triggers: new Set([helper]),
        context: { tree, suites: [fallbackSuite], runtimeDependents: runtime },
      });
      assert.isTrue(protectedPlan.fullFormal);
      const reverse = "packages/core/src/contract/reverse.ts";
      const mixed = makeSuite(selectShards, ["AGENTS.md"]);
      for (const input of [helper, reverse]) {
        const plan = selectPlan({
          files: [input, "AGENTS.md"],
          triggers: new Set([helper, ...mixed.inputs]),
          context: {
            tree,
            suites: [{ ...mixed, closure: new Set([...mixed.inputs, helper]) }],
            runtimeDependents: runtime,
            dependents: new Map([[reverse, new Set([selectShards])]]),
          },
        });
        assert.isTrue(plan.fullFormal, input);
      }
      const appsPlan = selectPlan({
        files: ["apps/web/src/site.css"],
        triggers: new Set(),
        context: { tree, suites, runtimeDependents: runtime },
      });
      assert.deepStrictEqual([...appsPlan.ids], ["formal"]);
      assert.deepStrictEqual(appsPlan.formalTargets, [selectImports]);
    })
);
