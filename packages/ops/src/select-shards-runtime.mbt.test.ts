import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Str from "effect/String";

import {
  ALL_SHARDS,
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
            const tree = makeTree(R.fromEntries(fileMap));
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
              const expected = new Set(imported);
              for (const file of changedFiles) {
                if (Str.startsWith(dirPrefix)(file)) expected.add(ruleSuite);
                for (const edge of directEdges)
                  if (edge.file === file) expected.add(edge.suite);
                for (const suite of suites)
                  if (suite.inputs.has(file)) expected.add(suite.path);
              }
              if (expected.size > 0) {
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
                  const runnerPool = Arr.filter(closed, (s) =>
                    Arr.some(effectiveTargets, (target) => s.inputs.has(target))
                  );
                  assert.strictEqual(
                    formalEntries[0]?.formal_total,
                    runnerPool.length
                  );
                  for (const path of expected)
                    assert.isTrue(
                      Arr.some(runnerPool, (s) => s.path === path),
                      path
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
      const ops = (name: string) => `packages/ops/src/${name}.mbt.test.ts`;
      const loading = "packages/cli/src/runtime-loading.mbt.test.ts";
      const kcheckArena =
        "packages/core/src/verifier/kcheck-arena-mutants.mbt.test.ts";
      const kcheckStream =
        "packages/core/src/verifier/kcheck-stream-mutants.mbt.test.ts";
      const sdf = "packages/core/src/realize/sdf-equiv.mbt.test.ts";
      const tcb = ops("tcb-manifest-guard"),
        eager = ops("eager-import-guard"),
        mirror = ops("contract-mirror-guard"),
        lockSelf = ops("contract-lock-self"),
        bugReplay = ops("bug-replay");
      const coverageDrop =
        "packages/core/src/contract/coverage-drop.mbt.test.ts";
      const selectShards = ops("select-shards"),
        selectImports = ops("select-shards-imports");
      const suites = Arr.map(
        [
          loading,
          kcheckArena,
          kcheckStream,
          sdf,
          tcb,
          eager,
          mirror,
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
        "rust/proofseam-kcheck/tests/cli.rs": `include!("gen.rs"); const B: &str = include_str!("../vectors/scaling.ndjson");\n`,
        "rust/proofseam-kcheck/tests/gen.rs":
          'include_bytes!("../vectors/new.bin");',
        "rust/proofseam-kcheck/vectors/new.bin": "",
        "rust/proofseam-kcheck/vectors/scaling.ndjson": "{}\n",
        "rust/proofseam-kcheck-core/src/lib.rs": "pub mod limits;\n",
        "rust/proofseam-kcheck-core/src/limits.rs": "pub const L: usize = 1;\n",
        "rust/proofseam-core/examples/sdf_eval.rs": "",
        "rust/proofseam-core/Cargo.toml": 'dep = { path = "../extra" }',
        "rust/extra/Cargo.toml": "",
        "rust/extra/src/lib.rs": "",
        "lean/proofseam/sdf.lean":
          "public import proofseam.extra proofseam.second\nimport proofseam.third proofseam.fourth\n",
        "lean/proofseam/second.lean": "",
        "lean/proofseam/third.lean": "",
        "lean/proofseam/fourth.lean": "",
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
        "apps/web/src/site.ts": "body {}\n",
      });

      const targetFile = "rust/proofseam-kcheck/tests/arena_boundary.rs";
      for (const source of [
        '#[path = concat!("a", "b")] mod x;',
        'include_str!(env!("VECTOR"));',
        'include!(env!("FILE"));',
        'std::fs::read_to_string("data");',
      ]) {
        assert.throws(
          () =>
            rustTargetClosure({
              tree: makeTree({
                [targetFile]: source,
                "rust/proofseam-kcheck/tests/x.rs": "",
              }),
              targetFile,
            }),
          /opaque Rust|unresolved include/u
        );
      }
      for (const [file, source] of [
        ["rust/proofseam-kcheck/build.rs", ""],
        ["rust/proofseam-kcheck/Cargo.toml", 'build="make.rs"'],
        ["rust/proofseam-kcheck/Cargo.toml", 'dep={path="../lib"}'],
      ] as const)
        assert.throws(
          () =>
            deriveRuntimeDependents({
              tree: makeTree({ [file]: source }),
              suites,
            }),
          /Cargo/u
        );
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
      check("rust/proofseam-kcheck/vectors/new.bin", kcheckStream);
      check("rust/proofseam-kcheck/src/new-module.rs", kcheckArena);
      check("rust/proofseam-kcheck-core/src/new-module.rs", kcheckArena);
      check("rust/proofseam-core/src/new-module.rs", sdf);
      check("rust/extra/src/lib.rs", sdf);
      check("lean/proofseam/extra.lean", sdf);
      for (const mod of ["second", "third", "fourth"])
        check(`lean/proofseam/${mod}.lean`, sdf);
      for (const file of ["README.md", "apps/web/src/site.css"])
        assert.strictEqual(runtimeSuitesForFile({ file, runtime }).size, 0);
      check("packages/core/src/verifier/sample.ts", tcb);
      check("packages/core/src/verifier/brand-new.ts", tcb);
      check("packages/core/src/widget.ts", eager);
      check("packages/core/src/contract/index.ts", mirror);
      check("packages/cli/src/contract.ts", mirror);
      check("packages/core/src/widget.ts", loading);
      check("packages/cli/src/new.ts", loading);
      check("rust/.cargo/new.toml", kcheckArena);
      check("rust/.cargo/new.toml", sdf);
      check("AGENTS.md", lockSelf);
      check("rust/proofseam-core/src/lib.rs", bugReplay);
      check("specs.json", coverageDrop);
      check("specs.json", selectShards);
      check("specs.json", selectImports);
      check("packages/ops/src/any.ts", selectShards);
      check("apps/web/src/site.ts", selectImports);
      check("examples/declared-trace-diff/reference.ts", selectImports);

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
        files: ["apps/web/src/site.ts"],
        triggers: new Set(),
        context: { tree, suites, runtimeDependents: runtime },
      });
      assert.deepStrictEqual([...appsPlan.ids], ["formal"]);
      assert.deepStrictEqual(appsPlan.formalTargets, [selectImports]);
    })
);

it.effect(
  "selects every dependency-only edit across Rust token boundaries",
  () =>
    Effect.sync(() => {
      const dir = "rust/proofseam-core/examples/";
      const targetFile = dir + "sdf_eval.rs";
      const sdf = "packages/core/src/realize/sdf-equiv.mbt.test.ts";
      const arithmetic =
        "packages/core/src/realize/rust-realize-arithmetic.mbt.test.ts";
      const suites = [makeSuite(sdf), makeSuite(arithmetic)];
      const gaps = [" ", " // local\n ", " /* nested /* mod fake; */ tail */ "];
      for (const gap of gaps) {
        for (const macro of ["include_str", "include_bytes", "include"]) {
          const file = macro === "include" ? "data.rs" : "data.txt";
          const source = Arr.join(
            [
              'const S: &str = r##"mod phantom; " /* "##;',
              "const C: char = '\"';",
              "fn identity<'a>(x: &'a str) -> &'a str { x }",
              "mod r#type;",
              `mod${gap}helper;`,
              `const VALUE: ${macro === "include_bytes" ? "&[u8]" : "&str"} = ${macro}${gap}!("${file}");`,
              "fn main() {}",
            ],
            "\n"
          );
          const tree = makeTree({
            ...BASE_FILES,
            [targetFile]: source,
            [dir + "helper.rs"]: "",
            [dir + "type.rs"]: "",
            [dir + file]: macro === "include" ? '"hello"' : "hello",
            "rust/proofseam-core/src/lib.rs": "pub mod sdf;",
            "rust/proofseam-core/src/sdf.rs":
              'const D: &str = include_str!("../data.txt");',
            "rust/proofseam-core/data.txt": "",
            "lean/proofseam/sdf.lean": "",
          });
          for (const name of ["type.rs", "helper.rs", file]) {
            const input = dir + name;
            const plan = selectPlan({
              files: [input],
              triggers: new Set(),
              context: { tree, suites },
            });
            assert.isFalse(plan.fullFormal, source);
            assert.include(plan.formalTargets ?? [], sdf, input);
            assert.isTrue(
              rustTargetClosure({ tree, targetFile }).has(input),
              source
            );
          }
          const runtime = deriveRuntimeDependents({ tree, suites });
          for (const input of [
            "rust/proofseam-core/src/sdf.rs",
            "rust/proofseam-core/data.txt",
            "rust/proofseam-core/src/future.rs",
            "rust/.cargo/config.toml",
          ])
            assert.isTrue(
              runtimeSuitesForFile({ file: input, runtime }).has(arithmetic),
              input
            );
        }
      }
    })
);

it.effect(
  "falls back to all shards for incomplete or ambiguous native graphs",
  () =>
    Effect.sync(() => {
      const root = "lean/proofseam/sdf.lean";
      const dir = "rust/proofseam-core/examples/";
      const target = dir + "sdf_eval.rs";
      const manifest = "rust/proofseam-core/Cargo.toml";
      const suite = makeSuite(
        "packages/core/src/realize/sdf-equiv.mbt.test.ts"
      );
      const planFor = (tree: SourceTree) =>
        selectPlan({
          files: ["docs/note.md"],
          triggers: new Set(),
          context: { tree, suites: [suite] },
        });
      const complete = {
        ...BASE_FILES,
        [manifest]: "",
        "rust/Cargo.toml": "",
        "rust/proofseam-core/src/lib.rs": "",
        [target]: "fn main() {}",
        [root]: "import A",
        "lean/A.lean": "",
      };
      assert.deepStrictEqual(planFor(makeTree(complete)).ids, []);
      const { [root]: omitted, ...withoutRoot } = complete;
      assert.isDefined(omitted);
      const { [manifest]: cargo, ...withoutManifest } = complete;
      const link = makeTree({
        ...withoutManifest,
        "rust/original.toml": cargo,
      });
      const moduleFiles = { ...complete, [target]: "mod helper;" };
      for (const [tree, reason] of [
        [makeTree(withoutRoot), "missing Lean root"],
        [
          makeTree({ ...complete, [root]: "import proofseam.Missing" }),
          "missing Lean import",
        ],
        [
          makeTree({ ...complete, [root]: "import A -- hi" }),
          "unresolved Lean import",
        ],
        [makeTree(moduleFiles), "unresolved Rust module"],
        [
          makeTree({
            ...moduleFiles,
            [dir + "helper.rs"]: "",
            [dir + "helper/mod.rs"]: "",
          }),
          "unresolved Rust module",
        ],
        [
          { ...link, symlinks: new Set([manifest]) },
          "symlinked Cargo manifest",
        ],
        [
          makeTree({
            ...complete,
            [target]: '#[path="other.rs"] mod custom;',
            [dir + "other.rs"]: "mod child;",
            [dir + "other/child.rs"]: "",
            [dir + "child.rs"]: "",
          }),
          "ambiguous Rust module base",
        ],
        [makeTree({ ...complete, [target]: "mod café;" }), "opaque Rust input"],
        [
          makeTree({ ...complete, [target]: "mod outer { mod child; }" }),
          "opaque Rust input",
        ],
        [
          makeTree({
            ...complete,
            [target]: 'include_str /* gap */ ! { "unknown" }',
          }),
          "unresolved include",
        ],
      ] as const) {
        const plan = planFor(tree);
        assert.deepStrictEqual(plan.ids, ALL_SHARDS, reason);
        assert.isTrue(plan.fullFormal, reason);
        assert.include(plan.reason ?? "", reason);
        assert.isUndefined(plan.formalTargets);
      }
    })
);

it.effect(
  "follows Rust module directories past decoy siblings at every depth",
  () =>
    Effect.sync(() => {
      const dir = "rust/proofseam-core/examples/";
      const targetFile = dir + "sdf_eval.rs";
      const sdf = "packages/core/src/realize/sdf-equiv.mbt.test.ts";
      for (const [prefix, name] of [
        ["outer/", "lib"],
        ["outer/", "main"],
        ["outer/one/two/", "lib"],
        ["outer/one/two/", "main"],
        ["", "mod"],
      ] as const) {
        const parent = dir + prefix;
        const child = parent + name + "/child.rs";
        const decoy = parent + "child.rs";
        const tree = makeTree({
          ...BASE_FILES,
          [targetFile]: name === "mod" ? "mod r#mod;" : "mod outer;",
          ...(prefix === "outer/one/two/"
            ? {
                [dir + "outer/mod.rs"]: "mod one;",
                [dir + "outer/one.rs"]: "mod two;",
              }
            : {}),
          ...(prefix === "" ? {} : { [parent + "mod.rs"]: `mod ${name};` }),
          [parent + name + ".rs"]: "mod child;",
          [child]: "pub const VALUE:u8=1;",
          [decoy]: "",
          "rust/proofseam-core/src/lib.rs": "",
          "lean/proofseam/sdf.lean": "",
        });
        const plan = selectPlan({
          files: [child],
          triggers: new Set(),
          context: { tree, suites: [makeSuite(sdf)] },
        });
        assert.isFalse(plan.fullFormal, plan.reason);
        assert.deepStrictEqual(plan.formalTargets, [sdf], child);
        const closure = rustTargetClosure({ tree, targetFile });
        assert.isTrue(closure.has(child), child);
        assert.isFalse(closure.has(decoy), decoy);
      }
    })
);
