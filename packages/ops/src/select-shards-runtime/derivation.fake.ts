import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import {
  deriveRuntimeDependents,
  leanImportClosure,
  runtimeSuitesForFile,
  rustTargetClosure,
  selectPlan,
} from "../select-shards.ts";
import {
  BASE_FILES,
  makeTree,
  selectShardsRuntimeOps,
} from "./fixtures.fake.ts";

const { makeSuite } = selectShardsRuntimeOps;

export const runDerivesRuntimeDependents = () =>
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
    const coverageDrop = "packages/core/src/contract/coverage-drop.mbt.test.ts";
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
      "packages/ops/src/tcb-manifest-guard/tcb.manifest.json": JSON.stringify({
        files: [{ path: "packages/core/src/verifier/sample.ts" }],
      }),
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
    assert.isTrue(arenaClosure.has("rust/proofseam-kcheck-core/src/limits.rs"));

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
  });
