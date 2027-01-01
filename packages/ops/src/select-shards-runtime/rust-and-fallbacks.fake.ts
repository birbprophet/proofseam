import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import {
  ALL_SHARDS,
  deriveRuntimeDependents,
  runtimeSuitesForFile,
  rustTargetClosure,
  selectPlan,
  type SourceTree,
} from "../select-shards.ts";
import {
  BASE_FILES,
  makeTree,
  selectShardsRuntimeOps,
} from "./fixtures.fake.ts";

const { makeSuite } = selectShardsRuntimeOps;

export const runRustTokenBoundaries = () =>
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
  });

export const runIncompleteNativeFallbacks = () =>
  Effect.sync(() => {
    const root = "lean/proofseam/sdf.lean";
    const dir = "rust/proofseam-core/examples/";
    const target = dir + "sdf_eval.rs";
    const manifest = "rust/proofseam-core/Cargo.toml";
    const suite = makeSuite("packages/core/src/realize/sdf-equiv.mbt.test.ts");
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
      [{ ...link, symlinks: new Set([manifest]) }, "symlinked Cargo manifest"],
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
  });

export const runRustModuleDecoySiblings = () =>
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
  });
