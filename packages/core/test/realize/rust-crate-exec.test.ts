import { describe, expect, it } from "@effect/vitest";
import * as R from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  cycleSig,
  LEAN_BUNDLE,
  manifest,
  NS,
  PKG,
  sig,
  vec,
  withTempTreeEffect as tmp,
} from "./rust-crate-exec-test-helpers.ts";

const eq = <X>(a: X, b: X) => expect(a).toStrictEqual(b);
const is = (a: unknown, b: unknown) => expect(a).toBe(b);
const base = (over: Record<string, unknown> = {}) => ({
  crateManifest: manifest,
  signatures: [sig],
  vectors: [vec()],
  aeneasModuleName: "MyCrate",
  ...over,
});
const dupM = {
  ...manifest,
  targetFunctions: ["a::dup"],
  leanBundle: { ...manifest.leanBundle, theoremName: "dup_equiv" },
};
const dupS = S.decodeSync(R.RustFunctionSignature)({
  rustPath: "a::dup",
  leanName: "specDup",
  params: [{ name: "a", type: { kind: "scalar", scalar: "u64" } }],
  returnType: { kind: "scalar", scalar: "u64" },
});
const cycM = {
  ...manifest,
  targetFunctions: ["f"],
  leanBundle: {
    ...manifest.leanBundle,
    theoremName: "f_equiv",
    helperModules: [
      { path: "lean/H1.lean", moduleName: "H1" },
      { path: "lean/H2.lean", moduleName: "H2" },
    ],
  },
};
const rej = (o: R.CrateRustRealizationOutcome) => {
  is(o._tag, "Rejected");
  return o._tag === "Rejected" ? o : undefined;
};
const run = (workspaceRoot: string, request: unknown) =>
  R.runCrateRustRealization({ workspaceRoot, request });
const ws = <A0>(
  files: Record<string, string>,
  fn: (r: string) => E.Effect<A0>
) => tmp({ prefix: "ps-crate-exec-", files, fn });

describe("rust crate realization validation", () => {
  it.effect(
    "rejects signature, vector, coverage, path, and axiom violations",
    () =>
      ws(
        {
          "Cargo.toml": PKG({ name: "my_crate" }),
          "src/lib.rs": `${NS}pub mod ops;\npub fn extra(x: u64) -> u64 { x }\n`,
          "src/ops.rs":
            "pub fn clamp_add(a: u64, b: u64, cap: u64) -> u64 {\n  let sum = a.saturating_add(b);\n  if sum < cap { sum } else { cap }\n}\n",
          ...LEAN_BUNDLE,
        },
        (root) =>
          E.gen(function* () {
            for (const [over, sub] of [
              [{ signatures: [], vectors: [] }, "bijection"],
              [{ signatures: [sig, sig], vectors: [] }, "Duplicate"],
              [{ vectors: [vec("18446744073709551616")] }, "out of range"],
              [{ allowedAxioms: ["sorryAx"], vectors: [] }, "Invalid request"],
              [
                { allowedAxioms: ["Custom.ax"], vectors: [] },
                "Invalid request",
              ],
              [
                { allowedAxioms: ["Classical.choice\n"], vectors: [] },
                "Invalid request",
              ],
              [
                {
                  allowedAxioms: ["propext", "Lean.ofReduceBool"],
                  vectors: [],
                },
                "Invalid request",
              ],
              [{ aeneasModuleName: "Spec", vectors: [] }, "Dup"],
              [{ aeneasModuleName: "Proof", vectors: [] }, "Dup"],
            ] as const) {
              const out = yield* run(root, base(over));
              expect(rej(out)?.reason).toContain(sub);
            }
            const sc = rej(
              yield* run(root, base({ coveragePolicy: "strict", vectors: [] }))
            );
            is(sc?.stage, "coverage");
            expect(sc?.coverage?.uncoveredFunctions.length).toBeGreaterThan(0);
            for (const over of [
              { crateRoot: "x/../k" },
              { crateRoot: ".." },
              { crateRoot: "./.." },
              { workspaceMemberPaths: ["m/../m"] },
            ]) {
              const out = yield* run(root, {
                crateManifest: { ...dupM, ...over },
                signatures: [dupS],
                vectors: [],
                aeneasModuleName: "MyCrate",
              });
              expect(rej(out)?.reason).toContain("Invalid request");
            }
          })
      )
  );

  it.effect("rejects bundle cycles and keeps qualified coverage distinct", () =>
    E.gen(function* () {
      yield* ws(
        {
          "Cargo.toml": PKG({ name: "my_crate" }),
          "src/lib.rs": `${NS}pub fn f(x: u64) -> u64 { x }\n`,
          "lean/H1.lean":
            "import Aeneas\nimport H2\ndef h1 (a : Nat) : Nat := a\n",
          "lean/H2.lean":
            "import Aeneas\nimport H1\ndef h2 (a : Nat) : Nat := a\n",
          "lean/Spec.lean":
            "import Aeneas\nimport H1\ndef specF (a : Nat) : Nat := a\n",
          "lean/Proof.lean":
            "import MyCrate\nimport Spec\ntheorem f_equiv : True := trivial\n",
        },
        (root) =>
          E.gen(function* () {
            const r = yield* run(root, {
              crateManifest: cycM,
              signatures: [cycleSig],
              vectors: [],
              aeneasModuleName: "MyCrate",
            });
            const out = rej(r);
            is(out?.stage, "lean-proof");
            for (const s of ["cycle", "H1", "H2"])
              expect(out?.reason).toContain(s);
          })
      );
      for (const inl of [false, true]) {
        const files = {
          "Cargo.toml": PKG({ name: "my_crate" }),
          "src/lib.rs": inl
            ? `${NS}mod a {\n  pub fn dup(x: u64) -> u64 { x }\n}\nmod b {\n  pub fn dup(x: u64) -> u64 { x }\n}\n`
            : `${NS}pub mod a;\npub mod b;\n`,
          ...(inl
            ? {}
            : {
                "src/a.rs": "pub fn dup(x: u64) -> u64 { x }\n",
                "src/b.rs": "pub fn dup(x: u64) -> u64 { x }\n",
              }),
          "lean/Spec.lean": "import Aeneas\ndef specDup (a : Nat) : Nat := a\n",
          "lean/Proof.lean":
            "import MyCrate\nimport Spec\ntheorem dup_equiv : True := trivial\n",
        };
        yield* ws(files, (root) =>
          E.gen(function* () {
            const r = yield* run(root, {
              crateManifest: dupM,
              signatures: [dupS],
              vectors: [],
              aeneasModuleName: "MyCrate",
              coveragePolicy: "strict",
            });
            const out = rej(r);
            eq(
              [
                out?.stage,
                out?.coverage?.definedFunctions,
                out?.coverage?.uncoveredFunctions,
              ],
              ["coverage", ["a::dup", "b::dup"], ["b::dup"]]
            );
            expect(out?.reason).toContain("b::dup");
          })
        );
      }
    })
  );

  it("extracts comments safely and provides deterministic crate helpers", () => {
    const code =
      "mod a {\n  /* outer /* inner } */ still } */\n  // mod fake { }\n  pub fn dup<'a>(x: &'a u64) -> u64 { let _q = \"/* }\"; *x }\n}\n// pub fn ghost() {}\nmod b { pub fn dup(x: u64) -> u64 { let _c = '/'; x } }\npub fn real() {}";
    eq(R.extractQualifiedRustFunctionNames({ code, modulePath: ["k"] }), [
      "k::a::dup",
      "k::b::dup",
      "k::real",
    ]);
    eq(R.leadingLeanImports("import Foo'.Bar\nimport A'\ndef x := 1\n"), [
      "Foo'.Bar",
      "A'",
    ]);
    eq(
      R.leadingLeanImports(
        "-- generated\n-- [crate]\nimport Aeneas\nimport Crate.Types\nopen Aeneas\nimport Late\n"
      ),
      ["Aeneas", "Crate.Types"]
    );
    const srcs = new Map([
      ["Crate.A", "-- generated\nimport Aeneas\nimport Crate.C\n"],
      ["Crate.B", "-- generated\nimport Aeneas\n"],
      ["Crate.C", "-- generated\nimport Aeneas\nimport Crate.B\n"],
    ]);
    const names = [...srcs.keys()];
    const deps = new Map(
      A.map(names, (n) => [n, R.leadingLeanImports(srcs.get(n) ?? "")] as const)
    );
    eq(R.topoLeanModuleOrder({ names, deps }), {
      order: ["Crate.B", "Crate.C", "Crate.A"],
      cycle: [],
    });
    is(
      R.vecHarnessCargoToml({
        crateName: "my-crate",
        crateDir: "/tmp/my-crate",
      }),
      '[workspace]\n[package]\nname = "vec_harness"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\nmy_crate = { package = "my-crate", path = "/tmp/my-crate" }\n'
    );
    const b = {
      crateSourceHash: Str.repeat(64)("a"),
      leanBundleHash: Str.repeat(64)("b"),
      extractionDigest: Str.repeat(64)("c"),
      signatures: [sig],
      vectors: [vec()],
      aeneasModuleName: "MyCrate",
      allowedAxioms: ["propext", "Classical.choice", "Quot.sound"],
      coveragePolicy: "strict",
    };
    const h1 = R.computeCrateSpecHash(b);
    is(h1, R.computeCrateSpecHash(b));
    expect(R.computeCrateSpecHash({ ...b, vectors: [vec("4")] })).not.toBe(h1);
    expect(R.computeCrateSpecHash({ ...b, excludeCfgTest: true })).not.toBe(h1);
  });

  it.effect(
    "attributes retained path-dependency functions to their owner crate",
    () =>
      ws(
        {
          "Cargo.toml":
            '[workspace]\nmembers = ["leaf-a", "leaf-b", "host-ffi"]\n',
          "leaf-a/Cargo.toml": PKG({ name: "leaf-a" }),
          "leaf-a/src/lib.rs": `${NS}pub fn base(a: u64) -> u64 { a }\npub fn step(a: u64) -> u64 { a }\n`,
          "leaf-b/Cargo.toml": PKG({
            name: "leaf-b",
            extra: '[dependencies]\nleaf-a = { path = "../leaf-a" }\n',
          }),
          "leaf-b/src/lib.rs": `${NS}use leaf_a::base;\npub fn step(a: u64) -> u64 { base(a) }\n`,
          "host-ffi/Cargo.toml": PKG({
            name: "host-ffi",
            extra: '[lib]\ncrate-type = ["cdylib"]\n',
          }),
          "host-ffi/src/lib.rs": "use std::vec::Vec;\npub fn host() {}\n",
          "lean/Spec.lean":
            "import Aeneas\ndef specStep (a : Nat) : Nat := a\n",
          "lean/H1.lean":
            "import Aeneas\nimport H2\ndef h1 (a : Nat) : Nat := a\n",
          "lean/H2.lean":
            "import Aeneas\nimport H1\ndef h2 (a : Nat) : Nat := a\n",
          "lean/Proof.lean":
            "import LeafB\nimport Spec\ntheorem step_equiv : True := trivial\n",
        },
        (root) =>
          E.gen(function* () {
            const r = yield* run(root, {
              crateManifest: {
                crateRoot: "leaf-b",
                crateName: "leaf-b",
                edition: "2024",
                targetFunctions: ["step"],
                workspaceSubset: true,
                leanBundle: { ...cycM.leanBundle, theoremName: "step_equiv" },
              },
              signatures: [
                { ...cycleSig, rustPath: "step", leanName: "specStep" },
              ],
              vectors: [],
              aeneasModuleName: "LeafB",
              coveragePolicy: "strict",
            });
            const out = rej(r);
            eq(
              [
                out?.stage,
                out?.coverage?.definedFunctions,
                out?.coverage?.uncoveredFunctions,
              ],
              [
                "coverage",
                ["leaf_a::base", "leaf_a::step", "step"],
                ["leaf_a::base", "leaf_a::step"],
              ]
            );
          })
      )
  );
});
