import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import {
  computeCrateSpecHash,
  type CrateRustRealizationOutcome,
  extractQualifiedRustFunctionNames,
  leadingLeanImports,
  runCrateRustRealization,
  RustFunctionSignature,
  topoLeanModuleOrder,
  vecHarnessCargoToml,
} from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  cycleSig,
  manifest,
  sig,
  vec,
} from "./rust-crate-exec-test-helpers.ts";

const write = (root: string, rel: string, content: string) => {
  fs.mkdirSync(join(root, ...A.dropRight(Str.split("/")(rel), 1)), {
    recursive: true,
  });
  fs.writeFileSync(join(root, rel), content);
};

const mkWs = () => {
  const root = fs.mkdtempSync(join(tmpdir(), "ps-crate-exec-"));
  write(root, "Cargo.toml", '[package]\nname="my_crate"\nedition="2024"\n');
  write(
    root,
    "src/lib.rs",
    "#![no_std]\n#![forbid(unsafe_code)]\npub mod ops;\npub fn extra(x: u64) -> u64 { x }\n"
  );
  write(
    root,
    "src/ops.rs",
    "pub fn clamp_add(a: u64, b: u64, cap: u64) -> u64 {\n    let sum = a.saturating_add(b);\n    if sum < cap { sum } else { cap }\n}\n"
  );
  write(
    root,
    "lean/Spec.lean",
    "import Aeneas\ndef specClampAdd (a b cap : Nat) : Nat := min (a + b) cap\n"
  );
  write(
    root,
    "lean/Proof.lean",
    "import MyCrate\nimport Spec\ntheorem clamp_add_equiv : True := trivial\n"
  );
  return root;
};

const baseReq = (over: Record<string, unknown> = {}) => ({
  crateManifest: manifest,
  signatures: [sig],
  vectors: [vec()],
  aeneasModuleName: "MyCrate",
  ...over,
});

const dupManifest = {
  crateRoot: ".",
  crateName: "my_crate",
  edition: "2024" as const,
  targetFunctions: ["a::dup"],
  leanBundle: {
    specModulePath: "lean/Spec.lean",
    specModuleName: "Spec",
    theoremName: "dup_equiv",
    proofModulePath: "lean/Proof.lean",
    proofModuleName: "Proof",
  },
};

const dupSig = S.decodeSync(RustFunctionSignature)({
  rustPath: "a::dup",
  leanName: "specDup",
  params: [{ name: "a", type: { kind: "scalar", scalar: "u64" } }],
  returnType: { kind: "scalar", scalar: "u64" },
});

const mkDupWs = (inline: boolean) => {
  const root = fs.mkdtempSync(join(tmpdir(), "ps-crate-dup-"));
  write(root, "Cargo.toml", '[package]\nname="my_crate"\nedition="2024"\n');
  if (inline) {
    write(
      root,
      "src/lib.rs",
      "#![no_std]\n#![forbid(unsafe_code)]\nmod a {\n  pub fn dup(x: u64) -> u64 { x }\n}\nmod b {\n  pub fn dup(x: u64) -> u64 { x }\n}\n"
    );
  } else {
    write(
      root,
      "src/lib.rs",
      "#![no_std]\n#![forbid(unsafe_code)]\npub mod a;\npub mod b;\n"
    );
    write(root, "src/a.rs", "pub fn dup(x: u64) -> u64 { x }\n");
    write(root, "src/b.rs", "pub fn dup(x: u64) -> u64 { x }\n");
  }
  write(
    root,
    "lean/Spec.lean",
    "import Aeneas\ndef specDup (a : Nat) : Nat := a\n"
  );
  write(
    root,
    "lean/Proof.lean",
    "import MyCrate\nimport Spec\ntheorem dup_equiv : True := trivial\n"
  );
  return root;
};

const mkCycleWs = () => {
  const root = fs.mkdtempSync(join(tmpdir(), "ps-crate-cycle-"));
  write(root, "Cargo.toml", '[package]\nname="my_crate"\nedition="2024"\n');
  write(
    root,
    "src/lib.rs",
    "#![no_std]\n#![forbid(unsafe_code)]\npub fn f(x: u64) -> u64 { x }\n"
  );
  write(
    root,
    "lean/H1.lean",
    "import Aeneas\nimport H2\ndef h1 (a : Nat) : Nat := a\n"
  );
  write(
    root,
    "lean/H2.lean",
    "import Aeneas\nimport H1\ndef h2 (a : Nat) : Nat := a\n"
  );
  write(
    root,
    "lean/Spec.lean",
    "import Aeneas\nimport H1\ndef specF (a : Nat) : Nat := a\n"
  );
  write(
    root,
    "lean/Proof.lean",
    "import MyCrate\nimport Spec\ntheorem f_equiv : True := trivial\n"
  );
  return root;
};

const cycleManifest = {
  crateRoot: ".",
  crateName: "my_crate",
  edition: "2024" as const,
  targetFunctions: ["f"],
  leanBundle: {
    specModulePath: "lean/Spec.lean",
    specModuleName: "Spec",
    theoremName: "f_equiv",
    proofModulePath: "lean/Proof.lean",
    proofModuleName: "Proof",
    helperModules: [
      { path: "lean/H1.lean", moduleName: "H1" },
      { path: "lean/H2.lean", moduleName: "H2" },
    ],
  },
};

const withRoot = <A0>(
  root: string,
  use: () => Effect.Effect<A0>
): Effect.Effect<A0> =>
  use().pipe(
    Effect.ensuring(
      Effect.sync(() => fs.rmSync(root, { recursive: true, force: true }))
    )
  );

describe("rust crate realization validation", () => {
  it.effect(
    "rejects signature, vector, coverage, path, and axiom violations",
    () =>
      Effect.gen(function* () {
        const root = mkWs();
        yield* withRoot(root, () =>
          Effect.gen(function* () {
            const rejectedReason = (out: CrateRustRealizationOutcome) => {
              expect(out._tag).toBe("Rejected");
              return out._tag === "Rejected" ? out : undefined;
            };
            const missing = rejectedReason(
              yield* runCrateRustRealization({
                workspaceRoot: root,
                request: baseReq({ signatures: [], vectors: [] }),
              })
            );
            expect(missing?.reason).toContain("bijection");
            const dup = rejectedReason(
              yield* runCrateRustRealization({
                workspaceRoot: root,
                request: baseReq({ signatures: [sig, sig], vectors: [] }),
              })
            );
            expect(dup?.reason).toContain("Duplicate");
            const range = rejectedReason(
              yield* runCrateRustRealization({
                workspaceRoot: root,
                request: baseReq({
                  vectors: [vec("18446744073709551616")],
                }),
              })
            );
            expect(range?.reason).toContain("out of range");
            const strict = rejectedReason(
              yield* runCrateRustRealization({
                workspaceRoot: root,
                request: baseReq({ coveragePolicy: "strict", vectors: [] }),
              })
            );
            expect(strict?.stage).toBe("coverage");
            expect(strict?.coverage?.uncoveredFunctions.length).toBeGreaterThan(
              0
            );
            for (const allowedAxioms of [
              ["sorryAx"],
              ["Custom.ax"],
              ["Classical.choice\n"],
              ["propext", "Lean.ofReduceBool"],
            ]) {
              const bad = rejectedReason(
                yield* runCrateRustRealization({
                  workspaceRoot: root,
                  request: baseReq({ allowedAxioms, vectors: [] }),
                })
              );
              expect(bad?.reason).toContain("Invalid request");
            }
            for (const over of [
              { crateRoot: "x/../k" },
              { crateRoot: ".." },
              { crateRoot: "./.." },
              { workspaceMemberPaths: ["m/../m"] },
            ]) {
              const bad = rejectedReason(
                yield* runCrateRustRealization({
                  workspaceRoot: root,
                  request: {
                    crateManifest: { ...dupManifest, ...over },
                    signatures: [dupSig],
                    vectors: [],
                    aeneasModuleName: "MyCrate",
                  },
                })
              );
              expect(bad?.reason).toContain("Invalid request");
            }
            for (const name of ["Spec", "Proof"]) {
              const bad = rejectedReason(
                yield* runCrateRustRealization({
                  workspaceRoot: root,
                  request: baseReq({ aeneasModuleName: name, vectors: [] }),
                })
              );
              expect(bad?.reason).toBe("Dup");
            }
          })
        );
      })
  );

  it.effect("rejects bundle cycles and keeps qualified coverage distinct", () =>
    Effect.gen(function* () {
      const cycleRoot = mkCycleWs();
      yield* withRoot(cycleRoot, () =>
        Effect.gen(function* () {
          const out = yield* runCrateRustRealization({
            workspaceRoot: cycleRoot,
            request: {
              crateManifest: cycleManifest,
              signatures: [cycleSig],
              vectors: [],
              aeneasModuleName: "MyCrate",
            },
          });
          expect(out._tag).toBe("Rejected");
          if (out._tag === "Rejected") {
            expect(out.stage).toBe("lean-proof");
            expect(out.reason).toContain("cycle");
            expect(out.reason).toContain("H1");
            expect(out.reason).toContain("H2");
          }
        })
      );
      for (const inline of [false, true]) {
        const dupRoot = mkDupWs(inline);
        yield* withRoot(dupRoot, () =>
          Effect.gen(function* () {
            const out = yield* runCrateRustRealization({
              workspaceRoot: dupRoot,
              request: {
                crateManifest: dupManifest,
                signatures: [dupSig],
                vectors: [],
                aeneasModuleName: "MyCrate",
                coveragePolicy: "strict",
              },
            });
            expect(out._tag).toBe("Rejected");
            if (out._tag === "Rejected") {
              expect(out.stage).toBe("coverage");
              expect(out.coverage?.definedFunctions).toStrictEqual([
                "a::dup",
                "b::dup",
              ]);
              expect(out.coverage?.uncoveredFunctions).toStrictEqual([
                "b::dup",
              ]);
              expect(out.reason).toContain("b::dup");
            }
          })
        );
      }
    })
  );

  it("extracts comments safely and provides deterministic crate helpers", () => {
    expect(
      extractQualifiedRustFunctionNames({
        code: A.join(
          [
            "mod a {",
            "  /* outer /* inner } */ still } */",
            "  // mod fake { }",
            "  pub fn dup<'a>(x: &'a u64) -> u64 { let _q = \"/* }\"; *x }",
            "}",
            "// pub fn ghost() {}",
            "mod b { pub fn dup(x: u64) -> u64 { let _c = '/'; x } }",
            "pub fn real() {}",
          ],
          "\n"
        ),
        modulePath: ["k"],
      })
    ).toStrictEqual(["k::a::dup", "k::b::dup", "k::real"]);
    expect(
      leadingLeanImports("import Foo'.Bar\nimport A'\ndef x := 1\n")
    ).toStrictEqual(["Foo'.Bar", "A'"]);
    expect(
      leadingLeanImports(
        "-- generated\n-- [crate]\nimport Aeneas\nimport Crate.Types\nopen Aeneas\nimport Late\n"
      )
    ).toStrictEqual(["Aeneas", "Crate.Types"]);
    const srcs = new Map([
      ["Crate.A", "-- generated\nimport Aeneas\nimport Crate.C\n"],
      ["Crate.B", "-- generated\nimport Aeneas\n"],
      ["Crate.C", "-- generated\nimport Aeneas\nimport Crate.B\n"],
    ]);
    const names = [...srcs.keys()];
    const deps = new Map(
      A.map(names, (n) => [n, leadingLeanImports(srcs.get(n) ?? "")] as const)
    );
    expect(topoLeanModuleOrder({ names, deps })).toStrictEqual({
      order: ["Crate.B", "Crate.C", "Crate.A"],
      cycle: [],
    });
    expect(
      vecHarnessCargoToml({ crateName: "my-crate", crateDir: "/tmp/my-crate" })
    ).toBe(
      '[workspace]\n[package]\nname = "vec_harness"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\nmy_crate = { package = "my-crate", path = "/tmp/my-crate" }\n'
    );
    const base = {
      crateSourceHash: Str.repeat(64)("a"),
      leanBundleHash: Str.repeat(64)("b"),
      extractionDigest: Str.repeat(64)("c"),
      signatures: [sig],
      vectors: [vec()],
      aeneasModuleName: "MyCrate",
      allowedAxioms: ["propext", "Classical.choice", "Quot.sound"],
      coveragePolicy: "strict",
    };
    const h1 = computeCrateSpecHash(base);
    expect(h1).toBe(computeCrateSpecHash(base));
    expect(computeCrateSpecHash({ ...base, vectors: [vec("4")] })).not.toBe(h1);
    expect(computeCrateSpecHash({ ...base, excludeCfgTest: true })).not.toBe(
      h1
    );
  });

  it.effect(
    "attributes retained path-dependency functions to their owner crate",
    () =>
      Effect.gen(function* () {
        const root = fs.mkdtempSync(join(tmpdir(), "ps-crate-leaves-"));
        const ns = "#![no_std]\n#![forbid(unsafe_code)]\n";
        const files = {
          "Cargo.toml":
            '[workspace]\nmembers = ["leaf-a", "leaf-b", "host-ffi"]\n',
          "leaf-a/Cargo.toml": '[package]\nname = "leaf-a"\nedition = "2024"\n',
          "leaf-a/src/lib.rs": `${ns}pub fn base(a: u64) -> u64 { a }\npub fn step(a: u64) -> u64 { a }\n`,
          "leaf-b/Cargo.toml":
            '[package]\nname = "leaf-b"\nedition = "2024"\n[dependencies]\nleaf-a = { path = "../leaf-a" }\n',
          "leaf-b/src/lib.rs": `${ns}use leaf_a::base;\npub fn step(a: u64) -> u64 { base(a) }\n`,
          "host-ffi/Cargo.toml":
            '[package]\nname = "host-ffi"\nedition = "2024"\n[lib]\ncrate-type = ["cdylib"]\n',
          "host-ffi/src/lib.rs": "use std::vec::Vec;\npub fn host() {}\n",
          "lean/Spec.lean":
            "import Aeneas\ndef specStep (a : Nat) : Nat := a\n",
          "lean/H1.lean":
            "import Aeneas\nimport H2\ndef h1 (a : Nat) : Nat := a\n",
          "lean/H2.lean":
            "import Aeneas\nimport H1\ndef h2 (a : Nat) : Nat := a\n",
          "lean/Proof.lean":
            "import LeafB\nimport Spec\ntheorem step_equiv : True := trivial\n",
        };
        for (const [rel, text] of Rec.toEntries(files)) write(root, rel, text);
        yield* withRoot(root, () =>
          Effect.gen(function* () {
            const out = yield* runCrateRustRealization({
              workspaceRoot: root,
              request: {
                crateManifest: {
                  crateRoot: "leaf-b",
                  crateName: "leaf-b",
                  edition: "2024",
                  targetFunctions: ["step"],
                  workspaceSubset: true,
                  leanBundle: {
                    ...cycleManifest.leanBundle,
                    theoremName: "step_equiv",
                  },
                },
                signatures: [
                  { ...cycleSig, rustPath: "step", leanName: "specStep" },
                ],
                vectors: [],
                aeneasModuleName: "LeafB",
                coveragePolicy: "strict",
              },
            });
            expect(out._tag).toBe("Rejected");
            if (out._tag === "Rejected") {
              expect(out.stage).toBe("coverage");
              expect(out.coverage?.definedFunctions).toStrictEqual([
                "leaf_a::base",
                "leaf_a::step",
                "step",
              ]);
              expect(out.coverage?.uncoveredFunctions).toStrictEqual([
                "leaf_a::base",
                "leaf_a::step",
              ]);
            }
          })
        );
      })
  );
});
