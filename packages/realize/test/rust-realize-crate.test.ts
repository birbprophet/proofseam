import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import {
  renderCrateAuditScript,
  runCrateRustRealization,
} from "@proofseam/realize";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

const write = (root: string, rel: string, content: string) => {
  fs.mkdirSync(join(root, ...A.dropRight(Str.split("/")(rel), 1)), {
    recursive: true,
  });
  fs.writeFileSync(join(root, rel), content);
};
const mkWs = (mutate = false) => {
  const root = fs.mkdtempSync(join(tmpdir(), "ps-crate-live-"));
  write(root, "Cargo.toml", '[package]\nname="clamp_crate"\nedition="2024"\n');
  write(
    root,
    "src/lib.rs",
    "#![no_std]\n#![forbid(unsafe_code)]\npub mod ops;\n"
  );
  write(
    root,
    "src/ops.rs",
    mutate
      ? "pub fn clamp_add(a: u64, b: u64, cap: u64) -> u64 {\n    let sum = a.saturating_add(b);\n    if sum < cap { cap } else { sum }\n}\n"
      : "pub fn clamp_add(a: u64, b: u64, cap: u64) -> u64 {\n    a.saturating_add(b).min(cap)\n}\n"
  );
  write(
    root,
    "lean/Spec.lean",
    A.join(
      [
        "import Aeneas",
        "namespace Spec",
        "open Aeneas.Std",
        "def clampAdd (a b cap : U64) : U64 := core.cmp.impls.OrdU64.min (core.num.U64.saturating_add a b) cap",
        "end Spec",
        "",
      ],
      "\n"
    )
  );
  write(
    root,
    "lean/Proof.lean",
    A.join(
      [
        "import Aeneas",
        "import Spec",
        "import ClampCrate",
        "open Aeneas.Std Result",
        "theorem clamp_add_equiv (a b cap : U64) :",
        "    clamp_crate.ops.clamp_add a b cap = ok (Spec.clampAdd a b cap) := by",
        "  unfold clamp_crate.ops.clamp_add Spec.clampAdd",
        "  simp [lift]",
        "",
      ],
      "\n"
    )
  );
  return root;
};
const mkTrueWs = () => {
  const root = mkWs(false);
  write(
    root,
    "lean/Proof.lean",
    A.join(
      [
        "import Aeneas",
        "import Spec",
        "import ClampCrate",
        "theorem clamp_add_equiv : True := trivial",
        "",
      ],
      "\n"
    )
  );
  return root;
};
const mkTopoWs = () => {
  const root = fs.mkdtempSync(join(tmpdir(), "ps-crate-topo-"));
  write(root, "Cargo.toml", '[package]\nname="clamp_crate"\nedition="2024"\n');
  write(
    root,
    "src/lib.rs",
    "#![no_std]\n#![forbid(unsafe_code)]\npub mod ops;\n"
  );
  write(
    root,
    "src/ops.rs",
    "pub fn clamp_add(a: u64, b: u64, cap: u64) -> u64 {\n    a.saturating_add(b).min(cap)\n}\n"
  );
  write(
    root,
    "lean/Zeta.lean",
    A.join(
      [
        "import Aeneas",
        "namespace ZetaHelper",
        "open Aeneas.Std",
        "def clampAdd (a b cap : U64) : U64 := core.cmp.impls.OrdU64.min (core.num.U64.saturating_add a b) cap",
        "end ZetaHelper",
        "",
      ],
      "\n"
    )
  );
  write(
    root,
    "lean/AlphaSpec.lean",
    A.join(
      [
        "import Aeneas",
        "import ZetaHelper",
        "namespace AlphaSpec",
        "open Aeneas.Std",
        "def clampAdd (a b cap : U64) : U64 := ZetaHelper.clampAdd a b cap",
        "end AlphaSpec",
        "",
      ],
      "\n"
    )
  );
  write(
    root,
    "lean/Proof.lean",
    A.join(
      [
        "import Aeneas",
        "import AlphaSpec",
        "import ClampCrate",
        "open Aeneas.Std Result",
        "theorem clamp_add_equiv (a b cap : U64) :",
        "    clamp_crate.ops.clamp_add a b cap = ok (AlphaSpec.clampAdd a b cap) := by",
        "  unfold clamp_crate.ops.clamp_add AlphaSpec.clampAdd ZetaHelper.clampAdd",
        "  simp [lift]",
        "",
      ],
      "\n"
    )
  );
  return root;
};
const mkSubsetWs = () => {
  const root = fs.mkdtempSync(join(tmpdir(), "ps-crate-subset-"));
  write(
    root,
    "Cargo.toml",
    A.join(
      [
        "[workspace]",
        'resolver = "2"',
        "members = [",
        '  "target_crate",',
        '  "helper_crate",',
        '  "omitted_crate",',
        '  "binary_crate",',
        "]",
        'default-members = ["omitted_crate"]',
        "[profile.release]",
        "opt-level = 3",
        "",
      ],
      "\n"
    )
  );
  write(
    root,
    "target_crate/Cargo.toml",
    '[package]\nname = "subset_crate"\nedition = "2024"\n[dependencies]\nhelper_core = { path = "../helper_crate" }\n'
  );
  write(
    root,
    "target_crate/src/lib.rs",
    A.join(
      [
        "#![no_std]",
        "#![forbid(unsafe_code)]",
        "pub mod ops;",
        "pub struct Probe;",
        "impl Probe {",
        "  #[cfg(test)]",
        "  fn test_helper() {",
        "    use std::vec::Vec;",
        "    let _v: Vec<u8> = Vec::new();",
        "  }",
        "}",
        "#[cfg(test)]",
        "mod external_tests;",
        "#[cfg(test)]",
        "mod inline_tests {",
        "  extern crate std;",
        "  use std::string::String;",
        '  const TEXT: &str = "} #[cfg(test)]";',
        '  const RAW: &str = r##" } "# "##;',
        "  #[test]",
        "  fn nested() {",
        "    let _owned: String = String::new();",
        "    {}",
        "  }",
        "}",
        "",
      ],
      "\n"
    )
  );
  write(
    root,
    "target_crate/src/external_tests.rs",
    "extern crate std;\nuse std::vec::Vec;\n#[test]\nfn external_case() { let _v: Vec<u8> = Vec::new(); }\n"
  );
  write(
    root,
    "target_crate/src/ops.rs",
    "pub fn clamp_add(a: u64, b: u64, cap: u64) -> u64 {\n    a.saturating_add(b).min(cap)\n}\n"
  );
  write(
    root,
    "helper_crate/Cargo.toml",
    '[package]\nname = "helper_core"\nedition = "2024"\n'
  );
  write(
    root,
    "helper_crate/src/lib.rs",
    "#![no_std]\n#![forbid(unsafe_code)]\npub struct HelperMarker;\n"
  );
  write(
    root,
    "omitted_crate/Cargo.toml",
    '[package]\nname = "omitted_crate"\nedition = "2024"\nbuild = "build.rs"\n[lib]\ncrate-type = ["cdylib"]\n'
  );
  write(root, "omitted_crate/build.rs", "fn main() {}\n");
  write(root, "omitted_crate/src/lib.rs", 'pub extern "C" fn omitted() {}\n');
  write(
    root,
    "binary_crate/Cargo.toml",
    '[package]\nname = "binary_crate"\nedition = "2024"\n[[bin]]\nname = "binary_crate"\n'
  );
  write(
    root,
    "lean/Spec.lean",
    A.join(
      [
        "import Aeneas",
        "namespace Spec",
        "open Aeneas.Std",
        "def clampAdd (a b cap : U64) : U64 := core.cmp.impls.OrdU64.min (core.num.U64.saturating_add a b) cap",
        "end Spec",
        "",
      ],
      "\n"
    )
  );
  write(
    root,
    "lean/Proof.lean",
    A.join(
      [
        "import Aeneas",
        "import Spec",
        "import SubsetCrate",
        "open Aeneas.Std Result",
        "theorem clamp_add_equiv (a b cap : U64) :",
        "    subset_crate.ops.clamp_add a b cap = ok (Spec.clampAdd a b cap) := by",
        "  unfold subset_crate.ops.clamp_add Spec.clampAdd",
        "  simp [lift]",
        "",
      ],
      "\n"
    )
  );
  return root;
};
const mkDepWs = () => {
  const root = fs.mkdtempSync(join(tmpdir(), "ps-crate-dep-"));
  const ns = "#![no_std]\n#![forbid(unsafe_code)]\n";
  write(
    root,
    "Cargo.toml",
    '[workspace]\nresolver = "3"\nmembers = ["main_crate", "leaf_crate"]\n'
  );
  write(
    root,
    "main_crate/Cargo.toml",
    '[package]\nname = "dep_main"\nedition = "2024"\n[dependencies]\nleaf-a = { path = "../leaf_crate" }\n'
  );
  write(
    root,
    "main_crate/src/lib.rs",
    `${ns}pub fn top(a: u64, b: u64, cap: u64) -> u64 {\n    leaf_a::clamp_add(a, b, cap)\n}\n`
  );
  write(
    root,
    "leaf_crate/Cargo.toml",
    '[package]\nname = "leaf-a"\nedition = "2024"\n'
  );
  write(
    root,
    "leaf_crate/src/lib.rs",
    `${ns}pub fn clamp_add(a: u64, b: u64, cap: u64) -> u64 {\n    a.saturating_add(b).min(cap)\n}\n`
  );
  write(
    root,
    "lean/Spec.lean",
    A.join(
      [
        "import Aeneas",
        "namespace Spec",
        "open Aeneas.Std",
        "def clampAdd (a b cap : U64) : U64 := core.cmp.impls.OrdU64.min (core.num.U64.saturating_add a b) cap",
        "end Spec",
        "",
      ],
      "\n"
    )
  );
  write(
    root,
    "lean/Proof.lean",
    A.join(
      [
        "import Aeneas",
        "import Spec",
        "import DepMain",
        "open Aeneas.Std Result",
        "theorem dep_equiv (a b cap : U64) :",
        "    dep_main.leaf_a.clamp_add a b cap = ok (Spec.clampAdd a b cap) := by",
        "  unfold dep_main.leaf_a.clamp_add Spec.clampAdd",
        "  simp [lift]",
        "",
      ],
      "\n"
    )
  );
  return root;
};
const homeTool = (dir: string, name: string) => {
  const p = join(homedir(), dir, "bin", name);
  return fs.existsSync(p) ? p : name;
};
const elanTool = (name: string) => homeTool(".elan", name);
const leanEnv = (dir: string) => ({
  ...process.env,
  ELAN_TOOLCHAIN: "leanprover/lean4:v4.36.0",
  LEAN_PATH: dir,
});
const leanIn = (dir: string, args: ReadonlyArray<string>) =>
  spawnSync(elanTool("lean"), args, {
    cwd: dir,
    env: leanEnv(dir),
    encoding: "utf8",
  });
const auditFixture = (genSrc: string, specSrc: string) => {
  const dir = fs.mkdtempSync(join(tmpdir(), "ps-crate-audit-"));
  const mods: ReadonlyArray<readonly [string, string]> = [
    ["Gen", genSrc],
    ["Spec", specSrc],
    [
      "Proof",
      "import Gen\nimport Spec\ntheorem f_equiv : ∀ x : Nat, my_crate.f x = x := fun _ => rfl\n",
    ],
  ];
  for (const [m, src] of mods) {
    write(dir, `${m}.lean`, src);
    const c = leanIn(dir, [
      "-R",
      dir,
      "-o",
      join(dir, `${m}.olean`),
      join(dir, `${m}.lean`),
    ]);
    expect(c.status, `${m}: ${c.stderr}${c.stdout}`).toBe(0);
  }
  write(
    dir,
    "AuditRun.lean",
    renderCrateAuditScript({
      nonce: "n0",
      aeneasModuleName: "Gen",
      generatedModules: ["Gen"],
      crateNorm: "my_crate",
      proofModuleName: "Proof",
      theoremName: "f_equiv",
      allowedAxioms: ["propext", "Classical.choice", "Quot.sound"],
    })
  );
  const r = leanIn(dir, [join(dir, "AuditRun.lean")]);
  fs.rmSync(dir, { recursive: true, force: true });
  return { code: r.status, out: `${r.stdout}\n${r.stderr}` };
};
const nativeTool = (dir: string, name: string, main: string) => {
  const src = join(dir, `${name}.rs`);
  const out = join(dir, name);
  fs.writeFileSync(src, `fn main() {\n${main}\n}\n`);
  const c = spawnSync(homeTool(".cargo", "rustc"), ["-o", out, src], {
    cwd: dir,
    encoding: "utf8",
  });
  expect(c.status, `${c.stderr}${c.stdout}`).toBe(0);
  return out;
};
const ARGS = "let args: Vec<String> = std::env::args().skip(1).collect();";
const manifest = {
  crateRoot: ".",
  crateName: "clamp_crate",
  edition: "2024" as const,
  targetFunctions: ["ops::clamp_add"],
  leanBundle: {
    specModulePath: "lean/Spec.lean",
    specModuleName: "Spec",
    theoremName: "clamp_add_equiv",
    proofModulePath: "lean/Proof.lean",
    proofModuleName: "Proof",
  },
};
const sig = {
  rustPath: "ops::clamp_add",
  leanName: "Spec.clampAdd",
  params: [
    { name: "a", type: { kind: "scalar", scalar: "u64" } },
    { name: "b", type: { kind: "scalar", scalar: "u64" } },
    { name: "cap", type: { kind: "scalar", scalar: "u64" } },
  ],
  returnType: { kind: "scalar", scalar: "u64" },
};
const vectors = [
  {
    caseId: "small",
    fnName: "ops::clamp_add",
    args: ["1", "2", "10"],
    expected: "3",
  },
  {
    caseId: "cap",
    fnName: "ops::clamp_add",
    args: ["9", "9", "10"],
    expected: "10",
  },
  {
    caseId: "sat",
    fnName: "ops::clamp_add",
    args: ["18446744073709551615", "1", "18446744073709551615"],
    expected: "18446744073709551615",
  },
];
const req = (over: Record<string, unknown> = {}) => ({
  crateManifest: manifest,
  signatures: [sig],
  vectors,
  aeneasModuleName: "ClampCrate",
  ...over,
});

describe("rust crate exec e2e", () => {
  it("binds audited crate constants to Aeneas-extracted modules", () => {
    const good = auditFixture(
      "def my_crate.f (x : Nat) : Nat := x\n",
      "def specF (x : Nat) : Nat := x\n"
    );
    expect(good.out).toContain("DONE:n0");
    expect(good.code).toBe(0);
    const forged = auditFixture(
      "def genDummy : Nat := 0\n",
      "def my_crate.f (x : Nat) : Nat := x\n"
    );
    expect(forged.code).not.toBe(0);
    expect(forged.out).toContain(
      "crate constant not defined in Aeneas-extracted module: my_crate.f"
    );
    expect(forged.out).not.toContain("DONE:n0");
  });

  it.live("rejects aeneasModuleName that Aeneas did not generate", () =>
    Effect.gen(function* () {
      const root = mkWs(false);
      try {
        write(
          root,
          "lean/Proof.lean",
          "import Aeneas\nimport Spec\nimport Forged\ntheorem clamp_add_equiv : True := trivial\n"
        );
        const out = yield* runCrateRustRealization({
          workspaceRoot: root,
          request: req({ aeneasModuleName: "Forged" }),
        });
        expect(out._tag).toBe("Rejected");
        if (out._tag === "Rejected") {
          expect(out.stage).toBe("aeneas");
          expect(out.reason).toContain(
            "aeneasModuleName Forged is not an Aeneas-generated module (ClampCrate)"
          );
        }
      } finally {
        fs.rmSync(root, { recursive: true, force: true });
      }
    })
  );

  it.live("replays bundle modules with leanchecker", () =>
    Effect.gen(function* () {
      const root = mkWs(false);
      const bin = fs.mkdtempSync(join(tmpdir(), "ps-crate-chk-"));
      try {
        const log = join(bin, "calls.log");
        const real = elanTool("leanchecker");
        const logging = nativeTool(
          bin,
          "logging_checker",
          A.join(
            [
              ARGS,
              "use std::io::Write;",
              `let mut f = std::fs::OpenOptions::new().create(true).append(true).open(${JSON.stringify(log)}).unwrap();`,
              'writeln!(f, "{}", args.join(" ")).unwrap();',
              `let st = std::process::Command::new(${JSON.stringify(real)}).args(&args).status().unwrap();`,
              "std::process::exit(st.code().unwrap_or(1));",
            ],
            "\n"
          )
        );
        const ok = yield* runCrateRustRealization({
          workspaceRoot: root,
          request: req({ vectors: [] }),
          config: { leancheckerBinary: logging },
        });
        expect(ok._tag).toBe("Verified");
        if (ok._tag === "Verified") {
          expect(ok.leancheckerModules).toStrictEqual(["Spec", "Proof"]);
          expect(ok.toolchainProvenance.coherent).toBe(true);
          expect(ok.replayReport.fresh).toBe(false);
          expect(ok.replayReport.bounded).toBe(true);
          expect(ok.replayReport.modules.length).toBe(2);
        }
        const calls = Str.split("\n")(fs.readFileSync(log, "utf8"));
        expect(calls).toContain("Spec");
        expect(calls).toContain("Proof");
      } finally {
        fs.rmSync(root, { recursive: true, force: true });
        fs.rmSync(bin, { recursive: true, force: true });
      }
    })
  );

  it.live("forwards --fresh to leanchecker and reports bounded replay", () =>
    Effect.gen(function* () {
      const root = mkWs(false);
      const bin = fs.mkdtempSync(join(tmpdir(), "ps-crate-fresh-"));
      try {
        const log = join(bin, "calls.log");
        const stub = nativeTool(
          bin,
          "fresh_stub_checker",
          A.join(
            [
              ARGS,
              "use std::io::Write;",
              'if args.iter().any(|a| a == "__ProofseamProbe__") {',
              '  eprintln!("Could not find any oleans for: __ProofseamProbe__");',
              "  std::process::exit(1);",
              "}",
              `let mut f = std::fs::OpenOptions::new().create(true).append(true).open(${JSON.stringify(log)}).unwrap();`,
              'writeln!(f, "{}", args.join(" ")).unwrap();',
              "std::process::exit(0);",
            ],
            "\n"
          )
        );
        const freshOk = yield* runCrateRustRealization({
          workspaceRoot: root,
          request: req({
            vectors: [],
            freshReplay: true,
            maxReplayMs: 90_000,
          }),
          config: { leancheckerBinary: stub },
        });
        expect(freshOk._tag).toBe("Verified");
        if (freshOk._tag === "Verified") {
          expect(freshOk.toolchainProvenance.coherent).toBe(true);
          expect(freshOk.replayReport.fresh).toBe(true);
          expect(freshOk.replayReport.bounded).toBe(true);
          expect(
            A.every(freshOk.replayReport.modules, (m) => m.fresh && m.passed)
          ).toBe(true);
        }
        const freshCalls = Str.split("\n")(fs.readFileSync(log, "utf8"));
        expect(freshCalls).toContain("--fresh Spec");
        expect(freshCalls).toContain("--fresh Proof");
      } finally {
        fs.rmSync(root, { recursive: true, force: true });
        fs.rmSync(bin, { recursive: true, force: true });
      }
    })
  );

  it.live(
    "fails closed with CRATE_TOOLCHAIN_PROVENANCE_DRIFT when expectedToolchainPins mismatches live toolchain",
    () =>
      Effect.gen(function* () {
        const root = mkWs(false);
        try {
          const drifted = yield* runCrateRustRealization({
            workspaceRoot: root,
            request: req({ vectors: [] }),
            config: {
              expectedToolchainPins: {
                aeneasVersion: "nightly-2020.01.01-deadbee",
              },
            },
          });
          expect(drifted._tag).toBe("Rejected");
          if (drifted._tag === "Rejected") {
            expect(drifted.stage).toBe("toolchain");
            expect(drifted.reason).toContain("Toolchain provenance drift:");
            expect(
              A.some(
                drifted.diagnostics,
                (d) => d.code === "CRATE_TOOLCHAIN_PROVENANCE_DRIFT"
              )
            ).toBe(true);
          }
        } finally {
          fs.rmSync(root, { recursive: true, force: true });
        }
      })
  );

  it.live("fails closed when leanchecker replay fails", () =>
    Effect.gen(function* () {
      const root = mkWs(false);
      const bin = fs.mkdtempSync(join(tmpdir(), "ps-crate-chk-"));
      try {
        const tampered = nativeTool(
          bin,
          "tampered_checker",
          A.join(
            [
              ARGS,
              'if args.iter().any(|a| a == "__ProofseamProbe__") {',
              '  eprintln!("Could not find any oleans for: __ProofseamProbe__");',
              "  std::process::exit(1);",
              "}",
              'eprintln!("tampered replay");',
              "std::process::exit(1);",
            ],
            "\n"
          )
        );
        const bad = yield* runCrateRustRealization({
          workspaceRoot: root,
          request: req({ vectors: [] }),
          config: { leancheckerBinary: tampered },
        });
        expect(bad._tag).toBe("Rejected");
        if (bad._tag === "Rejected") {
          expect(bad.stage).toBe("lean-proof");
          expect(bad.reason).toContain("leanchecker replay failed (Spec)");
          expect(bad.reason).toContain("tampered replay");
        }
      } finally {
        fs.rmSync(root, { recursive: true, force: true });
        fs.rmSync(bin, { recursive: true, force: true });
      }
    })
  );

  it.live("verifies multi-file crate realization", () =>
    Effect.gen(function* () {
      const root = mkWs(false);
      try {
        const ok = yield* runCrateRustRealization({
          workspaceRoot: root,
          request: req(),
        });
        expect(ok._tag).toBe("Verified");
        if (ok._tag === "Verified") {
          expect(ok.crateSourceHash).toMatch(/^sha256:[a-f0-9]{64}$/);
          expect(ok.leanBundleHash).toMatch(/^sha256:[a-f0-9]{64}$/);
          expect(ok.extractionDigest).toMatch(/^sha256:[a-f0-9]{64}$/);
          expect(ok.crateSpecHash).toMatch(/^sha256:[a-f0-9]{64}$/);
          expect(ok.vectorsChecked).toBe(3);
          expect(ok.coverage.uncoveredFunctions.length).toBe(0);
          expect(ok.verifiedFunctions).toContain("ops::clamp_add");
        }
      } finally {
        fs.rmSync(root, { recursive: true, force: true });
      }
    })
  );

  it.live("realizes a workspace subset with cfg(test) items excluded", () =>
    Effect.gen(function* () {
      const root = mkSubsetWs();
      try {
        const subsetManifest = {
          ...manifest,
          crateRoot: "target_crate",
          crateName: "subset_crate",
          workspaceMemberPaths: ["helper_crate"],
          workspaceSubset: true,
          excludeCfgTest: true,
        };
        const out = yield* runCrateRustRealization({
          workspaceRoot: root,
          request: req({
            crateManifest: subsetManifest,
            aeneasModuleName: "SubsetCrate",
          }),
        });
        expect(out._tag).toBe("Verified");
        if (out._tag === "Verified") {
          expect(out.vectorsChecked).toBe(3);
          expect(out.coverage.definedFunctions).toStrictEqual([
            "ops::clamp_add",
          ]);
          expect(out.coverage.uncoveredFunctions).toStrictEqual([]);
        }
      } finally {
        fs.rmSync(root, { recursive: true, force: true });
      }
    })
  );

  it.live("rejects mutant crate at lean-proof stage", () =>
    Effect.gen(function* () {
      const root = mkWs(true);
      try {
        const mutant = yield* runCrateRustRealization({
          workspaceRoot: root,
          request: req(),
        });
        expect(mutant._tag).toBe("Rejected");
        if (mutant._tag === "Rejected") expect(mutant.stage).toBe("lean-proof");
      } finally {
        fs.rmSync(root, { recursive: true, force: true });
      }
    })
  );

  it.live("rejects concrete vector mismatch at vectors stage", () =>
    Effect.gen(function* () {
      const root = mkWs(false);
      try {
        const badVec = yield* runCrateRustRealization({
          workspaceRoot: root,
          request: req({
            vectors: [
              {
                caseId: "bad",
                fnName: "ops::clamp_add",
                args: ["1", "2", "10"],
                expected: "4",
              },
            ],
          }),
        });
        expect(badVec._tag).toBe("Rejected");
        if (badVec._tag === "Rejected") {
          expect(badVec.stage).toBe("vectors");
          expect(badVec.concreteDisagreements.length).toBeGreaterThan(0);
        }
      } finally {
        fs.rmSync(root, { recursive: true, force: true });
      }
    })
  );

  it.live("rejects unrelated audited theorem even with empty vectors", () =>
    Effect.gen(function* () {
      const root = mkTrueWs();
      try {
        const out = yield* runCrateRustRealization({
          workspaceRoot: root,
          request: req({ vectors: [] }),
        });
        expect(out._tag).toBe("Rejected");
        if (out._tag === "Rejected") {
          expect(out.stage).toBe("lean-proof");
          expect(out.reason).toContain("Statement mismatch");
          expect(out.reason).toContain("ops::clamp_add");
        }
      } finally {
        fs.rmSync(root, { recursive: true, force: true });
      }
    })
  );

  it.live("compiles bundle in dependency order beyond alphabetical", () =>
    Effect.gen(function* () {
      const root = mkTopoWs();
      try {
        const topoManifest = {
          ...manifest,
          leanBundle: {
            specModulePath: "lean/AlphaSpec.lean",
            specModuleName: "AlphaSpec",
            theoremName: "clamp_add_equiv",
            proofModulePath: "lean/Proof.lean",
            proofModuleName: "Proof",
            helperModules: [
              { path: "lean/Zeta.lean", moduleName: "ZetaHelper" },
            ],
          },
        };
        const topoSig = { ...sig, leanName: "AlphaSpec.clampAdd" };
        const out = yield* runCrateRustRealization({
          workspaceRoot: root,
          request: {
            crateManifest: topoManifest,
            signatures: [topoSig],
            vectors,
            aeneasModuleName: "ClampCrate",
          },
        });
        expect(out._tag).toBe("Verified");
        if (out._tag === "Verified") expect(out.vectorsChecked).toBe(3);
      } finally {
        fs.rmSync(root, { recursive: true, force: true });
      }
    })
  );
  it.live(
    "realizes a retained dependency-crate function through owner-qualified Charon, Lean, and vector paths",
    () =>
      Effect.gen(function* () {
        const root = mkDepWs();
        try {
          const depManifest = {
            ...manifest,
            crateRoot: "main_crate",
            crateName: "dep_main",
            targetFunctions: ["leaf_a::clamp_add"],
            workspaceMemberPaths: ["leaf_crate"],
            workspaceSubset: true,
            leanBundle: { ...manifest.leanBundle, theoremName: "dep_equiv" },
          };
          const out = yield* runCrateRustRealization({
            workspaceRoot: root,
            request: req({
              crateManifest: depManifest,
              signatures: [{ ...sig, rustPath: "leaf_a::clamp_add" }],
              vectors: [
                {
                  caseId: "dep",
                  fnName: "leaf_a::clamp_add",
                  args: ["9", "9", "10"],
                  expected: "10",
                },
              ],
              aeneasModuleName: "DepMain",
              coveragePolicy: "disclose",
            }),
          });
          expect(out._tag === "Rejected" ? out.reason : out._tag).toBe(
            "Verified"
          );
          if (out._tag === "Verified") {
            expect([
              out.vectorsChecked,
              out.verifiedFunctions,
              out.coverage.uncoveredFunctions,
            ]).toStrictEqual([1, ["leaf_a::clamp_add"], ["top"]]);
          }
        } finally {
          fs.rmSync(root, { recursive: true, force: true });
        }
      })
  );
});
