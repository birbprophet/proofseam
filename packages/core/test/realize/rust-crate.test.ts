import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { assert, describe, expect, it } from "@effect/vitest";
import {
  collectAndValidateRustCrate,
  LeanProofBundleSpec,
  RustCrateManifest,
  stripRustCfgTestItems,
  trimCargoWorkspaceToml,
  validateCrateCargoToml,
  validateCrateRustSource,
  validateLeanBundleSource,
} from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

const ok = <A, E>(r: Result.Result<A, E>): A =>
  Result.isSuccess(r) ? r.success : assert.fail(String(r.failure));

const NS = "#![no_std]\n#![forbid(unsafe_code)]\n";
const SPEC =
  "import Aeneas\ndef specClamp (a b cap : Nat) : Nat := min (a + b) cap\n";
const PROOF =
  "import MyCrate\nimport Spec\ntheorem clamp_equiv : True := trivial\n";

const CargoToml = (extra = "") =>
  `[package]\nname = "my_crate"\nedition = "2024"\n${extra}`;

const baseManifest = {
  crateRoot: ".",
  crateName: "my_crate",
  edition: "2024" as const,
  targetFunctions: ["clamp"] as [string, ...string[]],
  leanBundle: {
    specModulePath: "lean/Spec.lean",
    specModuleName: "Spec",
    theoremName: "clamp_equiv",
    proofModulePath: "lean/Proof.lean",
    proofModuleName: "Proof",
  },
};

const manifest = (over: Record<string, unknown> = {}): typeof baseManifest => ({
  ...baseManifest,
  ...(over as Partial<typeof baseManifest>),
});

const writeTree = (files: Record<string, string>) => {
  const root = fs.mkdtempSync(join(tmpdir(), "ps-crate-"));
  for (const [rel, text] of Rec.toEntries(files)) {
    const full = join(root, rel);
    fs.mkdirSync(join(full, ".."), { recursive: true });
    fs.writeFileSync(full, text);
  }
  return root;
};

const workspace = (
  lib = "pub fn clamp(a: u64, b: u64, cap: u64) -> u64 { a.saturating_add(b).min(cap) }\n"
) =>
  writeTree({
    "Cargo.toml": CargoToml(),
    "src/lib.rs": `${NS}${lib}`,
    "lean/Spec.lean": SPEC,
    "lean/Proof.lean": PROOF,
  });

describe("rust crate collection and validation", () => {
  it("collects deterministic content-addressed files and strips cfg(test) only when asked", () => {
    const root = workspace();
    const lib = `${NS}pub fn clamp(a: u64, b: u64, cap: u64) -> u64 { a.min(cap) }\n#[cfg(test)]\nmod tests { extern crate std; #[test] fn t() { std::println!("x"); } }\n`;
    try {
      const plain = ok(
        collectAndValidateRustCrate({
          workspaceRoot: root,
          manifest: manifest(),
          aeneasModuleName: "MyCrate",
        })
      );
      expect(plain.memberPaths).toStrictEqual(["."]);
      expect(A.map(plain.files, (f) => f.relativePath)).toStrictEqual([
        "Cargo.toml",
        "src/lib.rs",
      ]);
      expect(plain.strippedContents).toBeUndefined();
      const again = ok(
        collectAndValidateRustCrate({
          workspaceRoot: root,
          manifest: manifest(),
          aeneasModuleName: "MyCrate",
        })
      );
      expect(again.crateSourceHash).toBe(plain.crateSourceHash);
      expect(again.leanBundleHash).toBe(plain.leanBundleHash);
      fs.writeFileSync(join(root, "src/lib.rs"), lib);
      expect(
        Result.isFailure(
          collectAndValidateRustCrate({
            workspaceRoot: root,
            manifest: manifest(),
            aeneasModuleName: "MyCrate",
          })
        )
      ).toBe(true);
      const excluded = ok(
        collectAndValidateRustCrate({
          workspaceRoot: root,
          manifest: manifest({ excludeCfgTest: true }),
          aeneasModuleName: "MyCrate",
        })
      );
      expect(excluded.strippedContents?.get("src/lib.rs")).not.toContain(
        "cfg(test)"
      );
      expect(excluded.contents.get("src/lib.rs")).toBe(lib);
    } finally {
      fs.rmSync(root, { recursive: true, force: true });
    }
  });

  it("rejects malformed manifests, unsafe sources, and oversized or malformed crates", () => {
    const root = workspace();
    try {
      expect(
        Result.isFailure(
          collectAndValidateRustCrate({
            workspaceRoot: root,
            manifest: manifest({ targetFunctions: ["a", "a"] }),
            aeneasModuleName: "MyCrate",
          })
        )
      ).toBe(true);
      expect(
        Result.isFailure(
          collectAndValidateRustCrate({
            workspaceRoot: root,
            manifest: manifest({ edition: "2018" }),
            aeneasModuleName: "MyCrate",
          })
        )
      ).toBe(true);
      expect(
        Result.isFailure(
          S.decodeUnknownResult(RustCrateManifest)(
            { ...manifest(), extra: true },
            { onExcessProperty: "error" }
          )
        )
      ).toBe(true);
      expect(
        Result.isSuccess(S.decodeResult(RustCrateManifest)(manifest()))
      ).toBe(true);
      expect(
        Result.isSuccess(
          S.decodeResult(LeanProofBundleSpec)(manifest().leanBundle)
        )
      ).toBe(true);
      expect(
        Result.isFailure(
          collectAndValidateRustCrate({
            workspaceRoot: root,
            manifest: manifest({ maxFileBytes: 8 }),
            aeneasModuleName: "MyCrate",
          })
        )
      ).toBe(true);
      expect(
        validateCrateRustSource({
          src: `${NS}pub fn f() { unsafe {} }`,
          isCrateRoot: true,
          allowedExternCrates: [],
        })
      ).toBeDefined();
      expect(
        validateCrateRustSource({
          src: `${NS}pub fn f() -> u64 { 1 }`,
          isCrateRoot: true,
          allowedExternCrates: [],
        })
      ).toBeUndefined();
      expect(
        validateLeanBundleSource({
          src: "import Aeneas\nimport MyCrate\ntheorem t : True := trivial\n",
          allowedImports: new Set(["Aeneas", "MyCrate"]),
          requiredImports: ["Aeneas"],
        })
      ).toBeUndefined();
      expect(
        validateLeanBundleSource({
          src: "import Evil\ntheorem t : True := trivial\n",
          allowedImports: new Set(["Aeneas", "MyCrate"]),
        })
      ).toBeDefined();
    } finally {
      fs.rmSync(root, { recursive: true, force: true });
    }
  });

  it("validates Cargo.toml rules and trims workspace membership", () => {
    const rules = {
      expectedCrateName: "my_crate",
      expectedEdition: "2024" as const,
      allowedPathDeps: [],
      allowedExternalDeps: [{ name: "libm", exactVersion: "=0.2.16" }],
    };
    expect(
      Result.isSuccess(
        validateCrateCargoToml({
          ...rules,
          toml: CargoToml('[dependencies]\nlibm = "=0.2.16"\n'),
        })
      )
    ).toBe(true);
    expect(
      Result.isFailure(
        validateCrateCargoToml({
          ...rules,
          toml: CargoToml('[dependencies]\nlibm = "^0.2.16"\n'),
        })
      )
    ).toBe(true);
    expect(
      Result.isFailure(
        validateCrateCargoToml({
          ...rules,
          toml: CargoToml(
            '[dependencies]\nlibm = { git = "https://x.test/a" }\n'
          ),
        })
      )
    ).toBe(true);
    expect(
      stripRustCfgTestItems(
        `${NS}#[cfg(test)]\nmod tests {}\npub fn keep() {}\n`
      )
    ).toContain("pub fn keep() {}");
    const trimmed = trimCargoWorkspaceToml({
      toml: '[workspace]\nmembers = ["app", "extra"]\n[workspace.dependencies]\nlibm = "=0.2.16"\n',
      selectedPaths: ["app"],
    });
    expect(trimmed).toContain('members = ["app"]');
    expect(trimmed).toContain('libm = "=0.2.16"');
  });
});
