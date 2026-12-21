import * as fs from "node:fs";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import * as R from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as Res from "effect/Result";
import * as S from "effect/Schema";

import {
  NS,
  okRes,
  PKG,
  withTempTree as tmp,
} from "./rust-crate-exec-test-helpers.ts";

const eq = <X>(a: X, b: X) => expect(a).toStrictEqual(b);
const is = (a: unknown, b: unknown) => expect(a).toBe(b);
const baseM = {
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
const man = (over: Record<string, unknown> = {}) => ({
  ...baseM,
  ...(over as Partial<typeof baseM>),
});
const wsF = {
  "Cargo.toml": PKG({ name: "my_crate" }),
  "src/lib.rs": `${NS}pub fn clamp(a: u64, b: u64, cap: u64) -> u64 { a.saturating_add(b).min(cap) }\n`,
  "lean/Spec.lean":
    "import Aeneas\ndef specClamp (a b cap : Nat) : Nat := min (a + b) cap\n",
  "lean/Proof.lean":
    "import MyCrate\nimport Spec\ntheorem clamp_equiv : True := trivial\n",
};
const srcV = (body: string) =>
  R.validateCrateRustSource({
    src: `${NS}${body}`,
    isCrateRoot: true,
    allowedExternCrates: [],
  });
const leanV = (src: string, requiredImports?: ReadonlyArray<string>) =>
  R.validateLeanBundleSource({
    src,
    allowedImports: new Set(["Aeneas", "MyCrate"]),
    ...(requiredImports ? { requiredImports } : {}),
  });

describe("rust crate collection and validation", () => {
  it("collects deterministic content-addressed files and strips cfg(test) only when asked", () =>
    tmp({
      prefix: "ps-crate-",
      files: wsF,
      fn: (root) => {
        const col = (m = man()) =>
          R.collectAndValidateRustCrate({
            workspaceRoot: root,
            manifest: m,
            aeneasModuleName: "MyCrate",
          });
        const [p, ag] = [okRes(col()), okRes(col())];
        eq(
          [
            p.memberPaths,
            A.map(p.files, (f) => f.relativePath),
            p.strippedContents,
          ],
          [["."], ["Cargo.toml", "src/lib.rs"], undefined]
        );
        eq(
          [ag.crateSourceHash, ag.leanBundleHash],
          [p.crateSourceHash, p.leanBundleHash]
        );
        const lib = `${NS}pub fn clamp(a: u64, b: u64, cap: u64) -> u64 { a.min(cap) }\n#[cfg(test)]\nmod tests { extern crate std; #[test] fn t() { std::println!("x"); } }\n`;
        fs.writeFileSync(join(root, "src/lib.rs"), lib);
        is(Res.isFailure(col()), true);
        const ex = okRes(col(man({ excludeCfgTest: true })));
        expect(ex.strippedContents?.get("src/lib.rs")).not.toContain(
          "cfg(test)"
        );
        is(ex.contents.get("src/lib.rs"), lib);
      },
    }));

  it("rejects malformed manifests, unsafe sources, and oversized or malformed crates", () =>
    tmp({
      prefix: "ps-crate-",
      files: wsF,
      fn: (root) => {
        for (const bad of [
          { targetFunctions: ["a", "a"] },
          { edition: "2018" },
          { maxFileBytes: 8 },
        ])
          is(
            Res.isFailure(
              R.collectAndValidateRustCrate({
                workspaceRoot: root,
                manifest: man(bad),
                aeneasModuleName: "MyCrate",
              })
            ),
            true
          );
        is(
          Res.isFailure(
            S.decodeUnknownResult(R.RustCrateManifest)(
              { ...man(), extra: true },
              { onExcessProperty: "error" }
            )
          ),
          true
        );
        is(Res.isSuccess(S.decodeResult(R.RustCrateManifest)(man())), true);
        is(
          Res.isSuccess(
            S.decodeResult(R.LeanProofBundleSpec)(man().leanBundle)
          ),
          true
        );
        expect(srcV("pub fn f() { unsafe {} }")).toBeDefined();
        expect(srcV("pub fn f() -> u64 { 1 }")).toBeUndefined();
        expect(
          leanV(
            "import Aeneas\nimport MyCrate\ntheorem t : True := trivial\n",
            ["Aeneas"]
          )
        ).toBeUndefined();
        expect(
          leanV("import Evil\ntheorem t : True := trivial\n")
        ).toBeDefined();
      },
    }));

  it("validates Cargo.toml rules and trims workspace membership", () => {
    const rules = {
      expectedCrateName: "my_crate",
      expectedEdition: "2024" as const,
      allowedPathDeps: [],
      allowedExternalDeps: [{ name: "libm", exactVersion: "=0.2.16" }],
    };
    for (const [dep, ok] of [
      ['libm = "=0.2.16"', true],
      ['libm = "^0.2.16"', false],
      ['libm = { git = "https://x.test/a" }', false],
    ] as const)
      is(
        Res.isSuccess(
          R.validateCrateCargoToml({
            ...rules,
            toml: PKG({ name: "my_crate", extra: `[dependencies]\n${dep}\n` }),
          })
        ),
        ok
      );
    expect(
      R.stripRustCfgTestItems(
        `${NS}#[cfg(test)]\nmod tests {}\npub fn keep() {}\n`
      )
    ).toContain("pub fn keep() {}");
    const tr = R.trimCargoWorkspaceToml({
      toml: '[workspace]\nmembers = ["app", "extra"]\n[workspace.dependencies]\nlibm = "=0.2.16"\n',
      selectedPaths: ["app"],
    });
    expect(tr).toContain('members = ["app"]');
    expect(tr).toContain('libm = "=0.2.16"');
  });
});
