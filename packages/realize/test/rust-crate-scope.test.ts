import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import {
  auditRustCrate,
  charonIncludeArgs,
  collectAndValidateRustCrate,
  crateFunctionPaths,
  expectedStatement,
  resolveCrateScope,
  runCrateRustRealization,
  vecHarnessCall,
  vecHarnessCargoToml,
} from "@proofseam/realize";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { cycleSig, manifest } from "./rust-crate-exec-test-helpers.ts";

const write = (root: string, rel: string, content: string) => {
  fs.mkdirSync(join(root, ...A.dropRight(Str.split("/")(rel), 1)), {
    recursive: true,
  });
  fs.writeFileSync(join(root, rel), content);
};

describe("audit and verify share one crate scope", () => {
  it.effect(
    "agree on trimmed members and qualified functions across path-dep siblings",
    () =>
      Effect.gen(function* () {
        const root = fs.realpathSync(
          fs.mkdtempSync(join(tmpdir(), "ps-crate-scope-"))
        );
        const ns = "#![no_std]\n#![forbid(unsafe_code)]\n";
        const files = {
          "Cargo.toml":
            '[workspace]\nmembers = ["app", "crates/alpha", "crates/beta", "host"]\nresolver = "3"\n',
          "app/Cargo.toml":
            '[package]\nname = "app"\nedition = "2024"\n[dependencies]\nleaf-a = { path = "../crates/alpha" }\n',
          "app/src/lib.rs": `${ns}pub mod ops;\nuse leaf_a::lift;\npub fn run(a: u64) -> u64 { lift(a) }\n#[cfg(test)]\nmod tests {\n    extern crate std;\n    fn hidden() {}\n}\n`,
          "app/src/ops.rs": "pub fn twice(a: u64) -> u64 { a }\n",
          "crates/alpha/Cargo.toml":
            '[package]\nname = \'leaf-a\'\nedition = "2024"\n[dependencies]\nleaf-b = { path = "../beta" }\n',
          "crates/alpha/src/lib.rs": `${ns}pub mod deep;\nuse leaf_b::base;\npub fn lift(a: u64) -> u64 { base(a) }\n`,
          "crates/alpha/src/deep/mod.rs": "pub fn inner(a: u64) -> u64 { a }\n",
          "crates/beta/Cargo.toml":
            '[package]\nname = "leaf-b"\nedition = "2024"\n',
          "crates/beta/src/lib.rs": `${ns}pub fn base(a: u64) -> u64 { a }\n`,
          "host/Cargo.toml": '[package]\nname = "host"\nedition = "2024"\n',
          "host/src/lib.rs": "use std::vec::Vec;\npub fn host() {}\n",
          "lean/Spec.lean": "import Aeneas\ndef specRun (a : Nat) : Nat := a\n",
          "lean/Proof.lean":
            "import App\nimport Spec\ntheorem run_equiv : True := trivial\n",
        };
        for (const [rel, text] of Rec.toEntries(files)) write(root, rel, text);
        try {
          const audit = yield* auditRustCrate({
            cwd: root,
            crateDir: "app",
            trimWorkspace: true,
            excludeCfgTest: true,
          });
          const members = ["app", "crates/alpha", "crates/beta"];
          const fns = [
            "leaf_a::deep::inner",
            "leaf_a::lift",
            "leaf_b::base",
            "ops::twice",
            "run",
          ];
          expect([
            audit.verdict,
            audit.memberPaths,
            audit.functions,
            audit.targetFunctions,
          ]).toStrictEqual(["pass", members, fns, fns]);
          const crateManifest = {
            crateRoot: "app",
            crateName: "app",
            edition: "2024" as const,
            targetFunctions: audit.targetFunctions,
            workspaceSubset: true,
            excludeCfgTest: true,
            leanBundle: {
              ...manifest.leanBundle,
              theoremName: "run_equiv",
            },
          };
          const validated = Result.getOrUndefined(
            collectAndValidateRustCrate({
              workspaceRoot: root,
              manifest: crateManifest,
              aeneasModuleName: "App",
            })
          );
          expect(validated?.memberPaths).toStrictEqual(audit.memberPaths);
          const scope = yield* Effect.fromResult(
            resolveCrateScope({
              crateRoot: "app",
              memberPaths: validated?.memberPaths ?? [],
              contents: validated?.contents ?? new Map(),
              strippedContents: validated?.strippedContents,
              excludeCfgTest: true,
            })
          );
          expect(scope.qualifiedFunctions).toStrictEqual(audit.functions);
          const paths = yield* Effect.fromResult(
            crateFunctionPaths({
              scope,
              crateName: "app",
              ids: audit.targetFunctions,
            })
          );
          expect(
            A.map(paths, (p) => [
              p.id,
              p.rustPath,
              p.leanName,
              p.owner.ownerPath,
              p.owner.ownerPackage,
              p.owner.main,
              p.owner.localPath,
            ])
          ).toStrictEqual([
            [
              "leaf_a::deep::inner",
              "leaf_a::deep::inner",
              "app.leaf_a.deep.inner",
              "crates/alpha",
              "leaf-a",
              false,
              "deep::inner",
            ],
            [
              "leaf_a::lift",
              "leaf_a::lift",
              "app.leaf_a.lift",
              "crates/alpha",
              "leaf-a",
              false,
              "lift",
            ],
            [
              "leaf_b::base",
              "leaf_b::base",
              "app.leaf_b.base",
              "crates/beta",
              "leaf-b",
              false,
              "base",
            ],
            [
              "ops::twice",
              "app::ops::twice",
              "app.ops.twice",
              "app",
              "app",
              true,
              "ops::twice",
            ],
            ["run", "app::run", "app.run", "app", "app", true, "run"],
          ]);
          expect(charonIncludeArgs(paths)).toStrictEqual([
            "--include",
            "leaf_a::deep::inner",
            "--include",
            "leaf_a::lift",
            "--include",
            "leaf_b::base",
            "--include",
            "app::ops::twice",
            "--include",
            "app::run",
          ]);
          const byId = new Map(A.map(paths, (p) => [p.id, p] as const));
          const base = byId.get("leaf_b::base");
          const run = byId.get("run");
          expect(
            vecHarnessCall({
              rustPath: base?.rustPath ?? "",
              renderedArgs: ["1u64"],
              returnType: "u64",
            })
          ).toBe("    let actual: u64 = leaf_b::base(1u64);");
          expect(
            vecHarnessCall({
              rustPath: run?.rustPath ?? "",
              renderedArgs: ["1u64"],
              returnType: "u64",
            })
          ).toBe("    let actual: u64 = app::run(1u64);");
          expect(
            vecHarnessCargoToml({
              crateName: "app",
              crateDir: "/w/app",
              ownerCrates: [
                { crateName: "leaf-b", crateDir: "/w/crates/beta" },
              ],
            })
          ).toContain(
            'app = { path = "/w/app" }\nleaf_b = { package = "leaf-b", path = "/w/crates/beta" }\n'
          );
          expect(
            expectedStatement({
              sig: {
                ...cycleSig,
                rustPath: "leaf_b::base",
                leanName: "specBase",
              },
              extracted: base?.leanName ?? "",
            })
          ).toContain("_root_.app.leaf_b.base");
          expect(
            Result.isFailure(
              crateFunctionPaths({
                scope,
                crateName: "app",
                ids: ["leaf_c::ghost"],
              })
            )
          ).toBe(true);
          const out = yield* runCrateRustRealization({
            workspaceRoot: root,
            request: {
              crateManifest,
              signatures: A.map(audit.targetFunctions, (rustPath, k) => ({
                ...cycleSig,
                rustPath,
                leanName: `spec${String(k)}`,
              })),
              vectors: [],
              aeneasModuleName: "App",
              coveragePolicy: "strict",
            },
            config: { cargoBinary: "/nonexistent/cargo" },
          });
          expect(out._tag).toBe("Rejected");
          if (out._tag === "Rejected") {
            expect(out.stage).toBe("toolchain");
            expect(out.coverage?.definedFunctions).toStrictEqual(
              audit.targetFunctions
            );
            expect(out.coverage?.uncoveredFunctions).toStrictEqual([]);
            expect(out.coverage?.missingProvenFunctions).toStrictEqual([]);
          }
        } finally {
          fs.rmSync(root, { recursive: true, force: true });
        }
      })
  );
  it.effect(
    "fail closed when a main-crate module and a retained dependency crate define the same function id",
    () =>
      Effect.gen(function* () {
        const root = fs.realpathSync(
          fs.mkdtempSync(join(tmpdir(), "ps-crate-collide-"))
        );
        const ns = "#![no_std]\n#![forbid(unsafe_code)]\n";
        const files = {
          "Cargo.toml":
            '[workspace]\nmembers = ["app", "crates/alpha"]\nresolver = "3"\n',
          "app/Cargo.toml":
            '[package]\nname = "app"\nedition = "2024"\n[dependencies]\nleaf-a = { path = "../crates/alpha" }\n',
          "app/src/lib.rs": `${ns}pub mod leaf_a;\npub fn run(a: u64) -> u64 { a }\n`,
          "app/src/leaf_a.rs": "pub fn base(a: u64) -> u64 { a }\n",
          "crates/alpha/Cargo.toml":
            '[package]\nname = "leaf-a"\nedition = "2024"\n',
          "crates/alpha/src/lib.rs": `${ns}pub fn base(a: u64) -> u64 { a + 1 }\n`,
          "lean/Spec.lean": "import Aeneas\ndef specRun (a : Nat) : Nat := a\n",
          "lean/Proof.lean":
            "import App\nimport Spec\ntheorem run_equiv : True := trivial\n",
        };
        for (const [rel, text] of Rec.toEntries(files)) write(root, rel, text);
        const issue =
          "Cross-owner function collision: leaf_a::base defined by crates app and crates/alpha";
        try {
          const audit = yield* auditRustCrate({
            cwd: root,
            crateDir: "app",
            trimWorkspace: true,
            excludeCfgTest: true,
          });
          expect([audit.verdict, audit.issues]).toStrictEqual([
            "rejected",
            [issue],
          ]);
          const crateManifest = {
            crateRoot: "app",
            crateName: "app",
            edition: "2024" as const,
            targetFunctions: ["leaf_a::base", "run"],
            workspaceSubset: true,
            excludeCfgTest: true,
            leanBundle: { ...manifest.leanBundle, theoremName: "run_equiv" },
          };
          const validated = yield* Effect.fromResult(
            collectAndValidateRustCrate({
              workspaceRoot: root,
              manifest: crateManifest,
              aeneasModuleName: "App",
            })
          );
          expect(
            resolveCrateScope({
              crateRoot: "app",
              memberPaths: validated.memberPaths,
              contents: validated.contents,
              strippedContents: validated.strippedContents,
              excludeCfgTest: true,
            })
          ).toStrictEqual(
            Result.fail({
              _tag: "Collision",
              id: "leaf_a::base",
              owners: ["app", "crates/alpha"],
            })
          );
          const out = yield* runCrateRustRealization({
            workspaceRoot: root,
            request: {
              crateManifest,
              signatures: A.map(crateManifest.targetFunctions, (rustPath) => ({
                ...cycleSig,
                rustPath,
              })),
              vectors: [],
              aeneasModuleName: "App",
              coveragePolicy: "strict",
            },
            config: { cargoBinary: "/nonexistent/cargo" },
          });
          expect(
            out._tag === "Rejected" ? [out.stage, out.reason] : []
          ).toStrictEqual(["validate", issue]);
        } finally {
          fs.rmSync(root, { recursive: true, force: true });
        }
      })
  );
});
