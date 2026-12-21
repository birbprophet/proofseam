import { describe, expect, it } from "@effect/vitest";
import * as R from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Res from "effect/Result";

import {
  cycleSig,
  manifest,
  NS,
  PKG,
  withTempTreeEffect as tmp,
} from "./rust-crate-exec-test-helpers.ts";

const eq = <X>(a: X, b: X) => expect(a).toStrictEqual(b);
const is = (a: unknown, b: unknown) => expect(a).toBe(b);
const appManifest = (targetFunctions: ReadonlyArray<string>) => ({
  crateRoot: "app",
  crateName: "app",
  edition: "2024" as const,
  targetFunctions,
  workspaceSubset: true,
  excludeCfgTest: true,
  leanBundle: { ...manifest.leanBundle, theoremName: "run_equiv" },
});
const lean = {
  "lean/Spec.lean": "import Aeneas\ndef specRun (a : Nat) : Nat := a\n",
  "lean/Proof.lean":
    "import App\nimport Spec\ntheorem run_equiv : True := trivial\n",
};

describe("audit and verify share one crate scope", () => {
  it.effect(
    "agree on trimmed members and qualified functions across path-dep siblings",
    () =>
      tmp({
        prefix: "ps-crate-scope-",
        files: {
          "Cargo.toml":
            '[workspace]\nmembers = ["app", "crates/alpha", "crates/beta", "host"]\nresolver = "3"\n',
          "app/Cargo.toml": PKG({
            name: "app",
            extra: '[dependencies]\nleaf-a = { path = "../crates/alpha" }\n',
          }),
          "app/src/lib.rs": `${NS}pub mod ops;\nuse leaf_a::lift;\npub fn run(a: u64) -> u64 { lift(a) }\n#[cfg(test)]\nmod tests {\n  extern crate std;\n  fn hidden() {}\n}\n`,
          "app/src/ops.rs": "pub fn twice(a: u64) -> u64 { a }\n",
          "crates/alpha/Cargo.toml":
            '[package]\nname = \'leaf-a\'\nedition = "2024"\n[dependencies]\nleaf-b = { path = "../beta" }\n',
          "crates/alpha/src/lib.rs": `${NS}pub mod deep;\nuse leaf_b::base;\npub fn lift(a: u64) -> u64 { base(a) }\n`,
          "crates/alpha/src/deep/mod.rs": "pub fn inner(a: u64) -> u64 { a }\n",
          "crates/beta/Cargo.toml": PKG({ name: "leaf-b" }),
          "crates/beta/src/lib.rs": `${NS}pub fn base(a: u64) -> u64 { a }\n`,
          "host/Cargo.toml": PKG({ name: "host" }),
          "host/src/lib.rs": "use std::vec::Vec;\npub fn host() {}\n",
          ...lean,
        },
        fn: (root) =>
          E.gen(function* () {
            const audit = yield* R.auditRustCrate({
              cwd: root,
              crateDir: "app",
              trimWorkspace: true,
              excludeCfgTest: true,
            });
            const fns = [
              "leaf_a::deep::inner",
              "leaf_a::lift",
              "leaf_b::base",
              "ops::twice",
              "run",
            ];
            eq(
              [
                audit.verdict,
                audit.memberPaths,
                audit.functions,
                audit.targetFunctions,
              ],
              ["pass", ["app", "crates/alpha", "crates/beta"], fns, fns]
            );
            const cm = appManifest(audit.targetFunctions);
            const v = yield* E.fromResult(
              R.collectAndValidateRustCrate({
                workspaceRoot: root,
                manifest: cm,
                aeneasModuleName: "App",
              })
            );
            eq(v.memberPaths, audit.memberPaths);
            const scope = yield* E.fromResult(
              R.resolveCrateScope({
                crateRoot: "app",
                memberPaths: v.memberPaths,
                contents: v.contents,
                strippedContents: v.strippedContents,
                excludeCfgTest: true,
              })
            );
            eq(scope.qualifiedFunctions, audit.functions);
            const paths = yield* E.fromResult(
              R.crateFunctionPaths({
                scope,
                crateName: "app",
                ids: audit.targetFunctions,
              })
            );
            eq(R.charonIncludeArgs(paths), [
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
            is(
              Res.isFailure(
                R.crateFunctionPaths({
                  scope,
                  crateName: "app",
                  ids: ["leaf_c::ghost"],
                })
              ),
              true
            );
            const sigs = A.map(audit.targetFunctions, (rustPath, k) => ({
              ...cycleSig,
              rustPath,
              leanName: `spec${String(k)}`,
            }));
            const out = yield* R.runCrateRustRealization({
              workspaceRoot: root,
              request: {
                crateManifest: cm,
                signatures: sigs,
                vectors: [],
                aeneasModuleName: "App",
                coveragePolicy: "strict",
              },
              config: { cargoBinary: "/nonexistent/cargo" },
            });
            eq(
              out._tag === "Rejected"
                ? [out.stage, out.coverage?.definedFunctions]
                : [],
              ["toolchain", audit.targetFunctions]
            );
          }),
      })
  );

  it.effect(
    "fail closed when a main-crate module and dependency share a function id",
    () =>
      tmp({
        prefix: "ps-crate-collide-",
        files: {
          "Cargo.toml":
            '[workspace]\nmembers = ["app", "crates/alpha"]\nresolver = "3"\n',
          "app/Cargo.toml": PKG({
            name: "app",
            extra: '[dependencies]\nleaf-a = { path = "../crates/alpha" }\n',
          }),
          "app/src/lib.rs": `${NS}pub mod leaf_a;\npub fn run(a: u64) -> u64 { a }\n`,
          "app/src/leaf_a.rs": "pub fn base(a: u64) -> u64 { a }\n",
          "crates/alpha/Cargo.toml": PKG({ name: "leaf-a" }),
          "crates/alpha/src/lib.rs": `${NS}pub fn base(a: u64) -> u64 { a + 1 }\n`,
          ...lean,
        },
        fn: (root) =>
          E.gen(function* () {
            const iss =
              "Cross-owner function collision: leaf_a::base defined by crates app and crates/alpha";
            const audit = yield* R.auditRustCrate({
              cwd: root,
              crateDir: "app",
              trimWorkspace: true,
              excludeCfgTest: true,
            });
            eq([audit.verdict, audit.issues], ["rejected", [iss]]);
            const cm = appManifest(["leaf_a::base", "run"]);
            const v = yield* E.fromResult(
              R.collectAndValidateRustCrate({
                workspaceRoot: root,
                manifest: cm,
                aeneasModuleName: "App",
              })
            );
            eq(
              R.resolveCrateScope({
                crateRoot: "app",
                memberPaths: v.memberPaths,
                contents: v.contents,
                strippedContents: v.strippedContents,
                excludeCfgTest: true,
              }),
              Res.fail({
                _tag: "Collision",
                id: "leaf_a::base",
                owners: ["app", "crates/alpha"],
              })
            );
            const sigs = A.map(cm.targetFunctions, (rustPath) => ({
              ...cycleSig,
              rustPath,
            }));
            const out = yield* R.runCrateRustRealization({
              workspaceRoot: root,
              request: {
                crateManifest: cm,
                signatures: sigs,
                vectors: [],
                aeneasModuleName: "App",
                coveragePolicy: "strict",
              },
              config: { cargoBinary: "/nonexistent/cargo" },
            });
            eq(out._tag === "Rejected" ? [out.stage, out.reason] : [], [
              "validate",
              iss,
            ]);
          }),
      })
  );
});
