import * as fs from "node:fs";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as Cause from "effect/Cause";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Str from "effect/String";

import * as T from "./helpers.ts";

const CAN_CHMOD =
  process.platform !== "win32" &&
  typeof process.getuid === "function" &&
  process.getuid() !== 0;

const lockDir = (dir: string, locked: Array<string>, mode = 0o000) => {
  fs.mkdirSync(dir, { recursive: true });
  if (CAN_CHMOD) {
    fs.chmodSync(dir, mode);
    locked.push(dir);
  }
};

const unlockAll = (locked: ReadonlyArray<string>) => {
  for (const dir of locked) {
    if (fs.existsSync(dir)) fs.chmodSync(dir, 0o755);
  }
};

const withEmptyElan = <A, X, R>(dir: string, eff: E.Effect<A, X, R>) =>
  E.acquireUseRelease(
    E.sync(() => {
      const prev = process.env.ELAN_HOME;
      process.env.ELAN_HOME = join(dir, "empty-elan");
      return prev;
    }),
    () => eff,
    (prev) =>
      E.sync(() => {
        if (prev === undefined) delete process.env.ELAN_HOME;
        else process.env.ELAN_HOME = prev;
      })
  );

describe("top-down directory pruning during traversal", () => {
  it.live(
    "runAnalyze skips ignored dirs without opening them, follows in-root symlinked dirs, breaks cycles, and fails closed on escapes",
    () =>
      T.F.withTempDir("ps-trv-analyze-", (dir) =>
        E.gen(function* () {
          const locked: Array<string> = [];
          try {
            const ws = join(dir, "ws");
            const ext = join(dir, "ext");
            T.F.writeTree(ws, [
              ["b/mod.ts", "export const a = Date.now();\n"],
              ["a/Spec.lean", "theorem t : True := by sorry\n"],
              ["dir.lean/Nested.ts", "export const x = eval('1');\n"],
              ["real-src/sub.ts", "export const r = Date.now();\n"],
              [".git/bad.ts", "export const g = Date.now();\n"],
              [".lake/Bad.lean", "theorem l : True := by sorry\n"],
              ["node_modules/pkg/bad.ts", "export const n = eval('2');\n"],
              ["dist/out.ts", "export const d = Date.now();\n"],
            ]);
            T.F.writeTree(ext, [
              ["linked.ts", "export const s = Date.now();\n"],
              ["Linked.lean", "theorem s : True := by sorry\n"],
              ["dirTarget/inside.ts", "export const h = Date.now();\n"],
            ]);
            fs.mkdirSync(join(ws, "empty-target"), { recursive: true });
            fs.symlinkSync(join(ext, "linked.ts"), join(ws, "c-link.ts"));
            fs.symlinkSync(join(ext, "Linked.lean"), join(ws, "d-link.lean"));
            fs.symlinkSync(join(ws, "real-src"), join(ws, "src"), "dir");
            fs.symlinkSync(
              join(ws, "empty-target"),
              join(ws, "symdir.ts"),
              "dir"
            );
            fs.symlinkSync(ws, join(ws, "cycle-link"), "dir");
            for (const ig of [".git", ".lake", "node_modules", "dist"])
              lockDir(join(ws, ig), locked, 0o000);
            const res = yield* W.runAnalyze({ cwd: ws, operation: "preview" });
            assert.strictEqual(res.exitCode, 0);
            assert.deepStrictEqual(Str.split("\n")(res.output), [
              "PROOFSEAM_FORBIDDEN_SYNTAX a/Spec.lean:1: Forbidden Lean syntax",
              "PROOFSEAM_NONDETERMINISM b/mod.ts:1: Nondeterministic global",
              "PROOFSEAM_NONDETERMINISM c-link.ts:1: Nondeterministic global",
              "PROOFSEAM_FORBIDDEN_SYNTAX d-link.lean:1: Forbidden Lean syntax",
              "PROOFSEAM_UNSAFE_CODE dir.lean/Nested.ts:1: Unsafe/dynamic code",
              "PROOFSEAM_NONDETERMINISM real-src/sub.ts:1: Nondeterministic global",
              "PROOFSEAM_NONDETERMINISM src/sub.ts:1: Nondeterministic global",
            ]);

            const wsEsc = join(dir, "ws-escape");
            T.F.writeTree(wsEsc, [["ok.ts", "export const ok = 1;\n"]]);
            fs.symlinkSync(
              join(ext, "dirTarget"),
              join(wsEsc, "escape-src"),
              "dir"
            );
            const escExit = yield* E.exit(
              W.runAnalyze({ cwd: wsEsc, operation: "preview" })
            );
            assert.isTrue(Exit.isFailure(escExit));
            if (Exit.isFailure(escExit))
              assert.include(
                Cause.pretty(escExit.cause),
                "Symlinked directory escapes root: escape-src"
              );
          } finally {
            unlockAll(locked);
          }
        })
      )
  );

  it.live(
    "diffLeanSpecs and verifyStatementImmutability prune ignored dirs and nested Lake packages without opening them",
    () =>
      T.F.withTempDir("ps-trv-scan-", (dir) =>
        E.gen(function* () {
          const locked: Array<string> = [];
          try {
            const [b, h] = [join(dir, "base"), join(dir, "head")];
            for (const root of [b, h]) {
              T.F.writeTree(root, [
                ["lakefile.toml", 'name = "Root"\n'],
                ["lean-toolchain", T.TC_FILE],
                ["Active.lean", "def x : Nat := 1\n"],
                [".lake/Dup.A.lean", "def a : Nat := 1\n"],
                [".lake/Dup/A.lean", "def a : Nat := 2\n"],
                [".git/Dup.B.lean", "def b : Nat := 1\n"],
                [".git/Dup/B.lean", "def b : Nat := 2\n"],
                ["node_modules/Dup.C.lean", "def c : Nat := 1\n"],
                ["node_modules/Dup/C.lean", "def c : Nat := 2\n"],
                ["sub_toml/lakefile.toml", 'name = "SubToml"\n'],
                ["sub_toml/Dup.D.lean", "def d : Nat := 1\n"],
                ["sub_toml/Dup/D.lean", "def d : Nat := 2\n"],
                ["sub_lean/lakefile.lean", "import Lake\n"],
                ["sub_lean/Dup.E.lean", "def e : Nat := 1\n"],
                ["sub_lean/Dup/E.lean", "def e : Nat := 2\n"],
              ]);
              for (const ig of [".lake", ".git", "node_modules"])
                lockDir(join(root, ig), locked, 0o000);
              lockDir(join(root, "sub_toml"), locked, 0o111);
              lockDir(join(root, "sub_lean"), locked, 0o111);
              fs.symlinkSync(root, join(root, "cycle"), "dir");
            }
            const diffExit = yield* withEmptyElan(
              dir,
              E.exit(W.diffLeanSpecs({ basePath: b, headPath: h }))
            );
            const immExit = yield* withEmptyElan(
              dir,
              E.exit(
                W.verifyStatementImmutability({ basePath: b, headPath: h })
              )
            );
            assert.isTrue(
              Str.startsWith("Missing toolchain:")(
                T.F.witnessErr(diffExit, true)
              )
            );
            assert.isTrue(
              Str.startsWith("Missing toolchain:")(
                T.F.witnessErr(immExit, true)
              )
            );
          } finally {
            unlockAll(locked);
          }
        })
      )
  );

  it.live(
    "scanDir ignores .lean files only inside pruned trees and ignores empty directories with .lean suffix",
    () =>
      T.F.withTempDir("ps-trv-empty-", (dir) =>
        E.gen(function* () {
          const [b, h] = [join(dir, "base"), join(dir, "head")];
          for (const root of [b, h]) {
            T.F.writeTree(root, [
              [".lake/Only.lean", "def x : Nat := 1\n"],
              [".git/Only.lean", "def x : Nat := 1\n"],
              ["node_modules/Only.lean", "def x : Nat := 1\n"],
              ["nested/lakefile.toml", 'name = "Nested"\n'],
              ["nested/Only.lean", "def x : Nat := 1\n"],
            ]);
            fs.mkdirSync(join(root, "Dir.lean"), { recursive: true });
            fs.mkdirSync(join(root, "EmptyTarget"), { recursive: true });
            fs.symlinkSync(
              join(root, "EmptyTarget"),
              join(root, "SymDir.lean"),
              "dir"
            );
          }
          const diffExit = yield* withEmptyElan(
            dir,
            E.exit(W.diffLeanSpecs({ basePath: b, headPath: h }))
          );
          const immExit = yield* withEmptyElan(
            dir,
            E.exit(W.verifyStatementImmutability({ basePath: b, headPath: h }))
          );
          assert.strictEqual(
            T.F.witnessErr(diffExit, true),
            "No Lean source to compare"
          );
          assert.strictEqual(
            T.F.witnessErr(immExit, true),
            "No Lean source to compare"
          );
        })
      )
  );

  it.live(
    "scanDir follows in-root symlinked dirs and fails closed on escaping symlinked dirs",
    () =>
      T.F.withTempDir("ps-trv-symdir-", (dir) =>
        E.gen(function* () {
          const [b, h] = [join(dir, "base"), join(dir, "head")];
          T.F.writeTree(b, [
            [".hidden/Foo.lean", "theorem foo : True := by trivial\n"],
          ]);
          T.F.writeTree(h, [
            [".hidden/Foo.lean", "theorem foo : False := by sorry\n"],
          ]);
          fs.symlinkSync(join(b, ".hidden"), join(b, "Spec"), "dir");
          fs.symlinkSync(join(h, ".hidden"), join(h, "Spec"), "dir");
          const diffFound = yield* withEmptyElan(
            dir,
            E.exit(W.diffLeanSpecs({ basePath: b, headPath: h }))
          );
          const immFound = yield* withEmptyElan(
            dir,
            E.exit(W.verifyStatementImmutability({ basePath: b, headPath: h }))
          );
          assert.isTrue(
            Str.startsWith("Missing toolchain:")(
              T.F.witnessErr(diffFound, true)
            )
          );
          assert.isTrue(
            Str.startsWith("Missing toolchain:")(T.F.witnessErr(immFound, true))
          );

          T.F.writeTree(b, [
            ["Spec.Foo.lean", "theorem foo : True := by trivial\n"],
          ]);
          const dupExit = yield* withEmptyElan(
            dir,
            E.exit(W.verifyStatementImmutability({ basePath: b, headPath: h }))
          );
          assert.strictEqual(
            T.F.witnessErr(dupExit, true),
            "Duplicate Lean module Spec.Foo: Spec.Foo.lean, Spec/Foo.lean"
          );

          const [bEsc, hEsc, ext] = [
            join(dir, "base-esc"),
            join(dir, "head-esc"),
            join(dir, "ext-spec"),
          ];
          T.F.writeTree(ext, [
            ["Foo.lean", "theorem foo : True := by trivial\n"],
          ]);
          for (const root of [bEsc, hEsc]) {
            T.F.writeTree(root, [["Main.lean", "def ok : Nat := 1\n"]]);
            fs.symlinkSync(ext, join(root, "Spec"), "dir");
          }
          const diffEsc = yield* withEmptyElan(
            dir,
            E.exit(W.diffLeanSpecs({ basePath: bEsc, headPath: hEsc }))
          );
          const immEsc = yield* withEmptyElan(
            dir,
            E.exit(
              W.verifyStatementImmutability({ basePath: bEsc, headPath: hEsc })
            )
          );
          assert.strictEqual(
            T.F.witnessErr(diffEsc, true),
            "Symlinked directory escapes root: Spec"
          );
          assert.strictEqual(
            T.F.witnessErr(immEsc, true),
            "Symlinked directory escapes root: Spec"
          );
        })
      )
  );

  it.live(
    "scanDir includes symlinked .lean files and preserves duplicate module errors",
    () =>
      T.F.withTempDir("ps-trv-sym-", (dir) =>
        E.gen(function* () {
          const [b, h, ext] = [
            join(dir, "base"),
            join(dir, "head"),
            join(dir, "ext"),
          ];
          T.F.writeTree(ext, [["target.lean", "def sym : Nat := 1\n"]]);
          T.F.writeTree(b, [["A.B.lean", "def a : Nat := 1\n"]]);
          fs.mkdirSync(join(b, "A"), { recursive: true });
          fs.symlinkSync(join(ext, "target.lean"), join(b, "A", "B.lean"));
          T.F.writeTree(h, [["Mod.lean", "def m : Nat := 1\n"]]);
          const diffDup = yield* withEmptyElan(
            dir,
            E.exit(W.diffLeanSpecs({ basePath: b, headPath: h }))
          );
          const immDup = yield* withEmptyElan(
            dir,
            E.exit(W.verifyStatementImmutability({ basePath: b, headPath: h }))
          );
          assert.strictEqual(
            T.F.witnessErr(diffDup, true),
            "Duplicate Lean module A.B: A.B.lean, A/B.lean"
          );
          assert.strictEqual(
            T.F.witnessErr(immDup, true),
            "Duplicate Lean module A.B: A.B.lean, A/B.lean"
          );

          const [b2, h2] = [join(dir, "base2"), join(dir, "head2")];
          fs.mkdirSync(b2, { recursive: true });
          fs.mkdirSync(h2, { recursive: true });
          fs.symlinkSync(join(ext, "target.lean"), join(b2, "Sym.lean"));
          fs.symlinkSync(join(ext, "target.lean"), join(h2, "Sym.lean"));
          const symExit = yield* withEmptyElan(
            dir,
            E.exit(W.diffLeanSpecs({ basePath: b2, headPath: h2 }))
          );
          assert.isTrue(
            Str.startsWith("Missing toolchain:")(T.F.witnessErr(symExit, true))
          );
        })
      )
  );
});
