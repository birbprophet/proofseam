import * as fs from "node:fs";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as Cause from "effect/Cause";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Str from "effect/String";

import { H, TC_FILE } from "./helpers.ts";

const {
  diffPaths: dP,
  eq,
  withElanHome: wEH,
  withTempDir: td,
  witnessErr: wE,
  writeTree: wt,
} = H;
const CAN_CHMOD =
  process.platform !== "win32" &&
  typeof process.getuid === "function" &&
  process.getuid() !== 0;
const md = (d: string) => fs.mkdirSync(d, { recursive: true });
const sy = (a: string, b: string, t?: "dir") => fs.symlinkSync(a, b, t);
const lk = (d: string, ls: Array<string>, m = 0o000) => {
  md(d);
  if (CAN_CHMOD) {
    fs.chmodSync(d, m);
    ls.push(d);
  }
};
const wLk = <A, X, R>(run: (ls: Array<string>) => E.Effect<A, X, R>) => {
  const ls: Array<string> = [];
  return E.ensuring(
    run(ls),
    E.sync(() => {
      for (const d of ls) if (fs.existsSync(d)) fs.chmodSync(d, 0o755);
    })
  );
};
const chk = (dir: string, b: string, h: string, exp: string, pfx = false) =>
  E.gen(function* () {
    const el = join(dir, "empty-elan");
    const [dEx, iEx] = yield* E.all(
      [
        wEH(el, E.exit(dP(b, h))),
        wEH(
          el,
          E.exit(W.verifyStatementImmutability({ basePath: b, headPath: h }))
        ),
      ],
      { concurrency: 2 }
    );
    for (const x of [dEx, iEx]) {
      const m = wE(x, true);
      if (pfx) assert.isTrue(Str.startsWith(exp)(m), m);
      else eq(m, exp);
    }
  });

describe("top-down directory pruning during traversal", () => {
  it.live(
    "runAnalyze prunes ignored dirs, follows in-root symlinks, breaks cycles, and rejects escapes",
    () =>
      td("ps-trv-analyze-", (d) =>
        wLk((ls) =>
          E.gen(function* () {
            const [ws, ext, esc] = [
              join(d, "ws"),
              join(d, "ext"),
              join(d, "ws-escape"),
            ];
            wt(ws, [
              ["b/mod.ts", "export const a = Date.now();\n"],
              ["a/Spec.lean", "theorem t : True := by sorry\n"],
              ["dir.lean/Nested.ts", "export const x = eval('1');\n"],
              ["real-src/sub.ts", "export const r = Date.now();\n"],
              [".git/bad.ts", "export const g = Date.now();\n"],
              [".lake/Bad.lean", "theorem l : True := by sorry\n"],
              ["node_modules/pkg/bad.ts", "export const n = eval('2');\n"],
              ["dist/out.ts", "export const d = Date.now();\n"],
            ]);
            wt(ext, [
              ["linked.ts", "export const s = Date.now();\n"],
              ["Linked.lean", "theorem s : True := by sorry\n"],
              ["dirTarget/inside.ts", "export const h = Date.now();\n"],
            ]);
            md(join(ws, "empty-target"));
            sy(join(ext, "linked.ts"), join(ws, "c-link.ts"));
            sy(join(ext, "Linked.lean"), join(ws, "d-link.lean"));
            sy(join(ws, "real-src"), join(ws, "src"), "dir");
            sy(join(ws, "empty-target"), join(ws, "symdir.ts"), "dir");
            sy(ws, join(ws, "cycle-link"), "dir");
            for (const ig of [".git", ".lake", "node_modules", "dist"])
              lk(join(ws, ig), ls);
            const res = yield* W.runAnalyze({ cwd: ws, operation: "preview" });
            eq(res.exitCode, 0);
            assert.deepStrictEqual(Str.split("\n")(res.output), [
              "PROOFSEAM_FORBIDDEN_SYNTAX a/Spec.lean:1: Forbidden Lean syntax",
              "PROOFSEAM_NONDETERMINISM b/mod.ts:1: Nondeterministic global",
              "PROOFSEAM_NONDETERMINISM c-link.ts:1: Nondeterministic global",
              "PROOFSEAM_FORBIDDEN_SYNTAX d-link.lean:1: Forbidden Lean syntax",
              "PROOFSEAM_UNSAFE_CODE dir.lean/Nested.ts:1: Unsafe/dynamic code",
              "PROOFSEAM_NONDETERMINISM real-src/sub.ts:1: Nondeterministic global",
              "PROOFSEAM_NONDETERMINISM src/sub.ts:1: Nondeterministic global",
            ]);
            wt(esc, [["ok.ts", "export const ok = 1;\n"]]);
            sy(join(ext, "dirTarget"), join(esc, "escape-src"), "dir");
            const ex = yield* E.exit(
              W.runAnalyze({ cwd: esc, operation: "preview" })
            );
            assert.isTrue(Exit.isFailure(ex));
            if (Exit.isFailure(ex))
              assert.include(
                Cause.pretty(ex.cause),
                "Symlinked directory escapes root: escape-src"
              );
          })
        )
      )
  );

  it.live(
    "prunes ignored dirs, nested Lake packages, and empty .lean directories",
    () =>
      td("ps-trv-scan-", (d) =>
        wLk((ls) =>
          E.gen(function* () {
            const [b, h, bE, hE] = [
              join(d, "base"),
              join(d, "head"),
              join(d, "be"),
              join(d, "he"),
            ];
            for (const r of [b, h]) {
              wt(r, [
                ["lakefile.toml", 'name = "Root"\n'],
                ["lean-toolchain", TC_FILE],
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
                lk(join(r, ig), ls);
              for (const s of ["sub_toml", "sub_lean"])
                lk(join(r, s), ls, 0o111);
              sy(r, join(r, "cycle"), "dir");
            }
            yield* chk(d, b, h, "Missing toolchain:", true);
            for (const r of [bE, hE]) {
              wt(r, [
                [".lake/Only.lean", "def x : Nat := 1\n"],
                [".git/Only.lean", "def x : Nat := 1\n"],
                ["node_modules/Only.lean", "def x : Nat := 1\n"],
                ["nested/lakefile.toml", 'name = "Nested"\n'],
                ["nested/Only.lean", "def x : Nat := 1\n"],
              ]);
              md(join(r, "Dir.lean"));
              md(join(r, "EmptyTarget"));
              sy(join(r, "EmptyTarget"), join(r, "SymDir.lean"), "dir");
            }
            yield* chk(d, bE, hE, "No Lean source to compare");
          })
        )
      )
  );

  it.live(
    "handles symlinked dirs, symlinked .lean files, duplicates, and escapes",
    () =>
      td("ps-trv-sym-", (d) =>
        E.gen(function* () {
          const [b, h, bE, hE, ext, b2, h2, b3, h3] = [
            join(d, "base"),
            join(d, "head"),
            join(d, "base-esc"),
            join(d, "head-esc"),
            join(d, "ext-spec"),
            join(d, "b2"),
            join(d, "h2"),
            join(d, "b3"),
            join(d, "h3"),
          ];
          wt(b, [[".hidden/Foo.lean", "theorem foo : True := by trivial\n"]]);
          wt(h, [[".hidden/Foo.lean", "theorem foo : False := by sorry\n"]]);
          sy(join(b, ".hidden"), join(b, "Spec"), "dir");
          sy(join(h, ".hidden"), join(h, "Spec"), "dir");
          yield* chk(d, b, h, "Missing toolchain:", true);
          wt(b, [["Spec.Foo.lean", "theorem foo : True := by trivial\n"]]);
          eq(
            wE(
              yield* wEH(
                join(d, "empty-elan"),
                E.exit(
                  W.verifyStatementImmutability({ basePath: b, headPath: h })
                )
              ),
              true
            ),
            "Duplicate Lean module Spec.Foo: Spec.Foo.lean, Spec/Foo.lean"
          );
          wt(ext, [
            ["Foo.lean", "theorem foo : True := by trivial\n"],
            ["target.lean", "def sym : Nat := 1\n"],
          ]);
          for (const r of [bE, hE]) {
            wt(r, [["Main.lean", "def ok : Nat := 1\n"]]);
            sy(ext, join(r, "Spec"), "dir");
          }
          yield* chk(d, bE, hE, "Symlinked directory escapes root: Spec");
          wt(b2, [["A.B.lean", "def a : Nat := 1\n"]]);
          md(join(b2, "A"));
          sy(join(ext, "target.lean"), join(b2, "A", "B.lean"));
          wt(h2, [["Mod.lean", "def m : Nat := 1\n"]]);
          yield* chk(
            d,
            b2,
            h2,
            "Duplicate Lean module A.B: A.B.lean, A/B.lean"
          );
          for (const x of [b3, h3]) {
            md(x);
            sy(join(ext, "target.lean"), join(x, "Sym.lean"));
          }
          assert.isTrue(
            Str.startsWith("Missing toolchain:")(
              wE(yield* wEH(join(d, "empty-elan"), E.exit(dP(b3, h3))), true)
            )
          );
        })
      )
  );
});
