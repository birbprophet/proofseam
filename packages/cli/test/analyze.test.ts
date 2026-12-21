import * as fs from "node:fs";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import { ANALYZE_USAGE, AnalyzeReport } from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Ord from "effect/Order";
import * as T from "effect/String";

import * as H from "./cli-test-helpers.ts";

const rep = H.decJson(AnalyzeReport);
const base = H.decJson(C.BaselineManifest);
const az = (args: ReadonlyArray<string>, cwd: string) =>
  H.run(["analyze", ...args, "--cwd", cwd, "--json"]);
const rd = (r: string, f: string) => fs.readFileSync(join(r, f), "utf8");

describe("proofseam analyze", () => {
  it.effect(
    "previews findings without mutation and flags only tactic admits",
    () =>
      E.gen(function* () {
        const root = H.tree({
          "src/fn.ts": 'export const id = new Function("x", "return x");\n',
          "src/nd.ts": "export const now = () => Date.now();\n",
          "lean/Bad.lean": "theorem bad : True := by sorry\n",
          "lean/Bound.lean":
            "theorem bound : ∃ admit ramp, admit + ramp = ramp + admit := by\n  intro h\n  exact h\n",
        });
        const r = rep((yield* az(["--preview"], root)).output);
        H.deq(
          A.map(r.groupedByCode, (g) => g.code),
          [
            "PROOFSEAM_FORBIDDEN_SYNTAX",
            "PROOFSEAM_NONDETERMINISM",
            "PROOFSEAM_UNSAFE_CODE",
          ]
        );
        H.ok(r.ok && r.findings.length === 3);
        H.no(fs.existsSync(join(root, "proofseam-baseline.json")));
        const bad = yield* az(
          [],
          H.tree({
            "lean/Tactic.lean": "theorem t : False := by admit\n",
            "lean/Decreasing.lean":
              "def f : Nat → Nat | 0 => 0 | n + 1 => f (n + 1)\ndecreasing_by admit\n",
            "lean/Simp.lean": "theorem t : True := by\n  simp\n  admit\n",
          })
        );
        H.eq(bad.exitCode, 2);
        H.deq(
          A.map(rep(bad.output).findings, (f) => `${f.file}:${f.line}`),
          ["lean/Decreasing.lean:2", "lean/Simp.lean:3", "lean/Tactic.lean:1"]
        );
      })
  );

  it.effect(
    "plans and applies safe rewrites while rejecting unsafe forms",
    () =>
      E.gen(function* () {
        const root = H.tree({
          "src/fixable.ts":
            'export const id = new Function("x", "return x");\nexport const mkObj = Function("k", "return { key: k }");\nexport const sum = eval("1 + 2");\n',
          "src/unsafe.ts":
            'export const dyn = (code: string) => eval(code);\nexport const usesThis = new Function("return this");\nexport const now = () => Date.now();\n',
        });
        const dry = yield* az(["--fix", "--dry-run"], root);
        H.ok(dry.exitCode === 2 && rep(dry.output).fixes.length > 0);
        const app = yield* az(["--fix"], root);
        const r = rep(app.output);
        H.ok(app.exitCode === 2 && r.appliedFixes === 3);
        H.eq(
          rd(root, "src/fixable.ts"),
          "export const id = ((x) => x);\nexport const mkObj = ((k) => ({ key: k }));\nexport const sum = (1 + 2);\n"
        );
        H.no(A.some(r.findings, (f) => f.file === "src/fixable.ts"));
        const unsafe = [
          'export const f = new Function("return\\n42");\n',
          'export const f = new Function("return 010");\n',
          'export const f = new Function("a", "return delete a");\n',
          'export const x = globalThis.eval("({010: 1})");\n',
        ];
        const safe = [
          'export const f = new Function("return {a: 1}");\n',
          'export const f = new Function("return {let: 1}");\n',
          "export const f = new Function(\"return '\\\\\\\\1'\");\n",
        ];
        const files: Record<string, string> = {};
        A.forEach(unsafe, (s, i) => {
          files[`src/unsafe-${i}.mjs`] = s;
        });
        A.forEach(safe, (s, i) => {
          files[`src/safe-${i}.mjs`] = s;
        });
        const sr = rep(
          (yield* az(["--fix", "--dry-run"], H.tree(files))).output
        );
        H.deq(
          A.sort(
            A.map(sr.fixes, (f) => f.file),
            Ord.String
          ),
          A.map(safe, (_, i) => `src/safe-${i}.mjs`)
        );
        H.ok(
          A.every(
            sr.findings,
            (f) => !T.startsWith("src/unsafe-")(f.file) || !f.fixable
          )
        );
      })
  );

  it.effect("enforces monotonic baseline ratchet and rejects tampering", () =>
    E.gen(function* () {
      const root = H.tree({
        "src/a.ts": "export const a = () => Date.now();\n",
        "src/b.ts": "export const b = () => Math.random();\n",
      });
      H.eq((yield* az(["--baseline", "init"], root)).exitCode, 0);
      const v1 = rd(root, "proofseam-baseline.json");
      H.eq(base(v1).entries.length, 2);
      fs.writeFileSync(join(root, "src/c.ts"), "export const c = eval('1');\n");
      const ref = yield* az(["--baseline", "update"], root);
      H.eq(ref.exitCode, 2);
      H.deq(rep(ref.output).baseline.addedUnsealed, ["src/c.ts"]);
      H.eq(rd(root, "proofseam-baseline.json"), v1);
      fs.rmSync(join(root, "src/c.ts"));
      fs.writeFileSync(join(root, "src/a.ts"), "export const a = 42;\n");
      const res = yield* az(["--baseline", "update"], root);
      H.eq(res.exitCode, 0);
      H.deq(rep(res.output).baseline.resolved, ["src/a.ts"]);
    })
  );

  it.effect(
    "preserves modes, refuses symlinked files, and validates flags",
    () =>
      E.gen(function* () {
        const root = H.tree({
          "src/run.mjs":
            '#!/usr/bin/env node\nexport const id = new Function("x", "return x");\n',
        });
        fs.chmodSync(join(root, "src/run.mjs"), 0o755);
        fs.symlinkSync(join(root, "src"), join(root, "alias"), "dir");
        H.eq(rep((yield* az(["--fix"], root)).output).scannedFiles, 1);
        H.eq(fs.statSync(join(root, "src/run.mjs")).mode & 0o777, 0o755);
        const out = H.tree({
          "target.ts": 'export const id = new Function("x", "return x");\n',
        });
        const lnk = H.tree({ "src/clean.ts": "export const ok = 1;\n" });
        fs.symlinkSync(join(out, "target.ts"), join(lnk, "src/linked.ts"));
        H.eq(rep((yield* az(["--fix"], lnk)).output).appliedFixes, 0);
        H.eq(
          rd(out, "target.ts"),
          'export const id = new Function("x", "return x");\n'
        );
        H.eq((yield* H.run(["analyze", "--help"])).output, ANALYZE_USAGE);
        H.eq(yield* H.errCode(["analyze", "--dry-run"]), "usage");
      })
  );

  it("subprocess smoke: analyze --preview --json exits 0", () => {
    const root = H.tree({
      "src/x.ts": 'export const f = new Function("x", "return x");\n',
    });
    const p = H.bin({
      args: ["analyze", "--preview", "--cwd", root, "--json"],
    });
    assert.isTrue(
      p.status === 0 && p.stderr === "" && rep(p.stdout).findings.length === 1
    );
  });
});
