import * as fs from "node:fs";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import { ANALYZE_USAGE, AnalyzeReport } from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { bin, errCode, run, tree } from "./cli-test-helpers.ts";

const report = (out: string) =>
  S.decodeSync(S.fromJsonString(AnalyzeReport))(out);
const baseline = (text: string) =>
  S.decodeSync(S.fromJsonString(C.BaselineManifest))(text);

describe("proofseam analyze", () => {
  it.effect(
    "previews findings without mutation and flags only tactic admits",
    () =>
      E.gen(function* () {
        const root = tree({
          "src/fn.ts": 'export const id = new Function("x", "return x");\n',
          "src/nd.ts": "export const now = () => Date.now();\n",
          "lean/Bad.lean": "theorem bad : True := by sorry\n",
          "lean/Bound.lean":
            "theorem bound : ∃ admit ramp, admit + ramp = ramp + admit := by\n  intro h\n  exact h\n",
        });
        const first = yield* run([
          "analyze",
          "--preview",
          "--cwd",
          root,
          "--json",
        ]);
        const rep = report(first.output);
        assert.deepStrictEqual(
          A.map(rep.groupedByCode, (g) => g.code),
          [
            "PROOFSEAM_FORBIDDEN_SYNTAX",
            "PROOFSEAM_NONDETERMINISM",
            "PROOFSEAM_UNSAFE_CODE",
          ]
        );
        assert.isTrue(rep.ok);
        assert.strictEqual(rep.findings.length, 3);
        assert.isFalse(fs.existsSync(join(root, "proofseam-baseline.json")));
        const dirty = tree({
          "lean/Tactic.lean": "theorem t : False := by admit\n",
          "lean/Decreasing.lean":
            "def f : Nat → Nat | 0 => 0 | n + 1 => f (n + 1)\ndecreasing_by admit\n",
          "lean/Simp.lean": "theorem t : True := by\n  simp\n  admit\n",
        });
        const bad = yield* run(["analyze", "--cwd", dirty, "--json"]);
        assert.strictEqual(bad.exitCode, 2);
        assert.deepStrictEqual(
          A.map(
            report(bad.output).findings,
            (f) => `${f.file}:${String(f.line)}`
          ),
          ["lean/Decreasing.lean:2", "lean/Simp.lean:3", "lean/Tactic.lean:1"]
        );
      })
  );

  it.effect(
    "plans and applies safe rewrites while rejecting unsafe forms",
    () =>
      E.gen(function* () {
        const fixRoot = tree({
          "src/fixable.ts":
            'export const id = new Function("x", "return x");\nexport const mkObj = Function("k", "return { key: k }");\nexport const sum = eval("1 + 2");\n',
          "src/unsafe.ts":
            'export const dyn = (code: string) => eval(code);\nexport const usesThis = new Function("return this");\nexport const now = () => Date.now();\n',
        });
        const dry = yield* run([
          "analyze",
          "--fix",
          "--dry-run",
          "--cwd",
          fixRoot,
          "--json",
        ]);
        assert.strictEqual(dry.exitCode, 2);
        assert.isTrue(report(dry.output).fixes.length > 0);
        const applied = yield* run([
          "analyze",
          "--fix",
          "--cwd",
          fixRoot,
          "--json",
        ]);
        assert.strictEqual(applied.exitCode, 2);
        const rep = report(applied.output);
        assert.strictEqual(rep.appliedFixes, 3);
        assert.strictEqual(
          fs.readFileSync(join(fixRoot, "src/fixable.ts"), "utf8"),
          "export const id = ((x) => x);\nexport const mkObj = ((k) => ({ key: k }));\nexport const sum = (1 + 2);\n"
        );
        assert.isFalse(
          A.some(rep.findings, (f) => f.file === "src/fixable.ts")
        );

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
        for (const [i, source] of unsafe.entries())
          files[`src/unsafe-${String(i)}.mjs`] = source;
        for (const [i, source] of safe.entries())
          files[`src/safe-${String(i)}.mjs`] = source;
        const root2 = tree(files);
        const shapes = yield* run([
          "analyze",
          "--fix",
          "--dry-run",
          "--cwd",
          root2,
          "--json",
        ]);
        const shapeRep = report(shapes.output);
        assert.isTrue(shapeRep.fixes.length > 0);
        assert.deepStrictEqual(
          A.sort(
            A.map(shapeRep.fixes, (f) => f.file),
            Order.String
          ),
          A.map(safe, (_, i) => `src/safe-${String(i)}.mjs`)
        );
        assert.isTrue(
          A.every(
            shapeRep.findings,
            (f) => !Str.startsWith("src/unsafe-")(f.file) || !f.fixable
          )
        );
      })
  );

  it.effect("enforces monotonic baseline ratchet and rejects tampering", () =>
    E.gen(function* () {
      const root = tree({
        "src/a.ts": "export const a = () => Date.now();\n",
        "src/b.ts": "export const b = () => Math.random();\n",
      });
      const bf = join(root, "proofseam-baseline.json");
      const init = yield* run([
        "analyze",
        "--baseline",
        "init",
        "--cwd",
        root,
        "--json",
      ]);
      assert.strictEqual(init.exitCode, 0);
      const v1 = fs.readFileSync(bf, "utf8");
      assert.strictEqual(baseline(v1).entries.length, 2);
      fs.writeFileSync(join(root, "src/c.ts"), "export const c = eval('1');\n");
      const refused = yield* run([
        "analyze",
        "--baseline",
        "update",
        "--cwd",
        root,
        "--json",
      ]);
      assert.strictEqual(refused.exitCode, 2);
      assert.deepStrictEqual(report(refused.output).baseline.addedUnsealed, [
        "src/c.ts",
      ]);
      assert.strictEqual(fs.readFileSync(bf, "utf8"), v1);
      fs.rmSync(join(root, "src/c.ts"));
      fs.writeFileSync(join(root, "src/a.ts"), "export const a = 42;\n");
      const ratchet = yield* run([
        "analyze",
        "--baseline",
        "update",
        "--cwd",
        root,
        "--json",
      ]);
      assert.strictEqual(ratchet.exitCode, 0);
      assert.deepStrictEqual(report(ratchet.output).baseline.resolved, [
        "src/a.ts",
      ]);
    })
  );

  it.effect(
    "preserves modes, refuses symlinked files, and validates flags",
    () =>
      E.gen(function* () {
        const root = tree({
          "src/run.mjs":
            '#!/usr/bin/env node\nexport const id = new Function("x", "return x");\n',
        });
        fs.chmodSync(join(root, "src/run.mjs"), 0o755);
        fs.symlinkSync(join(root, "src"), join(root, "alias"), "dir");
        const ran = yield* run(["analyze", "--fix", "--cwd", root, "--json"]);
        assert.strictEqual(report(ran.output).scannedFiles, 1);
        assert.strictEqual(
          fs.statSync(join(root, "src/run.mjs")).mode & 0o777,
          0o755
        );
        const outside = tree({
          "target.ts": 'export const id = new Function("x", "return x");\n',
        });
        const linked = tree({ "src/clean.ts": "export const ok = 1;\n" });
        fs.symlinkSync(
          join(outside, "target.ts"),
          join(linked, "src/linked.ts")
        );
        const refused = yield* run([
          "analyze",
          "--fix",
          "--cwd",
          linked,
          "--json",
        ]);
        assert.strictEqual(report(refused.output).appliedFixes, 0);
        assert.strictEqual(
          fs.readFileSync(join(outside, "target.ts"), "utf8"),
          'export const id = new Function("x", "return x");\n'
        );
        assert.strictEqual(
          (yield* run(["analyze", "--help"])).output,
          ANALYZE_USAGE
        );
        assert.strictEqual(yield* errCode(["analyze", "--dry-run"]), "usage");
      })
  );

  it("subprocess smoke: analyze --preview --json exits 0", () => {
    const root = tree({
      "src/x.ts": 'export const f = new Function("x", "return x");\n',
    });
    const proc = bin({
      args: ["analyze", "--preview", "--cwd", root, "--json"],
    });
    assert.strictEqual(proc.status, 0, proc.stderr);
    assert.strictEqual(proc.stderr, "");
    assert.strictEqual(report(proc.stdout).findings.length, 1);
  });
});
