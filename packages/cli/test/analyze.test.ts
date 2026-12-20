import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import { afterEach, assert, describe, it } from "@effect/vitest";
import { ANALYZE_USAGE, AnalyzeReport, runCli } from "@proofseam/cli";
import * as C from "@proofseam/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const REPO = fileURLToPath(new URL("../../..", import.meta.url));
const CLI = fileURLToPath(new URL("../src/cli.ts", import.meta.url));

const roots: Array<string> = [];
afterEach(() => {
  for (const r of roots.splice(0))
    fs.rmSync(r, { recursive: true, force: true });
});

const tree = (files: Record<string, string>) => {
  const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-an-")));
  roots.push(root);
  for (const [rel, text] of Rec.toEntries(files)) {
    fs.mkdirSync(dirname(join(root, rel)), { recursive: true });
    fs.writeFileSync(join(root, rel), text);
  }
  return root;
};

const bin = (args: ReadonlyArray<string>, cwd = REPO) =>
  spawnSync("bun", [CLI, ...args], {
    encoding: "utf8",
    cwd,
    timeout: 60_000,
  });

const decodeReport = (out: string) =>
  S.decodeSync(S.fromJsonString(AnalyzeReport))(out);

const decodeBaseline = (text: string) =>
  S.decodeSync(S.fromJsonString(C.BaselineManifest))(text);

describe("proofseam analyze", () => {
  it.effect(
    "lists grouped findings in --preview without mutating source files and emits deterministic --json",
    () =>
      E.gen(function* () {
        const fnSrc = 'export const id = new Function("x", "return x");\n';
        const ndSrc = "export const now = () => Date.now();\n";
        const leanSrc = "theorem bad : True := by sorry\n";
        const root = tree({
          "src/fn.ts": fnSrc,
          "src/nd.ts": ndSrc,
          "lean/Bad.lean": leanSrc,
        });
        const first = yield* runCli([
          "analyze",
          "--preview",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(first.exitCode, 0);
        const second = yield* runCli([
          "analyze",
          "--preview",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(second.output, first.output);
        const rep = decodeReport(first.output);
        assert.strictEqual(rep.mode, "preview");
        assert.isTrue(rep.ok);
        assert.isTrue(rep.preview);
        assert.isFalse(rep.fix);
        assert.isFalse(rep.dryRun);
        assert.strictEqual(rep.scannedFiles, 3);
        assert.strictEqual(rep.findings.length, 3);
        assert.deepStrictEqual(
          A.map(rep.groupedByCode, (g) => g.code),
          [
            "PROOFSEAM_FORBIDDEN_SYNTAX",
            "PROOFSEAM_NONDETERMINISM",
            "PROOFSEAM_UNSAFE_CODE",
          ]
        );
        assert.strictEqual(
          fs.readFileSync(join(root, "src/fn.ts"), "utf8"),
          fnSrc
        );
        assert.strictEqual(
          fs.readFileSync(join(root, "src/nd.ts"), "utf8"),
          ndSrc
        );
        assert.strictEqual(
          fs.readFileSync(join(root, "lean/Bad.lean"), "utf8"),
          leanSrc
        );
        assert.isFalse(fs.existsSync(join(root, "proofseam-baseline.json")));
      }).pipe(E.provide(NodeServices.layer))
  );

  it.effect(
    "ignores bound admit identifiers while flagging the admit tactic",
    () =>
      E.gen(function* () {
        const cleanRoot = tree({
          "lean/Bound.lean":
            "theorem bound : ∃ admit ramp, admit + ramp = ramp + admit := by\n  intro h\n  exact h\n",
        });
        const clean = yield* runCli(["analyze", "--cwd", cleanRoot, "--json"]);
        assert.strictEqual(clean.exitCode, 0, clean.output);
        const cleanRep = decodeReport(clean.output);
        assert.deepStrictEqual(cleanRep.findings, []);
        const dirtyRoot = tree({
          "lean/Tactic.lean": "theorem t : False := by admit\n",
          "lean/Decreasing.lean":
            "def f : Nat → Nat | 0 => 0 | n + 1 => f (n + 1)\ndecreasing_by admit\n",
          "lean/Simp.lean": "theorem t : True := by\n  simp\n  admit\n",
        });
        const dirty = yield* runCli(["analyze", "--cwd", dirtyRoot, "--json"]);
        assert.strictEqual(dirty.exitCode, 2, dirty.output);
        assert.deepStrictEqual(
          A.map(
            decodeReport(dirty.output).findings,
            (f) => `${f.file}:${String(f.line)}:${f.code}`
          ),
          [
            "lean/Decreasing.lean:2:PROOFSEAM_FORBIDDEN_SYNTAX",
            "lean/Simp.lean:3:PROOFSEAM_FORBIDDEN_SYNTAX",
            "lean/Tactic.lean:1:PROOFSEAM_FORBIDDEN_SYNTAX",
          ]
        );
      }).pipe(E.provide(NodeServices.layer))
  );

  it.effect(
    "plans mechanical rewrites in --fix --dry-run and --preview --fix --dry-run without mutating disk",
    () =>
      E.gen(function* () {
        const fnSrc =
          'export const add = new Function("a", "b", "return a + b");\n';
        const evalSrc = 'export const three = eval("1 + 2");\n';
        const root = tree({
          "src/fn.ts": fnSrc,
          "src/eval.ts": evalSrc,
        });

        const previewDry = yield* runCli([
          "analyze",
          "--preview",
          "--fix",
          "--dry-run",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(previewDry.exitCode, 0);
        const pdRep = decodeReport(previewDry.output);
        assert.isTrue(pdRep.ok);
        assert.isTrue(pdRep.preview);
        assert.isTrue(pdRep.fix);
        assert.isTrue(pdRep.dryRun);
        assert.strictEqual(pdRep.appliedFixes, 0);
        assert.strictEqual(pdRep.fixes.length, 2);
        assert.strictEqual(
          fs.readFileSync(join(root, "src/fn.ts"), "utf8"),
          fnSrc
        );
        assert.strictEqual(
          fs.readFileSync(join(root, "src/eval.ts"), "utf8"),
          evalSrc
        );

        const checkDry = yield* runCli([
          "analyze",
          "--fix",
          "--dry-run",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(checkDry.exitCode, 2);
        const cdRep = decodeReport(checkDry.output);
        assert.isFalse(cdRep.ok);
        assert.strictEqual(cdRep.appliedFixes, 0);
        assert.strictEqual(cdRep.fixes.length, 2);
        assert.strictEqual(
          fs.readFileSync(join(root, "src/fn.ts"), "utf8"),
          fnSrc
        );
        assert.strictEqual(
          fs.readFileSync(join(root, "src/eval.ts"), "utf8"),
          evalSrc
        );
      }).pipe(E.provide(NodeServices.layer))
  );

  it.effect(
    "applies safe deterministic rewrites with --fix and preserves unfixable or dynamic patterns",
    () =>
      E.gen(function* () {
        const root = tree({
          "src/fixable.ts": A.join(
            [
              'export const id = new Function("x", "return x");',
              'export const mkObj = Function("k", "return { key: k }");',
              'export const sum = eval("1 + 2");',
              "",
            ],
            "\n"
          ),
          "src/unsafe-dynamic.ts": A.join(
            [
              "export const dyn = (code: string) => eval(code);",
              'export const usesThis = new Function("return this");',
              'export const usesArgs = new Function("x", "return arguments[0]");',
              "export const now = () => Date.now();",
              "",
            ],
            "\n"
          ),
        });
        const applied = yield* runCli([
          "analyze",
          "--fix",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(applied.exitCode, 2);
        const rep = decodeReport(applied.output);
        assert.strictEqual(rep.appliedFixes, 3);
        const updated = fs.readFileSync(join(root, "src/fixable.ts"), "utf8");
        assert.strictEqual(
          updated,
          A.join(
            [
              "export const id = ((x) => x);",
              "export const mkObj = ((k) => ({ key: k }));",
              "export const sum = (1 + 2);",
              "",
            ],
            "\n"
          )
        );
        const untouched = fs.readFileSync(
          join(root, "src/unsafe-dynamic.ts"),
          "utf8"
        );
        assert.isTrue(Str.includes("eval(code)")(untouched));
        assert.isTrue(Str.includes('new Function("return this")')(untouched));
        assert.isTrue(Str.includes("Date.now()")(untouched));
        assert.isFalse(
          A.some(rep.findings, (f) => f.file === "src/fixable.ts")
        );
        assert.strictEqual(rep.findings.length, 4);
      }).pipe(E.provide(NodeServices.layer))
  );

  it.effect(
    "enforces monotonic baseline init/check/update and refuses regressions without mutating baseline",
    () =>
      E.gen(function* () {
        const root = tree({
          "src/a.ts": "export const a = () => Date.now();\n",
          "src/b.ts": "export const b = () => Math.random();\n",
        });
        const bf = join(root, "proofseam-baseline.json");

        const missingUpdate = yield* runCli([
          "analyze",
          "--baseline",
          "update",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(missingUpdate.exitCode, 2);
        assert.isFalse(decodeReport(missingUpdate.output).baseline.existed);

        const init = yield* runCli([
          "analyze",
          "--baseline",
          "init",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(init.exitCode, 0);
        const initRep = decodeReport(init.output);
        assert.isTrue(initRep.baseline.wrote);
        assert.strictEqual(initRep.baseline.entryCount, 2);
        const baselineTextV1 = fs.readFileSync(bf, "utf8");
        assert.strictEqual(decodeBaseline(baselineTextV1).entries.length, 2);

        const reInit = yield* runCli([
          "analyze",
          "--baseline",
          "init",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(reInit.exitCode, 2);
        assert.isFalse(decodeReport(reInit.output).baseline.wrote);
        assert.strictEqual(fs.readFileSync(bf, "utf8"), baselineTextV1);

        const checkOk = yield* runCli(["analyze", "--cwd", root, "--json"]);
        assert.strictEqual(checkOk.exitCode, 0);
        assert.isTrue(decodeReport(checkOk.output).ok);

        fs.writeFileSync(
          join(root, "src/c.ts"),
          "export const c = eval('1');\n"
        );
        const refusedUpdate = yield* runCli([
          "analyze",
          "--baseline",
          "update",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(refusedUpdate.exitCode, 2);
        const refRep = decodeReport(refusedUpdate.output);
        assert.isFalse(refRep.ok);
        assert.isFalse(refRep.baseline.wrote);
        assert.deepStrictEqual(refRep.baseline.addedUnsealed, ["src/c.ts"]);
        assert.strictEqual(refRep.regressions.length, 1);
        assert.strictEqual(fs.readFileSync(bf, "utf8"), baselineTextV1);

        fs.rmSync(join(root, "src/c.ts"));
        fs.writeFileSync(join(root, "src/a.ts"), "export const a = 42;\n");
        const ratchet = yield* runCli([
          "analyze",
          "--baseline",
          "update",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(ratchet.exitCode, 0);
        const ratRep = decodeReport(ratchet.output);
        assert.isTrue(ratRep.baseline.wrote);
        assert.deepStrictEqual(ratRep.baseline.resolved, ["src/a.ts"]);
        assert.strictEqual(ratRep.baseline.entryCount, 1);
        const baselineTextV2 = fs.readFileSync(bf, "utf8");
        assert.deepStrictEqual(
          A.map(decodeBaseline(baselineTextV2).entries, (e) => e.file),
          ["src/b.ts"]
        );

        fs.writeFileSync(
          join(root, "src/a.ts"),
          "export const a = () => Date.now();\n"
        );
        const regressed = yield* runCli(["analyze", "--cwd", root, "--json"]);
        assert.strictEqual(regressed.exitCode, 2);
        const regRep = decodeReport(regressed.output);
        assert.deepStrictEqual(regRep.baseline.addedUnsealed, ["src/a.ts"]);

        fs.writeFileSync(
          bf,
          '{"schemaVersion":"proofseam-baseline/1","entries":[],"digest":"0000000000000000000000000000000000000000000000000000000000000000"}\n'
        );
        const badDigest = yield* E.flip(
          runCli(["analyze", "--baseline", "update", "--cwd", root, "--json"])
        );
        assert.strictEqual(badDigest.code, "schema");
      }).pipe(E.provide(NodeServices.layer))
  );

  it.effect(
    "rejects invalid analyze flags and refuses to overwrite symlinked files during --fix",
    () =>
      E.gen(function* () {
        const help = yield* runCli(["analyze", "--help"]);
        assert.strictEqual(help.exitCode, 0);
        assert.strictEqual(help.output, ANALYZE_USAGE);

        for (const args of [
          ["analyze", "--dry-run"],
          ["analyze", "--preview", "--baseline", "init"],
          ["analyze", "--fix", "--baseline", "update"],
          ["analyze", "--baseline", "bogus"],
          ["analyze", "--bogus"],
        ]) {
          const err = yield* E.flip(runCli(args));
          assert.strictEqual(err.code, "usage", A.join(args, " "));
        }

        const outside = tree({
          "target.ts": 'export const id = new Function("x", "return x");\n',
        });
        const root = tree({
          "src/clean.ts": "export const ok = 1;\n",
        });
        const linkPath = join(root, "src/linked.ts");
        fs.symlinkSync(join(outside, "target.ts"), linkPath);

        const ran = yield* runCli([
          "analyze",
          "--fix",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(ran.exitCode, 2);
        const rep = decodeReport(ran.output);
        assert.strictEqual(rep.appliedFixes, 0);
        assert.strictEqual(
          fs.readFileSync(join(outside, "target.ts"), "utf8"),
          'export const id = new Function("x", "return x");\n'
        );
      }).pipe(E.provide(NodeServices.layer))
  );

  it.effect(
    "refuses ASI, block-eval, labeled-eval, and free-identifier Function rewrites",
    () =>
      E.gen(function* () {
        const cases: ReadonlyArray<readonly [string, string]> = [
          ["src/asi-lf.ts", 'export const f = new Function("return\\n42");\n'],
          [
            "src/asi-crlf.ts",
            'export const f = new Function("return\\r\\n42");\n',
          ],
          ["src/asi-semi.ts", 'export const f = new Function("return; 42");\n'],
          ["src/eval-empty-block.ts", 'export const x = eval("{}");\n'],
          ["src/eval-labeled.ts", 'export const x = eval("{a:1}");\n'],
          [
            "src/free-ident.ts",
            'const Math = { max: () => 0 };\nexport const f = new Function("a", "return Math.max(a, 1)");\nexport const keep = Math;\n',
          ],
          [
            "src/strict-octal.mjs",
            'export const f = new Function("return 010");\n',
          ],
          [
            "src/strict-octal-esc.mjs",
            "export const f = new Function(\"return '\\\\1'\");\n",
          ],
          [
            "src/strict-octal-zero-esc.mjs",
            "export const f = new Function(\"return '\\\\01'\");\n",
          ],
          [
            "src/strict-octal-tpl.mjs",
            "export const f = new Function('return `\\\\1`');\n",
          ],
          [
            "src/strict-delete.mjs",
            'export const f = new Function("a", "return delete a");\n',
          ],
          [
            "src/strict-let.mjs",
            'export const f = new Function("let", "return let");\n',
          ],
          [
            "src/strict-static.mjs",
            'export const f = new Function("static", "return static");\n',
          ],
          [
            "src/strict-octal-key.mjs",
            'export const f = new Function("return {010: 1}");\n',
          ],
          [
            "src/strict-octal-esc-key.mjs",
            "export const f = new Function(\"return {'\\\\1': 1}\");\n",
          ],
          [
            "src/strict-indirect-eval-octal-key.mjs",
            'export const x = globalThis.eval("({010: 1})");\n',
          ],
        ];
        const files: Record<string, string> = {};
        for (const [rel, text] of cases) files[rel] = text;
        const root = tree(files);
        const ran = yield* runCli([
          "analyze",
          "--fix",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(ran.exitCode, 2);
        const rep = decodeReport(ran.output);
        assert.strictEqual(rep.appliedFixes, 0);
        assert.strictEqual(rep.fixes.length, 0);
        for (const [rel, text] of cases) {
          assert.strictEqual(
            fs.readFileSync(join(root, rel), "utf8"),
            text,
            rel
          );
        }
        assert.isTrue(A.every(rep.findings, (f) => !f.fixable));
      }).pipe(E.provide(NodeServices.layer))
  );

  it.effect(
    "still plans fixes for safe identifier keys, reserved keys, and escaped backslashes",
    () =>
      E.gen(function* () {
        const root = tree({
          "src/safe-ident-key.mjs":
            'export const f = new Function("return {a: 1}");\n',
          "src/safe-let-key.mjs":
            'export const f = new Function("return {let: 1}");\n',
          "src/safe-escaped-backslash.mjs":
            "export const f = new Function(\"return '\\\\\\\\1'\");\n",
        });
        const ran = yield* runCli([
          "analyze",
          "--fix",
          "--dry-run",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(ran.exitCode, 2);
        const rep = decodeReport(ran.output);
        assert.strictEqual(rep.fixes.length, 3);
        assert.isTrue(A.every(rep.findings, (f) => f.fixable));
      }).pipe(E.provide(NodeServices.layer))
  );

  it.effect(
    "preserves file modes on --fix, keeps 0600 on new baselines, and deduplicates in-root symlinked dirs",
    () =>
      E.gen(function* () {
        const root = tree({
          "src/run.mjs":
            '#!/usr/bin/env node\nexport const id = new Function("x", "return x");\n',
          "src/lib.ts":
            'export const add = new Function("a", "b", "return a + b");\n',
        });
        fs.chmodSync(join(root, "src/run.mjs"), 0o755);
        fs.chmodSync(join(root, "src/lib.ts"), 0o644);
        fs.symlinkSync(join(root, "src"), join(root, "alias"), "dir");

        const ran = yield* runCli([
          "analyze",
          "--fix",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(ran.exitCode, 0);
        const rep = decodeReport(ran.output);
        assert.strictEqual(rep.scannedFiles, 2);
        assert.strictEqual(rep.appliedFixes, 2);
        assert.deepStrictEqual(
          A.map(rep.fixes, (f) => f.file),
          ["src/lib.ts", "src/run.mjs"]
        );
        assert.strictEqual(
          fs.statSync(join(root, "src/run.mjs")).mode & 0o777,
          0o755
        );
        assert.strictEqual(
          fs.statSync(join(root, "src/lib.ts")).mode & 0o777,
          0o644
        );

        const init = yield* runCli([
          "analyze",
          "--baseline",
          "init",
          "--cwd",
          root,
          "--json",
        ]);
        assert.strictEqual(init.exitCode, 0);
        assert.strictEqual(
          fs.statSync(join(root, "proofseam-baseline.json")).mode & 0o777,
          0o600
        );

        const shadowRoot = tree({
          "z/f.mjs": 'export const x = eval("1 + 1");\n',
        });
        fs.mkdirSync(join(shadowRoot, "a"), { recursive: true });
        fs.symlinkSync(
          join(shadowRoot, "z"),
          join(shadowRoot, "a/link"),
          "dir"
        );
        const shadowRan = yield* runCli([
          "analyze",
          "--fix",
          "--cwd",
          shadowRoot,
          "--json",
        ]);
        assert.strictEqual(shadowRan.exitCode, 0);
        const shadowRep = decodeReport(shadowRan.output);
        assert.strictEqual(shadowRep.scannedFiles, 1);
        assert.strictEqual(shadowRep.appliedFixes, 1);
        assert.deepStrictEqual(
          A.map(shadowRep.fixes, (f) => f.file),
          ["z/f.mjs"]
        );
        assert.strictEqual(
          fs.readFileSync(join(shadowRoot, "z/f.mjs"), "utf8"),
          "export const x = (1 + 1);\n"
        );
      }).pipe(E.provide(NodeServices.layer))
  );

  it("subprocess smoke: proofseam analyze --preview --json exits 0 with valid JSON", () => {
    const root = tree({
      "src/x.ts": 'export const f = new Function("x", "return x");\n',
    });
    const proc = bin(["analyze", "--preview", "--cwd", root, "--json"]);
    assert.strictEqual(proc.status, 0, proc.stderr);
    assert.strictEqual(proc.stderr, "");
    const rep = decodeReport(proc.stdout);
    assert.strictEqual(rep.findings.length, 1);
    assert.strictEqual(rep.findings[0]?.fixable, true);
  });
});
