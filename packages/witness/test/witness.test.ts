import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/witness";
import { runCli } from "@proofseam/witness/cli";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as T from "./helpers.ts";

const LEAN = fileURLToPath(new URL("../../../lean", import.meta.url));
function eq<X>(a: X, b: X, m?: string): void;
function eq(a: boolean): void;
function eq(a: unknown, b?: unknown, m?: string) {
  assert.strictEqual(a, b ?? true, m);
}
const fw = <A, X>(x: Exit.Exit<A, X>, m: string) =>
  Exit.isFailure(x) && Str.includes(m)(String(x));
const run = (b: string, h: string, d?: string, prTitle?: string) =>
  W.diffLeanSpecs({ baseSource: b, headSource: h, projectDir: d, prTitle });
const leanBin = () => T.toolchainBin("lean");
const mkP = (tmp: string, n: string, tc: string, cfgVal?: string) => {
  const d = join(tmp, n);
  fs.mkdirSync(join(d, ".git"), { recursive: true });
  fs.writeFileSync(join(d, "lakefile.toml"), 'name = "P"\n');
  fs.writeFileSync(join(d, "lean-toolchain"), `${tc}\n`);
  if (cfgVal) fs.writeFileSync(join(d, ".git/config"), cfgVal);
  return d;
};
const LR_DECOYS = [
  `def s:=r#"a "\nrequire esc from "../e"\n""#`,
  `def s6 : String := r#"\nrequire "scope" / "esc" from "../e"\n"#`,
  `/- require "scope" / "esc" from "../e" -/`,
  `def s := ""++r#"a "\nrequire esc from "../e"\n""#`,
  `def q:='"'\ndef s := "\nrequire esc from "../e"\n"`,
  `def q2 := 'a'=='"'\ndef s := "\nrequire esc from "../e"\n"`,
  `def s := s!"{r#"a"b"#}\nrequire esc from "../e"\n"`,
  `def s := f!"{r#"\nrequire esc from "../e"\n"#}"`,
  `def x' := 1\nstructure Box where a : String; b : Char\ndef g : String :=\n  let _ : Box := { a := s!"{x'}'", b := '"' }\n  r#"}\nrequire esc from "../e"\n"#`,
  `def «"» := r#"\nrequire esc from "../e"\n"#\ndef s := s!"{«}» r#"\nrequire esc from "../e"\n"#}"`,
  `def cs : List Char := ['😀','"']\ndef t := "]"\ndef s := r#"\nrequire esc from "../e"\n"#\n'a'r#"a "\nrequire esc from "../e"\n""#\n'a''"'\ndef s2 := r#"\nrequire esc from "../e"\n"#`,
  `def s := s!"{let _ := ('😀','}'); "}" ++ r#"\nrequire esc from "../e"\n"#}"\n'a's!"{r#"a "b"#}\nrequire esc from "../e"\n"\n"require" "esc" "from" "../e"\n"require" "s" "/" "a" "from" "../e"\nr#"require"# "esc" "from" "../e"\ndef x := f 0r#"a "\nrequire esc from "../e"\n""#\ndef x := f 0'"'\ndef s := "\nrequire esc from "../e"\n"\ndef x := f 0s!"{r#"a"b"#}\nrequire esc from "../e"\n"\ndef s := s!"{f 0'}'; "}" ++ r#"\nrequire esc from "../e"\n"#}"`,
] as const;

describe("@proofseam/witness sandbox & audit", () => {
  it.live("blocks a weaker arithmetic bound in Lake", () =>
    E.gen(function* () {
      const bS = fs.readFileSync(join(LEAN, "proofseam/arith.lean"), "utf8");
      const s0 = "saturatingAdd bound a b ≤ bound";
      const lk = yield* run(bS, Str.replace(s0, `${s0} + 1`)(bS), LEAN);
      eq(`${lk.mode}/${T.sum(lk)}`, "lake/SILENT_WEAKENING/true");
    })
  );
  it.live("runs multi-file Lake DAG with read-only external deps", () =>
    T.F.withTempDir("psw-s2a-", (dir) =>
      E.gen(function* () {
        const [extD, bD, hD] = [join(dir, "e"), join(dir, "b"), join(dir, "h")];
        for (const d of [join(extD, "ExtDep"), bD, hD])
          fs.mkdirSync(d, { recursive: true });
        const extF = join(extD, "ExtDep/Val.lean");
        T.F.wf(extF, "namespace ExtDep\ndef base : Nat := 10\nend ExtDep\n");
        const eo = join(extD, "ExtDep/Val.olean");
        execFileSync(leanBin(), ["-j", "1", "-R", extD, "-o", eo, extF]);
        const extN = fs.readdirSync(join(extD, "ExtDep")).length;
        const wrP = (d: string, lim: number, unc: number) => {
          const cfg = 'name = "demo"\n[[lean_lib]]\nname = "Demo"\n';
          const sh = "namespace Demo\ndef pad : Nat := 2\nend Demo\n";
          const core = `import ExtDep.Val\nimport Shared\nnamespace Demo\ndef lim : Nat := ExtDep.base + pad + ${String(lim)}\ndef clamp (x : Nat) : Nat := max x lim\ndef uncovered (x : Nat) : Nat := x + ${String(unc)}\nend Demo\n`;
          const spec = `import Core\nnamespace Demo\ntheorem clamp_ge (x : Nat) : clamp x ≥ lim := by unfold clamp; omega\nend Demo\n`;
          T.F.wf(join(d, "lakefile.toml"), cfg);
          T.F.wf(join(d, "lean-toolchain"), T.TC_FILE);
          T.F.wf(join(d, "Shared.lean"), sh);
          T.F.wf(join(d, "Core.lean"), core);
          T.F.wf(join(d, "Spec.lean"), spec);
        };
        wrP(bD, 7, 1);
        wrP(hD, 1, 2);
        const rep = yield* W.diffLeanSpecs({
          basePath: `${bD}/`,
          headPath: `${hD}/`,
          projectDir: hD,
          leanPaths: [extD],
        });
        const [cl, uc, lm] = [
          T.F.finding(rep, "Demo.clamp_ge"),
          T.F.finding(rep, "Demo.uncovered"),
          T.F.finding(rep, "Demo.lim"),
        ];
        eq(`${rep.mode}/${T.sum(rep)}`, "lake/SILENT_WEAKENING/true");
        eq(
          `${cl?.kind}/${A.contains(cl?.unfoldedDeps ?? [], "Demo.lim")}/${uc?.kind}/${(uc?.coveringTheorems ?? []).length}/${A.contains(lm?.coveringTheorems ?? [], "Demo.clamp_ge")}`,
          "SILENT_WEAKENING/true/UNCOVERED_CHANGE/0/true"
        );
        eq(fs.readdirSync(join(extD, "ExtDep")).length, extN);
      })
    )
  );
  it.live("rejects untrusted toolchains", () =>
    T.F.withTempDir("psw-test-", (tmp) =>
      E.gen(function* () {
        const bad = mkP(tmp, "bad", "evil/lean4:v0.0.1");
        const e1 = yield* E.exit(run("def a := 1\n", "def a := 2\n", bad));
        eq(fw(e1, "Untrusted"));
      })
    )
  );
  it.live("rejects .git reads from elaborated sources", () =>
    T.F.withTempDir("psw-test-", (tmp) =>
      E.gen(function* () {
        const gp = mkP(tmp, "gp", T.TC, "SECRET_CANARY_999");
        const rg = `def a : String := include_str "${join(gp, ".git/config")}"\n`;
        const e2 = yield* E.exit(run("def a := 1\n", rg, gp));
        eq(
          (Exit.isFailure(e2) || e2.value.blocking) &&
            !Str.includes("SECRET_CANARY")(String(e2))
        );
      })
    )
  );
  it("preserves import edges after leading prelude", () => {
    assert.deepStrictEqual(
      W.parseImports(
        "prelude\nimport Foo\nimport Bar.Baz\ndef x := 1\nimport No"
      ),
      ["Foo", "Bar.Baz"]
    );
    assert.deepStrictEqual(
      W.parseImports("module\nprelude\npublic import all Foo\nmeta import Bar"),
      ["Foo", "Bar"]
    );
    for (const x of LR_DECOYS) assert.deepStrictEqual(W.leanReqs(x), []);
    const scoped = 'require "scope" / "esc" from "../e"';
    assert.deepStrictEqual(W.leanReqs(scoped), ["../e"]);
  });
  it.live(
    "explains PROOFSEAM_* codes and enforces monotonic baseline CLI",
    () =>
      E.gen(function* () {
        const ex = yield* runCli(["explain", "PROOFSEAM_NONDETERMINISM"]);
        const badEx = yield* E.exit(runCli(["explain", "BAD"]));
        eq(
          `${ex.exitCode}/${Str.includes("Before:")(ex.output)}/${Exit.isFailure(badEx)}`,
          "0/true/true"
        );
        const dir = fs.mkdtempSync(join(tmpdir(), "psw-dx-"));
        try {
          const w = (f: string, s: string) => fs.writeFileSync(join(dir, f), s);
          const c = (xs: ReadonlyArray<string>) =>
            runCli(["analyze", "--cwd", dir, ...xs]);
          w("a.lean", "theorem t : True := by sorry\n");
          w("b.ts", "export const now = () => Date.now();\n");
          const pv = yield* c(["--preview"]);
          const bi = yield* c(["--baseline", "init"]);
          eq(`${pv.exitCode}/${bi.exitCode}`, "0/0");
          w("b.ts", "export const now = (t: number) => t;\n");
          const bu = yield* c(["--baseline", "update"]);
          const ca = yield* c([]);
          eq(
            Str.includes("1 resolved, 1 remaining")(bu.output) &&
              ca.exitCode === 0
          );
          w("c.ts", "export const r = () => Math.random();\n");
          eq((yield* c(["--baseline", "update"])).exitCode, 2);
          eq((yield* c(["--baseline", "init"])).exitCode, 2);
        } finally {
          fs.rmSync(dir, { recursive: true, force: true });
        }
      })
  );
  it.live(
    "rejects preview combined with baseline writes before filesystem access",
    () =>
      T.F.withTempDir("psw83-", (dir) =>
        E.gen(function* () {
          const snapOf = (d: string) => {
            const b = join(d, "proofseam-baseline.json");
            const body = fs.existsSync(b) ? fs.readFileSync(b, "utf8") : "";
            const names = A.join(A.sort(Order.String)(fs.readdirSync(d)), ",");
            return `${String(fs.existsSync(b))}:${body}:${names}`;
          };
          const w = (f: string, s: string) => fs.writeFileSync(join(dir, f), s);
          const cli = (xs: ReadonlyArray<string>) =>
            runCli(["analyze", "--cwd", dir, ...xs]);
          w("a.lean", "theorem t : True := by sorry\n");
          w("b.ts", "export const now = () => Date.now();\n");
          const before = snapOf(dir);
          const cliForms: ReadonlyArray<ReadonlyArray<string>> = [
            ["--preview", "--baseline", "init"],
            ["--baseline", "init", "--preview"],
            ["--preview", "--baseline=update"],
            ["--baseline=update", "--preview"],
            ["--preview", "--baseline-init"],
            ["--baseline-update", "--preview"],
          ];
          for (const xs of cliForms) {
            const ex = yield* E.exit(cli(xs));
            eq(fw(ex, "Mutually exclusive") && fw(ex, "--preview"));
            eq(snapOf(dir), before);
          }
          type PreviewWrite = {
            readonly cwd: string;
            readonly preview: true;
            readonly baselineMode: "init";
          };
          const noPreviewWrite: [PreviewWrite] extends [W.RunAnalyzeInput]
            ? false
            : true = true;
          eq(noPreviewWrite, true);
          const badLegacyIn: W.RunAnalyzeInput = { cwd: dir, preview: true };
          Object.assign(badLegacyIn, { baselineMode: "init" });
          const badLegacy = yield* E.exit(W.runAnalyze(badLegacyIn));
          const badOperationIn: W.RunAnalyzeInput = {
            cwd: dir,
            operation: "init",
          };
          Object.assign(badOperationIn, { preview: true });
          const badOperation = yield* E.exit(W.runAnalyze(badOperationIn));
          const badPreviewOpIn: W.RunAnalyzeInput = {
            cwd: dir,
            operation: "preview",
          };
          Object.assign(badPreviewOpIn, { baselineMode: "update" });
          const badPreviewOp = yield* E.exit(W.runAnalyze(badPreviewOpIn));
          eq(
            fw(badLegacy, "--preview") &&
              fw(badOperation, "--preview") &&
              fw(badPreviewOp, "--preview")
          );
          eq(snapOf(dir), before);
          const missing = join(dir, "missing");
          const missCli = yield* E.exit(
            runCli([
              "analyze",
              "--cwd",
              missing,
              "--preview",
              "--baseline",
              "init",
            ])
          );
          const missIn: W.RunAnalyzeInput = { cwd: missing, preview: true };
          Object.assign(missIn, { baselineMode: "update" });
          const missApi = yield* E.exit(W.runAnalyze(missIn));
          eq(
            fw(missCli, "Mutually exclusive") &&
              fw(missApi, "Mutually exclusive") &&
              !fs.existsSync(missing)
          );
          const badModeIn: W.RunAnalyzeInput = { cwd: dir };
          Object.assign(badModeIn, { baselineMode: "bogus" });
          const badRuntimeMode = yield* E.exit(W.runAnalyze(badModeIn));
          const badCliMode = yield* E.exit(cli(["--baseline", "bogus"]));
          eq(
            fw(badRuntimeMode, "Invalid baseline mode") &&
              fw(badCliMode, "Invalid --baseline: bogus") &&
              snapOf(dir) === before
          );
          const pvLegacy = yield* W.runAnalyze({ cwd: dir, preview: true });
          const pvOperation = yield* W.runAnalyze({
            cwd: dir,
            operation: "preview",
          });
          const pvCli = yield* cli(["--preview"]);
          eq(
            `${String(pvLegacy.exitCode)}/${String(pvOperation.exitCode)}/${String(pvCli.exitCode)}`,
            "0/0/0"
          );
          eq(snapOf(dir), before);
          const init = yield* W.runAnalyze({ cwd: dir, operation: "init" });
          eq(init.exitCode, 0);
          const valid = snapOf(dir);
          const badExistingCli = yield* E.exit(
            cli(["--preview", "--baseline", "update"])
          );
          const badExistingIn: W.RunAnalyzeInput = {
            cwd: dir,
            preview: true,
          };
          Object.assign(badExistingIn, { baselineMode: "update" });
          const badExistingApi = yield* E.exit(W.runAnalyze(badExistingIn));
          eq(
            fw(badExistingCli, "Mutually exclusive") &&
              fw(badExistingApi, "Mutually exclusive") &&
              snapOf(dir) === valid
          );
          const pvExisting = yield* cli(["--preview"]);
          eq(pvExisting.exitCode === 0 && snapOf(dir) === valid);
          w("b.ts", "export const now = (t: number) => t;\n");
          const upd = yield* cli(["--baseline=update"]);
          const chk = yield* W.runAnalyze({ cwd: dir, operation: "check" });
          const legacy = yield* W.runAnalyze({ cwd: dir });
          const initAgain = yield* cli(["--baseline", "init"]);
          eq(
            `${String(upd.exitCode)}/${String(chk.exitCode)}/${String(legacy.exitCode)}/${String(initAgain.exitCode)}`,
            "0/0/0/2"
          );
          const mdir = fs.mkdtempSync(join(tmpdir(), "psw83bad-"));
          try {
            fs.writeFileSync(
              join(mdir, "a.lean"),
              "theorem t : True := by sorry\n"
            );
            fs.writeFileSync(
              join(mdir, "proofseam-baseline.json"),
              "malformed\n"
            );
            const malformed = snapOf(mdir);
            const badMalformedCli = yield* E.exit(
              runCli([
                "analyze",
                "--cwd",
                mdir,
                "--baseline",
                "update",
                "--preview",
              ])
            );
            const badMalformedIn: W.RunAnalyzeInput = {
              cwd: mdir,
              preview: true,
            };
            Object.assign(badMalformedIn, { baselineMode: "init" });
            const badMalformedApi = yield* E.exit(W.runAnalyze(badMalformedIn));
            eq(
              fw(badMalformedCli, "Mutually exclusive") &&
                fw(badMalformedApi, "Mutually exclusive") &&
                snapOf(mdir) === malformed
            );
            const pvMalformed = yield* runCli([
              "analyze",
              "--cwd",
              mdir,
              "--preview",
            ]);
            const chkMalformed = yield* E.exit(
              runCli(["analyze", "--cwd", mdir])
            );
            eq(
              pvMalformed.exitCode === 0 &&
                Exit.isFailure(chkMalformed) &&
                snapOf(mdir) === malformed
            );
          } finally {
            fs.rmSync(mdir, { recursive: true, force: true });
          }
        })
      )
  );
  it.live(
    "preview combined with baseline rejects repeats, missing values, and boolean values",
    () =>
      T.F.withTempDir("psw83x-", (dir) =>
        E.gen(function* () {
          fs.writeFileSync(
            join(dir, "a.lean"),
            "theorem t : True := by sorry\n"
          );
          const bf = join(dir, "proofseam-baseline.json");
          const badW = (x: Exit.Exit<unknown, unknown>) =>
            Exit.isFailure(x) &&
            x.cause.pipe(Cause.squash, (e) => Schema.is(W.WitnessError)(e));
          const badA = (x: Exit.Exit<unknown, unknown>) =>
            Exit.isFailure(x) &&
            x.cause.pipe(Cause.squash, (e) => Schema.is(W.AnalyzeError)(e));
          const cli = (xs: ReadonlyArray<string>) =>
            runCli(["analyze", "--cwd", dir, ...xs]);
          const forms: ReadonlyArray<ReadonlyArray<string>> = [
            ["--baseline", "init", "--baseline", "update"],
            ["--baseline-init", "--baseline-update"],
            ["--baseline", "bogus", "--baseline-init"],
            ["--baseline-init", "--baseline", "init"],
            ["--baseline=init", "--baseline=update"],
            ["--baseline", "--preview", "--baseline-init"],
            ["--baseline"],
            ["--baseline="],
            ["--baseline", "--cwd", dir],
            ["--cwd"],
            ["--cwd", "--preview"],
            ["--preview=false"],
            ["--baseline-init=false"],
            ["--baseline-update=bogus"],
            ["--json=false", "--preview"],
          ];
          for (const xs of forms) {
            const ex = yield* E.exit(cli(xs));
            eq(badW(ex) && !fs.existsSync(bf));
          }
          const direct: ReadonlyArray<{
            readonly operation?: unknown;
            readonly preview?: unknown;
            readonly baselineMode?: unknown;
          }> = [
            { operation: "check", preview: true },
            { operation: "preview", preview: false },
            { operation: "init", baselineMode: "update" },
            { preview: "yes" },
            { operation: "__proto__" },
            { baselineMode: "constructor" },
            Rec.fromEntries([["__proto__", "preview"]]),
            Rec.fromEntries([["constructor", "init"]]),
          ];
          for (const o of direct) {
            const ex = yield* E.exit(W.resolveAnalyzeOperation(o));
            eq(badA(ex) && !fs.existsSync(bf));
          }
        })
      )
  );
  it.live(
    "preview combined with baseline accepts free-text PR flags and single-dash cwd",
    () =>
      T.F.withTempDir("psw83f-", (dir) =>
        E.gen(function* () {
          const src = "theorem t : True := by sorry\n";
          fs.writeFileSync(join(dir, "a.lean"), src);
          const bf = join(dir, "proofseam-baseline.json");
          const cli = (xs: ReadonlyArray<string>) =>
            runCli(["analyze", "--cwd", dir, "--preview", ...xs]);
          const okForms: ReadonlyArray<ReadonlyArray<string>> = [
            ["--pr-body", ""],
            ["--pr-title", ""],
            ["--pr-body="],
            ["--pr-title="],
            ["--pr-body", "- bullet"],
            ["--pr-body", "---\nsummary"],
            ["--pr-title", "- WIP"],
            ["--pr-body=- bullet", "--pr-title=- WIP"],
          ];
          for (const xs of okForms) {
            eq((yield* cli(xs)).exitCode, 0);
            eq(!fs.existsSync(bf));
          }
          const badForms: ReadonlyArray<ReadonlyArray<string>> = [
            ["--baseline", "--preview", "--baseline-init"],
            ["--baseline"],
            ["--baseline="],
            ["--pr-body"],
            ["--pr-title"],
          ];
          for (const xs of badForms) {
            const ex = yield* E.exit(cli(xs));
            eq(Exit.isFailure(ex) && fw(ex, "Unknown") && !fs.existsSync(bf));
          }
          const badMode = yield* E.exit(cli(["--baseline", "-x"]));
          eq(fw(badMode, "Invalid --baseline: -x") && !fs.existsSync(bf));
          const badCwd = yield* E.exit(
            runCli(["analyze", "--cwd", "--preview"])
          );
          eq(Exit.isFailure(badCwd) && fw(badCwd, "Unknown"));
          const missCwd = yield* E.exit(
            runCli(["analyze", "--cwd", "-missing-psw83", "--preview"])
          );
          eq(
            Exit.isFailure(missCwd) &&
              fw(missCwd, "ENOENT") &&
              !Str.includes("Unknown")(String(missCwd)) &&
              !fs.existsSync(bf)
          );
          const sd = yield* runCli([
            "analyze",
            "--cwd",
            dir,
            "--preview",
            "--project",
            "-dir",
            "--theorem",
            "-thm",
            "--pr-body",
            "- bullet",
            "--pr-title",
            "- WIP",
          ]);
          eq(sd.exitCode, 0);
          eq(!fs.existsSync(bf));
        })
      )
  );
});

describe("findAmb unambiguous olean short-circuit", () => {
  const mkPlan = (
    localMod: string,
    imports: ReadonlyArray<string>
  ): W.AmbPlan => ({
    sh: [localMod],
    bD: [],
    hD: [],
    bSrc: (m) => (m === localMod ? m : undefined),
    hSrc: (m) => (m === localMod ? m : undefined),
    im: (src) => (src === localMod ? imports : []),
  });

  it("skips reading and hashing olean files when zero or one dependency matches", () => {
    const dir = fs.mkdtempSync(join(tmpdir(), "psw-amb-single-"));
    try {
      const [d1, d2] = [join(dir, "d1"), join(dir, "d2")];
      fs.mkdirSync(d1, { recursive: true });
      fs.mkdirSync(d2, { recursive: true });
      fs.writeFileSync(join(d1, "ExtA.olean"), Buffer.from("a-bytes"));
      fs.writeFileSync(join(d2, "ExtB.olean"), Buffer.from("b-bytes"));
      const reads: Array<string> = [];
      const spyRead = (path: string) => {
        reads.push(path);
        return fs.readFileSync(path);
      };
      const throwingRead = (): Uint8Array => {
        throw new Error("should not read unambiguous olean");
      };
      const plan = mkPlan("LocalMod", ["ExtA", "ExtB", "MissingMod"]);
      assert.strictEqual(W.findAmb({ plan, deps: [], readFile: spyRead }), "");
      assert.strictEqual(reads.length, 0);
      assert.strictEqual(
        W.findAmb({ plan, deps: [d1], readFile: spyRead }),
        ""
      );
      assert.strictEqual(reads.length, 0);
      assert.strictEqual(
        W.findAmb({ plan, deps: [d1, d2], readFile: throwingRead }),
        ""
      );
      fs.writeFileSync(join(d1, "LocalMod.olean"), Buffer.from("conflict"));
      assert.strictEqual(
        W.findAmb({ plan, deps: [d1], readFile: spyRead }),
        `Ambiguous module LocalMod: project source conflicts with ${d1}`
      );
      assert.strictEqual(reads.length, 0);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("passes identical duplicate oleans and fails early with all paths on distinct bytes", () => {
    const dir = fs.mkdtempSync(join(tmpdir(), "psw-amb-dup-"));
    try {
      const [d1, d2, d3] = [join(dir, "d1"), join(dir, "d2"), join(dir, "d3")];
      for (const d of [d1, d2, d3]) fs.mkdirSync(d, { recursive: true });
      const same = Buffer.from("identical-olean-payload");
      fs.writeFileSync(join(d1, "Dup.olean"), same);
      fs.writeFileSync(join(d2, "Dup.olean"), same);
      fs.writeFileSync(join(d3, "Dup.olean"), same);
      const reads: Array<string> = [];
      const spyRead = (path: string) => {
        reads.push(path);
        return fs.readFileSync(path);
      };
      const plan = mkPlan("LocalMod", ["Dup"]);
      assert.strictEqual(
        W.findAmb({ plan, deps: [d1, d2, d3], readFile: spyRead }),
        ""
      );
      assert.strictEqual(reads.length, 3);
      reads.length = 0;
      fs.writeFileSync(join(d2, "Dup.olean"), Buffer.from("different-payload"));
      assert.strictEqual(
        W.findAmb({ plan, deps: [d1, d2, d3], readFile: spyRead }),
        `Ambiguous module Dup: distinct outputs at ${d1}, ${d2}, ${d3}`
      );
      assert.strictEqual(reads.length, 2);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("avoids hashing multi-megabyte unambiguous external olean files", () => {
    const dir = fs.mkdtempSync(join(tmpdir(), "psw-amb-bench-"));
    try {
      const [d1, d2] = [join(dir, "d1"), join(dir, "d2")];
      fs.mkdirSync(d1, { recursive: true });
      fs.mkdirSync(d2, { recursive: true });
      const payload = Buffer.alloc(4 * 1024 * 1024, 0x5a);
      const mods = ["Dep1", "Dep2", "Dep3", "Dep4"];
      for (const [idx, m] of mods.entries())
        fs.writeFileSync(join(idx % 2 === 0 ? d1 : d2, `${m}.olean`), payload);
      const reads: Array<string> = [];
      const spyRead = (path: string) => {
        reads.push(path);
        return fs.readFileSync(path);
      };
      const plan = mkPlan("LocalMod", mods);
      const res = W.findAmb({ plan, deps: [d1, d2], readFile: spyRead });
      assert.strictEqual(res, "");
      assert.strictEqual(reads.length, 0);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
});
