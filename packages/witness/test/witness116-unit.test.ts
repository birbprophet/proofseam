import { assert, describe, it } from "@effect/vitest";
import { sha256Digest } from "@proofseam/contract";
import * as W from "@proofseam/witness";
import { runCli } from "@proofseam/witness/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { F, witnessErrMsg as msgOf } from "./helpers.ts";
const [sp, eq, has] = [Str.split(" "), assert.strictEqual, assert.include];
const f0: Omit<W.DeclFinding, "name" | "kind" | "direction"> = {
  declKind: "def",
  coveringTheorems: ["Spec.ok"],
  unfoldedDeps: [],
  detail: "changed",
  unmentioned: false,
};
const mkF = (
  name: string,
  kind: W.DeclFinding["kind"],
  direction: W.DeclFinding["direction"],
  o: Partial<W.DeclFinding> = {}
): W.DeclFinding => ({ ...f0, name, kind, direction, ...o });
const baseReport: Partial<W.WitnessReport> = {
  verdict: "SILENT_WEAKENING",
  blocking: true,
  mode: "lake",
  baseHash: sha256Digest("b"),
  headHash: sha256Digest("h"),
};
describe("Issue #116 unit checks", () => {
  it("classifies auxiliaries, specRoots, and visibility moves", () => {
    const aux =
      "Foo._proof_1 Foo.bar._proof_1_2 Foo._simp_1 Foo.match_1.eq_1 _private.M.0.Foo.match_2.eq_1 Foo.eq_def Foo.eq_2 Foo.sizeOf_spec Foo.recOn Foo.casesOn Foo.noConfusion Foo.noConfusionType Foo.below Foo.brecOn Foo.brecOn.go Foo.brecOn.eq Foo.binductionOn Foo.ctorIdx Foo.toCtorIdx Foo.mk.inj Foo.mk.injEq Foo._sunfold Foo._unsafe_rec";
    const keep =
      "Foo.check Lib.spec_ok Foo._boom c_def g f.s _private.Mod.0.helper MyPkg.Spec.safety";
    for (const n of sp(aux)) assert.isTrue(W.isCompilerAuxName(n), n);
    for (const n of sp(keep)) eq(W.isCompilerAuxName(n), false, n);
    const roots = ["MyPkg.Spec", "Other.Proofs"];
    const ok =
      "MyPkg.Spec MyPkg.Spec.Safety _private.M.0.MyPkg.Spec.lem Other.Proofs.Main";
    const no = "MyPkg.SpecExtra MyPkg.Bench MyPkg.Core Other.Proof";
    for (const name of sp(ok)) eq(W.matchesSpecRoot({ name, roots }), true);
    for (const name of sp(no)) eq(W.matchesSpecRoot({ name, roots }), false);
    const mv = (s: string, want: boolean) => {
      for (const pair of sp(s)) {
        const [base, head = ""] = Str.split(":")(pair);
        eq(W.isVisibilityMovePair({ base, head }), want, pair);
      }
    };
    const yes =
      "_private.MyPkg.Spec.0.helper:helper _private.MyPkg.Spec.0.helper:MyPkg.Spec.helper _private.ModA.0.Foo.bar:_private.ModB.0.Foo.bar";
    mv(yes, true);
    const noMv =
      "Foo.bar:Foo.bar Foo.bar:Foo.baz _private.M.0.a:b MyPkg.Spec.helper:_private.MyPkg.Spec.0.helper helper:_private.MyPkg.Spec.0.helper";
    mv(noMv, false);
    const ap = "namespace Spec'\ntheorem t : True := trivial\nend Spec'";
    const bad =
      'import MyPkg.Core\nnamespace MyPkg.Bench\n-- MyPkg.Spec\ndef s := "MyPkg.Spec"';
    const sec =
      "namespace MyPkg\nsection S\nend S\ntheorem Spec.t : True := trivial\nend MyPkg";
    eq(W.moduleDeclaresSpecRoot(bad, ["MyPkg.Spec"]), false);
    eq(W.moduleDeclaresSpecRoot(ap, ["Spec'"]), true);
    eq(W.moduleDeclaresSpecRoot(ap, ["Spec"]), false);
    eq(W.moduleDeclaresSpecRoot(sec, ["MyPkg.Spec"]), true);
    for (const src of [
      "import Other namespace Other.Spec theorem hidden : True := trivial end Other.Spec",
      "theorem «Other».«Spec».hidden : True := trivial",
      "def c := '\"'\nnamespace Other.Spec\ntheorem h : True := trivial\nend Other.Spec",
    ])
      eq(W.moduleDeclaresSpecRoot(src, ["Other.Spec"]), true, src);
    const guillemet =
      "namespace «Spec»\ntheorem hidden : True := trivial\nend «Spec»";
    eq(W.moduleDeclaresSpecRoot(guillemet, ["Spec"]), true);
    eq(W.moduleDeclaresSpecRoot("def «namespace» := 1", ["Spec"]), false);
    const cases: Array<[string, ReadonlyArray<string>, boolean]> = [
      [
        "namespace A\nnamespace B\nend A.B\nnamespace A.Spec\ntheorem hidden : True := trivial\nend A.Spec",
        ["A.Spec"],
        true,
      ],
      [
        'def x := r#"a " b"#\nnamespace Spec\ntheorem hidden : True := trivial\nend Spec',
        ["Spec"],
        true,
      ],
      [
        'def x := s!"a {"b"} c"\nnamespace Spec\ntheorem hidden : True := trivial\nend Spec',
        ["Spec"],
        true,
      ],
      [
        "namespace «MyPkg.Spec»\ntheorem h : True := trivial\nend «MyPkg.Spec»",
        ["MyPkg.Spec"],
        false,
      ],
      [
        "namespace «MyPkg».«Spec»\ntheorem h : True := trivial\nend «MyPkg».«Spec»",
        ["MyPkg.Spec"],
        true,
      ],
      [
        "namespace A\nnamespace B\nmutual\nend\nnamespace Spec\ntheorem h : True := trivial",
        ["A.Spec"],
        false,
      ],
    ];
    for (const [src, roots, want] of cases)
      eq(W.moduleDeclaresSpecRoot(src, roots), want);
    eq(
      W.moduleDeclaresSpecRoot(
        'def x := r"a\\"\nnamespace Spec\ntheorem h : True := trivial\nend Spec\n-- ',
        ["Spec"]
      ),
      true
    );
    eq(
      W.moduleDeclaresSpecRoot(
        "namespace A\nsection\nend\nmacro_rules\nend A\nnamespace Spec\ntheorem h : True := trivial",
        ["Spec"]
      ),
      true
    );
    eq(
      W.moduleDeclaresSpecRoot(
        'namespace Spec\ndef x := f!"{"--"}"\ntheorem h : True := trivial\nend Spec',
        ["Spec"]
      ),
      true
    );
    eq(W.moduleDeclaresSpecRoot('"unclosed', ["Spec"]), true);
    eq(
      W.moduleDeclaresSpecRoot(
        'def x := s!"{f!"{"}"}"}"\nnamespace Spec\ntheorem h : True := trivial\nend Spec\n-- see "docs',
        ["Spec"]
      ),
      true
    );
    eq(
      W.moduleDeclaresSpecRoot(
        'def x := s!"{r"}"}"\nnamespace Spec\ntheorem h : True := trivial\nend Spec',
        ["Spec"]
      ),
      true
    );
    eq(
      W.moduleDeclaresSpecRoot(
        "namespace A\nsection\nmacro_rules\nend\nend A\nnamespace Spec\ntheorem h : True := trivial",
        ["Spec"]
      ),
      true
    );
    eq(W.moduleDeclaresSpecRoot('"abc\\', ["Spec"]), true);
    eq(W.moduleDeclaresSpecRoot('s!"abc\\', ["Spec"]), true);
    eq(
      W.moduleDeclaresSpecRoot(
        "namespace A\nend\n  A\nnamespace Spec\ntheorem h : True := trivial",
        ["Spec"]
      ),
      true
    );
    eq(W.moduleDeclaresSpecRoot("def x := 1", []), true);
  });
  it("renders cascades and def add/remove lifecycle", () => {
    const c = { origin: "propagated" as const, causedBy: ["Core.lim"] };
    const w = { input: "()", baseOutcome: "7", headOutcome: "1" };
    const mkR = (
      findings: ReadonlyArray<W.DeclFinding>,
      o: Partial<W.WitnessReport> = {}
    ): W.WitnessReport => F.reportFixture(findings, { ...baseReport, ...o });
    const rep = mkR([
      mkF("Core.lim", "SPEC_CHANGED", "incomparable", {
        origin: "direct",
        witness: w,
      }),
      mkF("Core.clamp", "SPEC_CHANGED", "incomparable", c),
      mkF("Spec.ok", "SILENT_WEAKENING", "weaker", {
        ...c,
        declKind: "theorem",
      }),
    ]);
    const dec = S.decodeSync(S.fromJsonString(W.WitnessReport))(
      JSON.stringify(rep)
    );
    eq(dec.findings[1]?.origin, "propagated");
    assert.deepStrictEqual(dec.findings[2]?.causedBy, ["Core.lim"]);
    const md = W.renderPrReport(rep);
    const ps =
      "(BLOCK)|#### Propagated Drift (2)|via `Core.lim`|`Core.clamp` (def)|`Spec.ok` (theorem)";
    for (const t of Str.split("|")(ps)) has(md, t);
    const d1 = { origin: "direct" as const };
    const aR = mkR([mkF("Lib.helper", "REFACTOR_ONLY", "added", d1)], {
      verdict: "REFACTOR_ONLY",
      blocking: false,
    });
    const aMd = W.renderPrReport(aR);
    eq(W.effectiveBlocking(aR) || Str.includes("Warning:")(aMd), false);
    has(aMd, "(PASS)");
    has(aMd, "Added definitions: `Lib.helper`");
    const rR = mkR([mkF("Lib.gone", "UNCOVERED_CHANGE", "removed")], {
      verdict: "UNCOVERED_CHANGE",
    });
    eq(W.effectiveBlocking(rR), true);
    has(W.renderPrReport(rR), "removed=1");
  });
  it.live("validates --spec-root in CLI and API", () =>
    E.gen(function* () {
      const h = yield* runCli(["--help"]);
      eq(h.exitCode, 0);
      has(h.output, "--spec-root PREFIX");
      const ok = runCli(["--spec-root", "A.Spec", "--spec-root=B.Spec"]);
      eq(msgOf(yield* E.exit(ok)), "Need --base --head");
      const s = "theorem t : 1 = 1 := rfl\n";
      const api = (r: string) =>
        W.diffLeanSpecs({ baseSource: s, headSource: s, specRoots: [r] });
      for (const raw of [...sp("A..B .A A. A/B 123 A.*"), "A B", " "]) {
        const ce = runCli(["a.lean", "b.lean", "--spec-root", raw]);
        has(msgOf(yield* E.exit(ce)), `Invalid --spec-root: ${raw}`);
        has(msgOf(yield* E.exit(api(raw))), `Invalid specRoot: ${raw}`);
      }
      has(msgOf(yield* E.exit(api(""))), "Invalid specRoot:");
      const eqE = runCli(["a.lean", "b.lean", "--spec-root="]);
      has(msgOf(yield* E.exit(eqE)), "Invalid --spec-root");
      for (const fl of ["--spec-root", "--spec-root --gate"]) {
        const ce = runCli(["a.lean", "b.lean", ...sp(fl)]);
        has(msgOf(yield* E.exit(ce)), "Unknown");
      }
    })
  );

  it("uses oxc-parser AST and Lean lexer in collectDiagnostics without string/comment false positives", () => {
    const cleanTs = A.join(
      [
        'export const s1 = "Date.now() Math.random() eval(1) new Function()";',
        "export const s2 = `Date.now()`;",
        "export const ok = 1;",
      ],
      "\n"
    );
    assert.deepStrictEqual(
      W.collectDiagnostics({ source: cleanTs, filename: "clean.ts" }),
      []
    );
    const dirtyTs = A.join(
      [
        "export const a = Date.now();",
        "export const b = Math.random();",
        'export const c = eval("1");',
        'export const d = new Function("return 1");',
      ],
      "\n"
    );
    const tsFindings = W.collectDiagnostics({
      source: dirtyTs,
      filename: "dirty.ts",
    });
    assert.deepStrictEqual(
      A.map(tsFindings, (f) => `${String(f.line)}:${f.code}`),
      [
        "1:PROOFSEAM_NONDETERMINISM",
        "2:PROOFSEAM_NONDETERMINISM",
        "3:PROOFSEAM_UNSAFE_CODE",
        "4:PROOFSEAM_UNSAFE_CODE",
      ]
    );
    const cleanLean = A.join(
      [
        "-- sorry admit debug.skipKernelTC",
        "/- sorry -/",
        'def msg := "sorry admit debug.skipKernelTC"',
        "theorem ok : True := trivial",
      ],
      "\n"
    );
    assert.deepStrictEqual(
      W.collectDiagnostics({ source: cleanLean, filename: "Clean.lean" }),
      []
    );
    const dirtyLean = A.join(
      [
        "theorem a : True := by sorry",
        "theorem b : True := by admit",
        "set_option debug.skipKernelTC true",
      ],
      "\n"
    );
    assert.deepStrictEqual(
      A.map(
        W.collectDiagnostics({ source: dirtyLean, filename: "Dirty.lean" }),
        (f) => `${String(f.line)}:${f.code}`
      ),
      [
        "1:PROOFSEAM_FORBIDDEN_SYNTAX",
        "2:PROOFSEAM_FORBIDDEN_SYNTAX",
        "3:PROOFSEAM_FORBIDDEN_SYNTAX",
      ]
    );
    assert.deepStrictEqual(
      A.map(
        W.collectDiagnostics({
          source: "/- /--/ -/\ntheorem t : True := sorry\n",
          filename: "Bypass.lean",
        }),
        (f) => `${String(f.line)}:${f.code}`
      ),
      ["2:PROOFSEAM_FORBIDDEN_SYNTAX"]
    );
    assert.deepStrictEqual(
      A.map(
        W.collectDiagnostics({
          source: "/- /---/ -/\ntheorem t : True := sorry\n",
          filename: "Bypass3.lean",
        }),
        (f) => `${String(f.line)}:${f.code}`
      ),
      ["2:PROOFSEAM_FORBIDDEN_SYNTAX"]
    );
    assert.deepStrictEqual(
      A.map(
        W.collectDiagnostics({
          source: "/--/\ntheorem t : True := trivial\n",
          filename: "UnclosedDoc.lean",
        }),
        (f) => `${String(f.line)}:${f.code}`
      ),
      ["1:PROOFSEAM_FORBIDDEN_SYNTAX"]
    );
    assert.deepStrictEqual(
      A.map(
        W.collectDiagnostics({
          source: "/-!/\ntheorem t : True := trivial\n",
          filename: "UnclosedModDoc.lean",
        }),
        (f) => `${String(f.line)}:${f.code}`
      ),
      ["1:PROOFSEAM_FORBIDDEN_SYNTAX"]
    );
    assert.deepStrictEqual(
      A.map(
        W.collectDiagnostics({
          source: "theorem ok : True := trivial\n/- unclosed",
          filename: "UnclosedBlk.lean",
        }),
        (f) => `${String(f.line)}:${f.code}`
      ),
      ["2:PROOFSEAM_FORBIDDEN_SYNTAX"]
    );
    assert.deepStrictEqual(
      W.collectDiagnostics({
        source: A.join(
          [
            "/-- doc sorry -/",
            "/-! mod doc admit -/",
            "/- /- nested sorry -/ -/",
            "theorem ok : True := trivial",
          ],
          "\n"
        ),
        filename: "ValidComments.lean",
      }),
      []
    );
    assert.deepStrictEqual(
      W.parseImports(
        "/- /--/ -/\nimport Std.Net\n-- -/\ntheorem t : True := trivial\n"
      ),
      ["Std.Net"]
    );
    assert.deepStrictEqual(
      W.parseImports(
        "/- /--/ -/\nimport Spec.Dep\n-- -/\ntheorem t : True := trivial\n"
      ),
      ["Spec.Dep"]
    );
    assert.deepStrictEqual(
      W.parseImports(
        "/-- doc -/\n/- /- nested -/ -/\nimport Spec.A\ntheorem ok : True := trivial\n"
      ),
      ["Spec.A"]
    );
    assert.strictEqual(
      W.parseToml(
        'name = "p"\n[[require]]\nbad = [\n[[require]]\nname = "d"\npath = "../d"\n'
      )._tag,
      "Failure"
    );
  });

  it("flags admit only in tactic position", () => {
    const clean = A.join(
      [
        "theorem exists_admit : ∃ admit ramp, admit + ramp = ramp + admit := by\n  intro h\n  exact h",
        "def fun_admit : Nat → Nat := fun admit => admit\ndef lam_admit : Nat → Nat := λ admit => admit\ndef fat_admit : Nat → Nat := fun admit ↦ admit",
        "def typed (admit : Nat) : Nat := admit\ndef implicit {admit : Nat} : Nat := admit",
        "structure S where admit : Nat\ndef s : S := { admit := 1 }\ndef proj (x : S) : Nat := x .admit",
        "theorem let_admit : True := by\n  exact let admit := True; admit",
        "theorem tactic_scope : True := by\n  intro admit\n  exact admit",
      ],
      "\n"
    );
    assert.deepStrictEqual(
      W.collectDiagnostics({ source: clean, filename: "AdmitBound.lean" }),
      []
    );
    const wrap = (s: string) => `theorem t : True := by\n${s}\n`;
    const dec =
      "def f : Nat → Nat | 0 => 0 | n + 1 => f (n + 1)\ndecreasing_by admit\n";
    const closer =
      "theorem t : True := absurd (rfl : 1 = 1) (by skip; admit)\n";
    const cases: ReadonlyArray<readonly [string, string, string]> = [
      ["by.lean", "theorem t : False := by admit\n", "1"],
      ["ln.lean", "theorem t : False := by\n  admit\n", "2"],
      ["f.lean", wrap("  first | admit | trivial"), "2"],
      ["p.lean", "theorem t : True := by (admit)\n", "1"],
      ["a.lean", wrap("  case _ => admit"), "2"],
      ["s.lean", wrap("  have h : True := trivial; admit"), "2"],
      ["m.lean", wrap("  match () with\n  | () => admit"), "3"],
      ["b.lean", "theorem t : True := by { admit }\n", "1"],
      ["d.lean", wrap("  · admit"), "2"],
      ["g.lean", dec, "2"],
      ["i.lean", wrap("  simp\n  admit"), "3"],
      ["j.lean", wrap("  simpa\n  admit"), "3"],
      ["k.lean", closer, "1"],
      ["l.lean", wrap("  if h : True then admit else admit"), "2"],
      ["n.lean", wrap("  iterate 1 admit"), "2"],
      ["o.lean", wrap("  foo in admit"), "2"],
      ["q.lean", wrap("  stop admit"), "2"],
      ["r.lean", wrap("  . admit"), "2"],
      ["t.lean", wrap("  intro\n  admit"), "3"],
      ["u.lean", wrap("  intro\n  (admit)"), "3"],
      ["v.lean", wrap("  simp at *\n  admit"), "3"],
      ["w.lean", wrap("  all_goals simp at *\n  admit"), "3"],
      ["x.lean", wrap("  exact h\n  (admit)"), "3"],
      [
        "y.lean",
        wrap("  have := fun x ↦ x\n  induction n with\n  | zero => admit"),
        "4",
      ],
    ];
    for (const [filename, source, line] of cases)
      assert.deepStrictEqual(
        A.map(
          W.collectDiagnostics({ source, filename }),
          (f) => `${String(f.line)}:${f.code}`
        ),
        [`${line}:PROOFSEAM_FORBIDDEN_SYNTAX`]
      );
  });

  it.live("rejects effect/cli built-in flags in witness CLI", () =>
    E.gen(function* () {
      const version = yield* runCli(["--version"]);
      assert.strictEqual(version.exitCode, 0);
      assert.strictEqual(version.output, "1.0.0");
      for (const args of [
        ["explain", "PROOFSEAM_FORBIDDEN_SYNTAX", "--log-level", "debug"],
        ["explain", "PROOFSEAM_FORBIDDEN_SYNTAX", "-hx"],
        ["--completions", "bash"],
        ["-v"],
        ["-vh"],
        ["-vv"],
        ["-h=1"],
        ["--wizard"],
      ]) {
        const ex = yield* E.exit(runCli(args));
        has(msgOf(ex), "Unknown");
      }
    })
  );
});
