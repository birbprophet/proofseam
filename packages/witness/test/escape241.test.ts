import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";

import * as T from "./helpers.ts";

const F = "def f (x : Nat) : Nat := x + 1\n";
const run = (b: string, h: string) =>
  W.diffLeanSpecs({ baseSource: b, headSource: h });
const HEAD_ONLY: ReadonlyArray<readonly [string, string]> = [
  [
    "implemented_by",
    `${F}def g (x : Nat) : Nat := x\n@[implemented_by g] def h (x : Nat) : Nat := x + 1\n`,
  ],
  ["@[extern", `${F}@[extern "c_h"] def h (x : Nat) : Nat := x\n`],
  [
    "attribute [extern",
    `${F}def h (x : Nat) : Nat := x\nattribute [extern "c_h"] h\n`,
  ],
  ["initialize", `${F}initialize pure ()\n`],
  ["builtin_initialize", `${F}builtin_initialize pure ()\n`],
  ["run_cmd", `${F}run_cmd pure ()\n`],
  ["run_elab", `${F}run_elab pure ()\n`],
  ["run_meta", `${F}run_meta pure ()\n`],
  ["macro_rules", `${F}macro_rules | \`(tactic| trivial) => \`(tactic| rfl)\n`],
  ["elab_rules", `${F}elab_rules : tactic | \`(tactic| trivial) => pure ()\n`],
  ["native_decide", `${F}theorem n : 2 + 2 = 4 := by native_decide\n`],
  ["+native", `${F}theorem n : 2 + 2 = 4 := by decide +native\n`],
  ["#print", `${F}#print f\n`],
  ["opaque", `${F}opaque g : Nat\n`],
  ["axiom", `${F}axiom g : False\n`],
  ["sorry", `${F}theorem s : False := sorry\n`],
  ["sorryAx", `${F}theorem s : False := sorryAx False false\n`],
  ["admit", `${F}theorem s : False := by admit\n`],
  [
    "native_decide in an interpolation hole",
    `${F}def m := s!"ok {(by native_decide : 2 + 2 = 4)}"\n`,
  ],
  ["an unterminated string", `${F}def u := "open\nrun_cmd pure ()\n`],
  [
    "run_cmd after a bang-string lexer desync",
    `${F}def a : Nat := panic!"{"\nrun_cmd pure ()\ndef b := "}"\n`,
  ],
  [
    "native_decide behind a char literal in a hole",
    `${F}def m := s!"{('}', (by native_decide : 2 + 2 = 4)).1}"\n`,
  ],
  [
    "guillemet implemented_by",
    `${F}def g (x : Nat) : Nat := x\n@[«implemented_by» g] def h (x : Nat) : Nat := x + 1\n`,
  ],
  [
    "run_cmd after a lambda char-literal desync",
    `${F}def k : Char → Nat := λ'"' => 0\nrun_cmd pure ()\n-- "\n`,
  ],
  [
    "run_cmd after a dbg_trace interpolation desync",
    `${F}def a : Nat := dbg_trace "{"--"}"; 0 run_cmd pure ()\n`,
  ],
  [
    "run_cmd after an unbalanced plain string and a dbg_trace desync",
    `${F}def b : String := "{"\ndef a : Nat := dbg_trace "{"--"}"; 0 run_cmd pure ()\n`,
  ],
  [
    "run_cmd after a multi-line guillemet identifier",
    `${F}def «a\n" » : Nat := 0\nrun_cmd pure ()\n-- "\n`,
  ],
  [
    "run_cmd after a dotted raw-string desync",
    `${F}def x := Foo.r#""\nrun_cmd pure ()\ndef y := ""#\n`,
  ],
  [
    "native := true",
    `${F}theorem n : 2 + 2 = 4 := by decide (native := true)\n`,
  ],
  [
    "a positional decide config",
    `${F}theorem n : 2 + 2 = 4 := by decide (config := ⟨false, true, true, false⟩)\n`,
  ],
  [
    "a decide config value",
    `${F}theorem n : 2 + 2 = 4 := by decide (kernel := true)\n`,
  ],
  ["include_str", `${F}def s : String := include_str "/dev/null"\n`],
  [
    "an autoParam over a user Syntax constant",
    `${F}def stx : Lean.Syntax := Lean.Syntax.missing\ndef g (h : autoParam True stx) : Nat := 0\ndef y : Nat := g\n`,
  ],
  [
    "a structure autoParam over an implemented_by Syntax constant",
    `${F}unsafe def mk : Lean.Syntax := Lean.Syntax.missing\nunsafe def stx : Lean.Syntax := mk\nstructure S where\n  h : autoParam True stx\ndef s : S := {}\n`,
  ],
  ["an unsafe term", `${F}def k : Nat := unsafe 1\n`],
  ["an unsafe declaration", `${F}unsafe def k : Nat := 1\n`],
  [
    "a token antiquotation in a notation",
    `${F}def x : Lean.TSyntax \`term := Lean.quote (1 : Nat)\nnotation "fooo" => (1 : Nat) +%$x 1\ndef k : Nat := fooo\n`,
  ],
  [
    "a grind set_option",
    `${F}theorem g : True := by\n  grind =>\n    set_option debug.skipKernelTC true in\n    tactic => trivial\n`,
  ],
  [
    "a sym set_option",
    `${F}theorem g : True := by\n  sym =>\n    set_option sat.solver "/bin/false" in\n    tactic => trivial\n`,
  ],
  [
    "a notation antiquotation",
    `${F}notation "fooo" => $(dbgTrace "x" fun _ => Lean.quote (1 : Nat))\ntheorem t : fooo = 1 := rfl\n`,
  ],
  [
    "a declaration on the left of in",
    `${F}def s : Lean.Syntax := Lean.mkAtom "x" in\ndef k : Nat := 0\n`,
  ],
  [
    "a Syntax constant built in safe Lean",
    `${F}def stx : Lean.Syntax := dbg_trace "x"; Lean.Syntax.missing\n`,
  ],
  [
    "private_decl% feeding an autoParam under try",
    `${F}def mk : Lean.Syntax := Lean.Syntax.missing\ndef t : Nat := by\n  try\n    have _ : Nat :=\n      let _ := private_decl% mk\n      let g : autoParam True t._private_1 → Nat := fun _ => 0\n      g\n    fail\n  exact 0\n`,
  ],
  [
    "a spoofed auto name",
    `${F}def g._auto_9 : Lean.Syntax := Lean.Syntax.missing\n`,
  ],
  [
    "include_str behind a coercion",
    `${F}local instance : Coe String System.FilePath := ⟨fun s => ⟨s⟩⟩\ndef s : String := include_str "/dev/null"\n`,
  ],
  [
    "a profiler server option",
    `${F}set_option trace.profiler.serve true\ndef g := 1\n`,
  ],
  ["guillemet +native", `${F}theorem n : 2 + 2 = 4 := by decide +«native»\n`],
  [
    "guillemet native := true",
    `${F}theorem n : 2 + 2 = 4 := by decide («native» := true)\n`,
  ],
  ["an unterminated char literal", `${F}def ch := 'x\nrun_cmd pure ()\n`],
  ["an unterminated guillemet identifier", `${F}def «u := 1\n`],
  [
    "run_cmd after a symbol-led unterminated char literal",
    `${F}def f := λ'/- x\n\nrun_cmd Lean.logInfo "x"\n-- -/\n`,
  ],
  [
    "native_decide after a dot-led unterminated char literal",
    `${F}def f := .'/- x\n\ntheorem n : 2 + 2 = 4 := by native_decide\n-- -/\n`,
  ],
  [
    "run_cmd after a /-/- comment opener",
    `${F}/-/- -/\nrun_cmd Lean.logInfo "x"\ndef s := "-/"\ndef c := '"'\n`,
  ],
  [
    "native_decide after a /-/- comment opener",
    `${F}/-/- -/\ntheorem n : 2 + 2 = 4 := by native_decide\ndef s := "-/"\ndef c := '"'\n`,
  ],
  [
    "native_decide after a multi-line guillemet identifier",
    `${F}theorem «a\n--» : 2 + 2 = 4 := by native_decide\n`,
  ],
  ["#eval", `${F}#eval IO.println "x"\n`],
  [
    "a user elab command",
    `import Lean\nopen Lean Elab Command in\nelab "zap" : command => logInfo "x"\n${F}`,
  ],
  ["a user macro", `${F}macro "m" : term => \`(1)\n`],
  ["@[macro] attr", `${F}@[macro foo] def x := 1\n`],
  ["@[command_elab] attr", `${F}@[command_elab foo] def x := 1\n`],
  ["a user syntax declaration", `import Lean\n${F}syntax "zz/" : term\n`],
  [
    "a kernel-skipping set_option",
    `${F}set_option debug.skipKernelTC true in\ntheorem t : True := trivial\n`,
  ],
  ["run_tac", `${F}theorem t : True := by run_tac pure ()\n`],
  [
    "run_cmd behind a \\/- token desync",
    `import Lean\n${F}theorem foo : True \\/-\nrun_cmd Lean.logInfo "x"\n-- -/\n`,
  ],
  [
    "run_cmd behind a //- token desync",
    `import Lean\n${F}def s := { x : Nat //-\nrun_cmd Lean.logInfo "x"\n-- -/\n`,
  ],
  [
    "run_cmd behind a <-- token desync",
    `import Lean\n${F}def g : IO Unit := do\n  let x <--run_cmd Lean.logInfo "x"\n`,
  ],
  [
    "run_cmd behind a Σ' quote desync",
    `import Lean\n${F}example := Σ'"' /- "\nrun_cmd Lean.logInfo "x"\n-- -/\n`,
  ],
];
const PARSE_FAIL = new Set([
  "an unterminated char literal",
  "an unterminated guillemet identifier",
  "an unterminated string",
  "native_decide after a dot-led unterminated char literal",
  "run_cmd after a symbol-led unterminated char literal",
  "run_cmd behind a <-- token desync",
  "run_cmd behind a \\/- token desync",
  "run_cmd behind a //- token desync",
  "run_cmd behind a Σ' quote desync",
]);
const ELAB_FAIL = new Set([
  "run_cmd after a lambda char-literal desync",
  "run_cmd after a dotted raw-string desync",
]);
const ESC = /elaboration escape/;
const escHits = (r: W.WitnessReport) =>
  A.filter(r.findings, (f) => ESC.test(f.detail));

describe("@proofseam/witness elaboration-escape blocklist #241", () => {
  for (const [label, head] of HEAD_ONLY) {
    it.live(`blocks head-only ${label}`, () =>
      E.gen(function* () {
        if (PARSE_FAIL.has(label)) {
          const ex = yield* E.exit(run(F, head));
          assert.include(T.witnessErrMsg(ex), "Lean parse error in head");
          return;
        }
        if (ELAB_FAIL.has(label)) {
          const ex = yield* E.exit(run(F, head));
          assert.include(T.witnessErrMsg(ex), "Lean failed (compile _PSMod):");
          return;
        }
        const r = yield* run(F, head);
        assert.strictEqual(T.sum(r), "SILENT_WEAKENING/true", label);
      })
    );
  }
  it.live("blocks an escape present only in base before replay", () =>
    E.gen(function* () {
      const r = yield* run(`${F}run_cmd pure ()\n`, F);
      assert.strictEqual(T.sum(r), "SILENT_WEAKENING/true");
      assert.match(r.findings[0]?.detail ?? "", /run_cmd.*base/);
    })
  );
  it.live("ignores escape spellings inside comments", () =>
    E.gen(function* () {
      const quiet = `${F}/-/ ok -/\n/- a /- b -/ c -/\n-- run_cmd initialize #print\n/- @[extern "x"] implemented_by +native -/\n/-- native_decide -/\ndef s := s!"ok {1}"\ndef α₁ := 1\n`;
      const r = yield* run(F, quiet);
      assert.deepStrictEqual(escHits(r), []);
    })
  );
  it.live("accepts raw-string braces, char literals, and notation quotes", () =>
    E.gen(function* () {
      const quiet = `${F}def r := r#"{x} {y}"#\ndef c := ('a', '\\'')\nnotation:max f " ⁻¹' " s => f s\ndef p := Nat.succ ⁻¹' 0\n`;
      const r = yield* run(F, quiet);
      assert.deepStrictEqual(escHits(r), []);
    })
  );
  it.live("ignores escape words inside string literals", () =>
    E.gen(function* () {
      const quiet = `${F}def r := r#"{native_decide}"#\ndef s := "run_cmd #eval elab"\ndef t := s!"{1} run_cmd"\n`;
      const r = yield* run(F, quiet);
      assert.deepStrictEqual(escHits(r), []);
    })
  );
  it.live("accepts allowlisted commands and attributes", () =>
    E.gen(function* () {
      const quiet = `${F}infixl:65 " +++ " => Nat.add\n@[simp] theorem f1 : f 1 = 2 := rfl\nset_option maxHeartbeats 400000 in\ntheorem t2 : 2 + 2 = 4 := by decide\n#check f\nnamespace A\nsection\nvariable (n : Nat)\ntheorem z : n + 0 = n := by omega\nend\nend A\nopen A in\ntheorem w : True := trivial\nstructure P where\n  v : Nat\nderiving Repr\ndef g (x : Nat) (h : x = x := by rfl) : Nat := x\nstructure Q where\n  a : Nat\n  h : a = a := by rfl\ndef q : Q := { a := g 1 }\ninductive C where\n  | a | b\nderiving BEq, Ord, DecidableEq\ntheorem s1 : f 1 = 2 := by simp! [f]\n`;
      const r = yield* run(F, quiet);
      assert.deepStrictEqual(escHits(r), []);
    })
  );
});

describe("@proofseam/witness Aeneas standard attributes", () => {
  it.live("allows standard Aeneas attributes through the gate", () =>
    E.gen(function* () {
      const head = `${F}@[discriminant isize, global_simps, rust_loop, rust_loop_body, rust_trait_impl] def x := 1\n`;
      const ex = yield* E.exit(run(F, head));
      const msg = T.witnessErrMsg(ex);
      assert.include(msg, "Lean failed (compile _PSMod):");
      assert.include(msg, "Unknown attribute");
    })
  );
});

describe("@proofseam/witness lean -j thread bound #241", () => {
  it("prefixes every lean argv with a bounded -j", () => {
    assert.deepStrictEqual(W.leanThreadArgs(1, ["-c", "x.c", "x.lean"]), [
      "-j",
      "1",
      "-c",
      "x.c",
      "x.lean",
    ]);
    assert.deepStrictEqual(W.leanThreadArgs(0, []), ["-j", "1"]);
    assert.deepStrictEqual(W.leanThreadArgs(64, []), ["-j", "8"]);
    assert.deepStrictEqual(W.leanThreadArgs(2.9, []), ["-j", "2"]);
  });
});
