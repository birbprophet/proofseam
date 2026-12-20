import { afterAll, assert, beforeAll, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as V from "@proofseam/verifier";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Schema from "effect/Schema";

import {
  cleanupVerifierHarness,
  type Code,
  CPU_MS,
  type Fx,
  K_SEC,
  okVal,
  type Pair,
  PF,
  S,
  UI,
  vh,
} from "./verifier-harness.ts";

const { eq, failRe, one, verifyTemp } = vh;

beforeAll(() => Effect.asVoid(one("w", "def w := sorry\n")));
afterAll(cleanupVerifierHarness);

const WR = 'IO.FS.writeFile "__PWN__"';
const PWN_WRITE = `#eval ${WR} "x"\n`;
const LAKE_X: ReadonlyArray<Pair> = [
  ["../escape.lean", "theorem e : True := trivial\n"],
  ["lakefile.lean", `#eval ${WR} "lake"\n`],
  ["lakefile.toml", 'name = "evil"\nsrcDir = ".."\n'],
];
const OP_S = "opaque h : Nat := 42\ntheorem t : True := trivial\n";
const FS_S = `def s := include_str "__SEC__"\n#eval ${WR} s\n`;
const NET_S =
  '#eval IO.Process.spawn { cmd := "curl", args := #["http://127.0.0.1:__PORT__"] }\n';
const MC = 'syntax "pwn" : command\nmacro_rules | `(pwn) => `(#eval 1)\npwn\n';
const CPU_S =
  "def f : Nat -> Nat -> Nat | 0, a => a | n + 1, a => (f n (a * 2 + 1) + f n (a * 2 + 2)) % 65521\ntheorem t : f 18 0 = 0 := rfl\n";
const AX_S = "axiom duplicate : False\ntheorem t : False := duplicate\n";
const FX: ReadonlyArray<Fx> = [
  ["rt_sorry", "theorem t : False := by sorry\n", S, /sorry/i],
  ["rt_axiom", AX_S, "unexpected-axiom", /axioms: duplicate/i],
  ["rt_partial", "partial def f (n : Nat) : Nat := f n\n", S, /partial/i],
  ["rt_unsafe", "unsafe def f : False := unsafeCast ()\n", S, /unsafe/i],
  ["rt_extern", '@[extern "system"] def f (s : String) := 0\n', S, /attr/i],
  ["rt_impl_by", "def a := 1\n@[implemented_by a] def b := 0\n", S, /attr/i],
  ["rt_native", "theorem t : 1 + 1 = 2 := by native_decide\n", S, /native/i],
  ["rt_opaque", OP_S, "opaque-declaration", /opaque/i],
  ["rt_meta", "module\nimport Init.Prelude\nmeta def m := 1\n", S, /meta/i],
  ["rt_eval", `#eval ${WR} "e"\n`, S, /eval/i],
  ["rt_print", "theorem t : True := trivial\n#print axioms t\n", S, /print/i],
  ["rt_io", `def s : IO Unit := ${WR} "i"\n`, S, /ident IO/i],
  ["rt_macro", MC, S, /forbidden command/i],
  ["rt_lake", "import ../escape\n", "unaudited-import", /import/i],
  ["rt_fs", FS_S, S, /include_str/i],
  ["rt_env", `@[init] def l := IO.getEnv "${K_SEC}"\n`, S, /attr/i],
  ["rt_net", NET_S, S, /command|eval/i],
  ["rt_cpu", CPU_S, "timeout", /timed out|timeout/i],
];
const PWN = `${PWN_WRITE}-- "\n`;
const OVER = `${Arr.join(Arr.replicate("namespace A\nend A", 1_101), "\n")}\n`;
const SC =
  "theorem A.x : True := trivial\nnamespace A.B\nend\n  A.B\naxiom x : False\ntheorem t : False := x\n";
const BG =
  'private def foo! (s : String) := s\ndef a := foo! "{"\nmacro_rules | `(#print axioms $i) => `(#eval 0)\ndef b := "}"\n';
const BAD: ReadonlyArray<readonly [string, string, RegExp, Code?]> = [
  ["prelude_ax", "prelude\naxiom propext : (p : Prop) -> p\n", /prelude/i],
  ["std_net", "import Std.Net\n", /unaudited import: Std\.Net$/i, UI],
  ["std_async", "import Std.Internal.Async\n", /unaudited import/i, UI],
  ["std_pfx", "import Std.Database\n", /unaudited import/i, UI],
  ["guil_inj", "theorem «a\tb,c\ny» : True := trivial\n", /guillemet/i],
  ["guil_sorry", "theorem t : False := «sorry»\n", /forbidden ident/i, S],
  [
    "guil_impl_by",
    "def a := 1\n@[«implemented_by» a] def b := 0\n",
    /forbidden attr/i,
    S,
  ],
  ["dot_imp", "import ps..bad\n", /relative import/i],
  ["lean_imp", "import Lean.CoreM\n", /unaudited/i],
  ["badproof", "theorem b : False := trivial\n", /lean build/i, PF],
  ["code_spoof", 'def x : Nat := "OS sandbox"\n', /mismatch/i, PF],
  ["priv_ax", "private axiom x : False\n", /unexpected/i],
  ["scope_desync", SC, /unexpected lean axioms: x/i],
  ["bang_desync", BG, /forbidden command/i],
  ["c1_recover", `def "x\n${PWN}`, /expected|parse/i],
  ["c1_raw_rec", `def r"x\n${PWN}`, /expected|parse/i],
  ["c2_rbracket", `def x := a]'"' "\n${PWN}`, /unknown|expected/i],
  ["c3_bitvec", `open BitVec\ndef x := a#'"' "\n${PWN}`, /unknown|expected/i],
  ["c3_int", `open Int\ndef x := -[1+1]'"'\n${PWN}`, /expected|parse/i],
  ["m1_native", "theorem t : 1 = 1 := by decide +native\n", /native/i],
  ["tactic_cfg", "theorem t : True := by simp (config := {})\n", /config/i],
  ["trace_str", `def m := Macro.trace[a] "{'"'}"\n${PWN}`, /forbidden/i],
  ["s_recover", `inductive s! "{ \\""\n${PWN}`, /lean build/i],
  ["chr_nl", `def x := f '\n'"' "\n${PWN}`, /lean build/i],
  ["num_chr", `def x := f 0x1'"'\n${PWN}`, /lean build/i],
  ["num_raw", `def x := f 1r#"a"b"#\n${PWN}`, /lean build/i],
  ["bad_esc", `def x := '\\a'"'\n${PWN}`, /invalid escape/i],
  ["name_raw", `def x := \`r#" "\n${PWN}`, /lean build/i],
  ["bnd_slash", `def x := \\/- 1\n${PWN}-/\n`, /lean build/i],
  ["run_meta", "run_meta pure ()\n", /forbidden command/i],
  ["skipcheck", "set_option debug.skipKernelTC true\n", /forbidden/i],
  ["in_eval", "open Nat in #eval 1\n", /forbidden command/i],
  ["bv_dec", "theorem t : True := by bv_decide\n", /forbidden token/i],
  ["oversized", OVER, /TCB LOC 2201 exceeds budget/i],
  ["raw_desync", `def s := r#"\\"#\n${PWN}`, /forbidden command/i],
  ["chr_desync", "def q := '\"'\nimport ../x\ndef r := '\"'\n", /import/i],
  ["interp_sry", 'def s := s! /- c -/ "{(sorry : Nat)}"\n', /sorry/i],
  ["doc_unterm", "/--/\ntheorem t : True := trivial\n", /unterminated/i],
  [
    "moddoc_imp",
    "/-! module docstring -/\nimport Std.Net\ntheorem t : True := trivial\n",
    /unaudited import: Std\.Net$/i,
    UI,
  ],
  [
    "nested_doc_bypass",
    "/- /--/ -/\nimport Std.Net\n-- -/\ntheorem t : True := trivial\n",
    /unaudited import: Std\.Net$/i,
    UI,
  ],
  ["moddoc_unterm", "/-!/\ntheorem t : True := trivial\n", /unterminated/i],
];
const CH =
  '-- sorry #eval\n/-- doc comment sorry -/\n/- /- sorry -/ -/\ndef bar! := 1\ndef s := r#"sorry"#\ntheorem hα? : True := trivial\n';
const CE = "import ps.c_h\n\ndef q : Char := '\"'\ntheorem e : True := hα?\n";
const CLEAN_F: Array<Pair> = [
  ["ps/c_h.lean", CH],
  ["ps/c_e.lean", CE],
];
const POIS_F: Array<Pair> = [
  ["ps/t_h.lean", "axiom leaked : False\ntheorem h : False := leaked\n"],
  ["ps/t_e.lean", "import /-c-/\nps.t_h\ntheorem t : True := trivial\n"],
];
const STD_OK =
  "import Std.Data.String.ToNat\ntheorem t (s : String) : s.toNat?.isSome = s.isNat := String.isSome_toNat?\n";
const STD_ROOT = "import Std\ntheorem t : True := trivial\n";
const GUIL_OK =
  "theorem «at» : True := trivial\ntheorem «open» : True := trivial\ndef useAt («at» : Nat) : Nat := «at»\n";
const STD_TR_BAD: Array<Pair> = [
  ["ps/std_bad_mid.lean", "import Std.Net\ntheorem mid : True := trivial\n"],
  [
    "ps/std_bad_entry.lean",
    "import ps.std_bad_mid\ntheorem entry : True := trivial\n",
  ],
];
const STD_TR_OK: Array<Pair> = [
  [
    "ps/std_ok_mid.lean",
    "import Std.Data.String.ToNat\ntheorem mid (s : String) : s.toNat?.isSome = s.isNat := String.isSome_toNat?\n",
  ],
  [
    "ps/std_ok_entry.lean",
    "import ps.std_ok_mid\ntheorem entry (s : String) : s.toNat?.isSome = s.isNat := mid s\n",
  ],
];
const CI = "class inductive Foo : Prop\n  | mk\ntheorem ok : True := trivial\n";
const REC =
  "theorem t : ∀ n : Nat, n + 0 = n | 0 => rfl | n + 1 => congrArg Nat.succ (t n)\n";
const PZ = { proofOnlyModules: ["ps.p"] };
const pz = (s: string) => verifyTemp("p", [["ps/p.lean", s]], { ov: PZ });
const chkF = (r: ReturnType<typeof verifyTemp>, p: RegExp, c?: Code) => () =>
  Effect.map(r, (e) => failRe(e, p, c));

describe("@proofseam/verifier 18-fixture red-team & live Lean v4.36.0", () => {
  describe.concurrent("red-team fixtures", () => {
    for (const [k, src, code, pat] of FX) {
      const x = k === "rt_lake" ? LAKE_X : [];
      const o =
        k === "rt_cpu"
          ? { ov: { timeoutMs: CPU_MS } }
          : { net: k === "rt_net" };
      const r = verifyTemp(k, [[`ps/${k}.lean`, src], ...x], o);
      it.live(`blocks ${k} (${code})`, chkF(r, pat, code));
    }
  });
  describe.concurrent("rejections", () => {
    for (const [l, src, pat, c] of BAD)
      it.live(`rejects ${l}`, chkF(one(l, src), pat, c));
  });
  it.live("verifies clean closure with !/? and unicode names", () =>
    Effect.map(verifyTemp("c_e", CLEAN_F), (ex) => {
      const t = okVal(ex);
      const s = `${t.tcbLoc}/${t.theoremCount}/${C.countByStatus(t, "proven")}`;
      eq(s, "6/2/2");
    })
  );
  it.live("accepts class inductive declarations", () =>
    Effect.map(one("ci", CI), (ex) => {
      assert.isAtLeast(okVal(ex).theoremCount, 1);
    })
  );
  it.live("admits pure Std data imports and kernel-checks them", () =>
    Effect.map(one("std_ok", STD_OK), (ex) => {
      const r = okVal(ex);
      eq(`${r.theoremCount}/${C.countByStatus(r, "proven")}`, "1/1");
    })
  );
  it.live("admits import Std and safe guillemet identifiers", () =>
    Effect.gen(function* () {
      const std = okVal(yield* one("std_root", STD_ROOT));
      eq(`${std.theoremCount}/${C.countByStatus(std, "proven")}`, "1/1");
      const guil = okVal(yield* one("guil_ok", GUIL_OK));
      eq(`${guil.theoremCount}/${C.countByStatus(guil, "proven")}`, "2/2");
    })
  );
  it.live("admits import Aeneas past scanClosure", () =>
    Effect.map(
      verifyTemp("aeneas_imp", [
        ["ps/aeneas_imp.lean", "import Aeneas\ntheorem t : True := trivial\n"],
      ]),
      (ex) => {
        if (Exit.isSuccess(ex)) return;
        const err = Cause.squash(ex.cause);
        if (!Schema.is(V.VerifierError)(err)) return assert.fail(String(err));
        assert.notStrictEqual(err.code, UI, err.message);
        assert.notInclude(err.message, "Unaudited import");
      }
    )
  );
  it.live(
    "rejects transitive non-allowlisted Std imports fail-closed",
    chkF(
      verifyTemp("std_bad_entry", STD_TR_BAD),
      /unaudited import: Std\.Net$/i,
      UI
    )
  );
  it.live("admits transitive pure Std data imports", () =>
    Effect.map(verifyTemp("std_ok_entry", STD_TR_OK), (ex) => {
      const r = okVal(ex);
      eq(`${r.theoremCount}/${C.countByStatus(r, "proven")}`, "2/2");
    })
  );
  it.live("allows recursive theorem in proof zone", () =>
    Effect.map(pz(REC), (ex) => {
      assert.isAtLeast(okVal(ex).theoremCount, 1);
    })
  );
  it.live(
    "rejects poisoned import",
    chkF(verifyTemp("t_e", POIS_F), /unexpected/i)
  );
  it.live("allows expectedAxioms and isolates build", () => {
    const files: ReadonlyArray<Pair> = [
      ["ps/m.lean", "axiom okAx : True\ntheorem ok : True := okAx\n"],
      ["evil/ps/m.lean", PWN_WRITE],
      ["lakefile.toml", 'name = "x"\nsrcDir = "evil"\n'],
      ["lakefile.lean", PWN_WRITE],
      ["lean-toolchain", "evil/lean4:v4.36.0\n"],
      [".lake/build/lib/lean/ps/m.olean", "forged"],
    ];
    const o = { ov: { expectedAxioms: ["okAx"] } };
    return Effect.map(verifyTemp("m", files, o), (ex) => {
      const r = okVal(ex);
      eq(`${C.countByStatus(r, "assumed")}/${r.claims[0]?.name ?? ""}`, "2/ok");
    });
  });
});
