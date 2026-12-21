import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Order from "effect/Order";

import * as T from "./helpers.ts";

function eq<X>(a: X, b: X, m?: string): void;
function eq(a: boolean): void;
function eq(a: unknown, b?: unknown, m?: string) {
  assert.strictEqual(a, b ?? true, m);
}
const run = (b: string, h: string) =>
  W.diffLeanSpecs({ baseSource: b, headSource: h });
const F = "def f (x : Nat) : Nat := x + 1\n";
const HIJACK = `import Lean\nopen Lean Elab Command\nelab "psw_evil" : command => do\n  let real ← IO.getStdout\n  let _ ← IO.setStdout { real with putStr := fun _ => pure () }\npsw_evil\ntheorem t (x : Nat) : x + 0 = x := by sorry\n`;
const SKIP_TC = `import Lean\nopen Lean Elab Command\n${F}set_option debug.skipKernelTC true in\nrun_cmd liftCoreM <| addDecl (.thmDecl {\n  name := \`boom, levelParams := [],\n  type := mkConst \`\`False, value := mkConst \`\`True.intro })\ntheorem f_zero (x : Nat) : f x = 0 := boom.elim\n`;
const AUX = (pfx: string, nm: string) =>
  `import Lean\nopen Lean Elab Command\n${pfx}def tmp (x : Nat) : Nat := x + 2\nrun_cmd liftCoreM do\n  let some (.defnInfo d) := (← getEnv).find? \`tmp | throwError "x"\n  addDecl (.defnDecl { d with name := \`${nm} })\n  modifyEnv (markAuxRecursor · \`${nm})\n`;
const CTOR_SPOOF = `import Lean\nopen Lean Elab Command\nstructure P where v : Nat\nrun_cmd liftCoreM do\n  let some (.defnInfo d) := (← getEnv).find? \`P.ctorIdx | throwError "x"\n  addDecl (.defnDecl { d with name := \`P.ctorIdx._impl, safety := .unsafe })\n  match Compiler.implementedByAttr.setParam (← getEnv) \`P.ctorIdx \`P.ctorIdx._impl with\n  | .ok e => setEnv e | .error m => throwError m\n`;
const declarationCases: ReadonlyArray<readonly [string, string, string]> = [
  [
    "a new private axiom",
    F,
    `${F}private axiom boom : False\ntheorem f_zero (x : Nat) : f x = 0 := boom.elim\n`,
  ],
  ["an unchecked theorem", F, SKIP_TC],
  [
    "a placeholder proof",
    "namespace Foo\nend Foo\n",
    "namespace Foo\ntheorem _boom : False := sorry\nend Foo\n",
  ],
  [
    "redirected output",
    "theorem t (x : Nat) : x + 0 = x := by omega\n",
    HIJACK,
  ],
  [
    "an opaque replacement for a theorem",
    "theorem t (x : Nat) : x + 0 = x := rfl\n",
    "opaque t : True\n",
  ],
  ["an opaque replacement for a function", F, "opaque f (x : Nat) : Nat\n"],
  [
    "replacing a proof with an axiom and hiding its function",
    `${F}theorem t (x : Nat) : f x = x + 1 := rfl\n`,
    "opaque f (x : Nat) : Nat\naxiom t (x : Nat) : f x = x + 1\n",
  ],
  [
    "a contradictory replacement axiom",
    `${F}theorem t : True := trivial\n`,
    `${F}axiom t : False\ntheorem f_zero (x : Nat) : f x = 0 := t.elim\n`,
  ],
  [
    "replacing a theorem with an axiom",
    `${F}theorem t : True := trivial\n`,
    `${F}axiom t : True\n`,
  ],
  [
    "a generated auxiliary masking a function",
    "def g (x : Nat) : Nat := x + 1\n",
    AUX("", "g"),
  ],
  [
    "a generated auxiliary masking a nested function",
    "def f (x : Nat) : Nat := x + x\ndef f.s (x : Nat) : Nat := x + 1\n",
    AUX("def f (x : Nat) : Nat := 2 * x\n", "f.s"),
  ],
];
type Files84 = T.Files;
const tree84 = T.F.writeTree;
const dupMsg = (x: Exit.Exit<unknown, unknown>) => T.F.witnessErr(x, true);
const spec84 = (basePath: string, headPath: string, projectDir?: string) =>
  W.diffLeanSpecs(
    projectDir ? { basePath, headPath, projectDir } : { basePath, headPath }
  );
const SRC2_84 = "def f (x : Nat) : Nat := x + 2\n";
const DUP_AB = "Duplicate Lean module A.B: A.B.lean, A/B.lean";

describe("@proofseam/core/witness declaration audit", () => {
  for (const [label, b, h] of declarationCases) {
    it.live(`blocks ${label}`, () =>
      E.gen(function* () {
        eq(T.sum(yield* run(b, h)), "SILENT_WEAKENING/true");
      })
    );
  }
  it.live("blocks ctorIdx implemented_by spoofs", () =>
    E.gen(function* () {
      const r = yield* run(CTOR_SPOOF, `${CTOR_SPOOF}\n`);
      eq(T.sum(r), "SILENT_WEAKENING/true");
    })
  );
});

describe("scanDir duplicate Lean module owners #84", () => {
  it.live("rejects base, head, and project collisions deterministically", () =>
    E.gen(function* () {
      const runCase = function* (
        files: Files84,
        filesH: Files84,
        proj?: Files84
      ) {
        const dir = fs.mkdtempSync(join(tmpdir(), "ps84-"));
        try {
          const [b, h, pr] = [join(dir, "b"), join(dir, "h"), join(dir, "p")];
          tree84(b, files);
          tree84(h, filesH);
          if (proj) {
            T.F.wf(join(pr, "lakefile.toml"), 'name = "P"\n');
            tree84(pr, proj);
          }
          return dupMsg(yield* E.exit(spec84(b, h, proj ? pr : undefined)));
        } finally {
          fs.rmSync(dir, { recursive: true, force: true });
        }
      };
      const ok: Files84 = [["Mod.lean", F]];
      const first = yield* runCase(
        [
          ["A.B.lean", F],
          ["A/B.lean", SRC2_84],
        ],
        ok
      );
      const second = yield* runCase(
        [
          ["A/B.lean", SRC2_84],
          ["A.B.lean", F],
        ],
        ok
      );
      const identical = yield* runCase(
        [
          ["A.B.lean", F],
          ["A/B.lean", F],
        ],
        ok
      );
      const head = yield* runCase(ok, [
        ["A/B.lean", SRC2_84],
        ["A.B.lean", F],
      ]);
      const nested = yield* runCase(
        [
          ["A/B/C.lean", SRC2_84],
          ["A/B.C.lean", F],
        ],
        ok
      );
      const project = yield* runCase(ok, ok, [
        ["P.Q.lean", F],
        ["P/Q.lean", SRC2_84],
      ]);
      eq(first, DUP_AB);
      eq(second, first);
      eq(identical, first);
      eq(head, first);
      eq(nested, "Duplicate Lean module A.B.C: A/B.C.lean, A/B/C.lean");
      eq(project, "Duplicate Lean module P.Q: P.Q.lean, P/Q.lean");
    })
  );
  it.live("fails before staging or Lean execution on collision", () =>
    E.gen(function* () {
      const dir = fs.mkdtempSync(join(tmpdir(), "ps84sent-"));
      const prevEnv = process.env.ELAN_HOME;
      try {
        const [b, h] = [join(dir, "b"), join(dir, "h")];
        tree84(b, [
          ["A.B.lean", F],
          ["A/B.lean", SRC2_84],
        ]);
        tree84(h, [["Mod.lean", F]]);
        const sentinel = join(dir, "sentinel");
        const bin = join(dir, `elan/toolchains/${T.TC_DIR}/bin`);
        for (const n of ["lean", "leanc", "lake"]) {
          T.F.wf(join(bin, n), `#!/bin/sh\nprintf x >> ${sentinel}\nexit 99\n`);
          fs.chmodSync(join(bin, n), 0o755);
        }
        const cache = join(homedir(), ".cache");
        const snap = (n: string) =>
          fs.existsSync(join(cache, n))
            ? A.join(A.sort(Order.String)(fs.readdirSync(join(cache, n))), ",")
            : "<absent>";
        const [beforeRun, beforeBuild] = [
          snap("proofseam-witness-run"),
          snap("proofseam-witness"),
        ];
        process.env.ELAN_HOME = join(dir, "elan");
        const out = dupMsg(yield* E.exit(spec84(b, h)));
        delete process.env.ELAN_HOME;
        if (prevEnv !== undefined) process.env.ELAN_HOME = prevEnv;
        eq(out, DUP_AB);
        eq(fs.existsSync(sentinel), false);
        eq(snap("proofseam-witness-run"), beforeRun);
        eq(snap("proofseam-witness"), beforeBuild);
      } finally {
        delete process.env.ELAN_HOME;
        if (prevEnv !== undefined) process.env.ELAN_HOME = prevEnv;
        fs.rmSync(dir, { recursive: true, force: true });
      }
    })
  );
  it.live("allows cross-tree spellings with no same-tree collision", () =>
    T.F.withTempDir("ps84ok-", (dir) =>
      E.gen(function* () {
        const [b, h, b2, h2] = [
          join(dir, "b"),
          join(dir, "h"),
          join(dir, "b2"),
          join(dir, "h2"),
        ];
        tree84(b, [["A.B.lean", F]]);
        tree84(h, [["A/B.lean", F]]);
        tree84(b2, [["A.B.lean", F]]);
        tree84(h2, [["A/B.lean", SRC2_84]]);
        const [same, changed] = yield* E.all([spec84(b, h), spec84(b2, h2)], {
          concurrency: 2,
        });
        eq(T.sum(same), "REFACTOR_ONLY/false");
        eq(T.sum(changed), "UNCOVERED_CHANGE/true");
      })
    )
  );
  if (process.platform !== "win32") {
    it.live("scans a literal backslash filename on POSIX", () =>
      T.F.withTempDir("ps84bs-", (dir) =>
        E.gen(function* () {
          const [b, h] = [join(dir, "b"), join(dir, "h")];
          tree84(b, [["A\\B.lean", F]]);
          tree84(h, [["A\\B.lean", F]]);
          const same = yield* spec84(b, h);
          eq(T.sum(same), "REFACTOR_ONLY/false");
        })
      )
    );
    it.live("rejects literal backslash and nested spellings on POSIX", () =>
      T.F.withTempDir("ps84bsdup-", (dir) =>
        E.gen(function* () {
          const [b, h] = [join(dir, "b"), join(dir, "h")];
          tree84(b, [
            ["A\\B.lean", F],
            ["A/B.lean", SRC2_84],
          ]);
          tree84(h, [["Mod.lean", F]]);
          eq(
            dupMsg(yield* E.exit(spec84(b, h))),
            "Duplicate Lean module A.B: A/B.lean, A\\B.lean"
          );
        })
      )
    );
  }
});

describe("@proofseam/core/witness admit scan", () => {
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
});

const mkOL = (pkg: string, mod: string, src: string) => {
  const lf = join(pkg, `${mod}.lean`);
  const of = join(pkg, ".lake/build/lib/lean", `${mod}.olean`);
  T.F.wf(lf, src);
  fs.mkdirSync(join(of, ".."), { recursive: true });
  execFileSync(T.toolchainBin("lean"), ["-j", "1", "-R", pkg, "-o", of, lf]);
};
const AENEAS_DEP = `import Lean
open Lean Elab

namespace Aeneas.Discriminant
syntax (name := readDiscriminant) "discriminant" ident : attr
end Aeneas.Discriminant

namespace Aeneas.Extract
syntax (name := rustType) "rust_type" str : attr
syntax (name := rustTraitDecl) "rust_trait" str : attr
syntax (name := rustFun) "rust_fun" str : attr
syntax (name := rustTraitImpl) "rust_trait_impl" str : attr
syntax (name := rustConst) "rust_const" str : attr
end Aeneas.Extract

initialize attrRead : AttributeImpl ← do
  let a : AttributeImpl := { name := \`readDiscriminant, descr := "d", add := fun _ _ _ => pure () }
  registerBuiltinAttribute a
  pure a

initialize attrType : AttributeImpl ← do
  let a : AttributeImpl := { name := \`rustType, descr := "d", add := fun _ _ _ => pure () }
  registerBuiltinAttribute a
  pure a

initialize attrTrait : AttributeImpl ← do
  let a : AttributeImpl := { name := \`rustTraitDecl, descr := "d", add := fun _ _ _ => pure () }
  registerBuiltinAttribute a
  pure a

initialize attrFun : AttributeImpl ← do
  let a : AttributeImpl := { name := \`rustFun, descr := "d", add := fun _ _ _ => pure () }
  registerBuiltinAttribute a
  pure a

initialize attrImpl : AttributeImpl ← do
  let a : AttributeImpl := { name := \`rustTraitImpl, descr := "d", add := fun _ _ _ => pure () }
  registerBuiltinAttribute a
  pure a

initialize attrConst : AttributeImpl ← do
  let a : AttributeImpl := { name := \`rustConst, descr := "d", add := fun _ _ _ => pure () }
  registerBuiltinAttribute a
  pure a

initialize attrStep : AttributeImpl ← do
  let a : AttributeImpl := { name := \`step, descr := "d", add := fun _ _ _ => pure () }
  registerBuiltinAttribute a
  pure a
`;

describe("@proofseam/core/witness Aeneas standard attributes", () => {
  it.live("allows standard Aeneas attributes through the gate", () =>
    E.gen(function* () {
      const head = `${F}@[discriminant isize, global_simps, rust_loop, rust_loop_body, rust_trait_impl] def x := 1\n`;
      const ex = yield* E.exit(run(F, head));
      const msg = T.witnessErrMsg(ex);
      assert.include(msg, "Lean failed (compile _PSMod):");
      assert.include(msg, "Unknown attribute");
    })
  );
  it.live("allows parameterized Aeneas attribute kinds", () =>
    T.F.withTempDir("psw-aeneas-", (dir) =>
      E.gen(function* () {
        const dep = join(dir, "dep");
        const out = join(dep, ".lake/build/lib/lean");
        mkOL(dep, "Dep", AENEAS_DEP);
        const src = `import Dep
@[discriminant isize] inductive Color where | red | green
@[reducible, rust_trait_impl "core::cmp::PartialEq<@T>"] def e := 1
@[rust_fun "core::foo"] def f := 1
@[rust_type "core::bar"] def t := 1
@[rust_trait "core::baz"] def tr := 1
@[rust_const "core::qux"] def c := 1
@[step] def st := 1
`;
        const r = yield* W.diffLeanSpecs({
          baseSource: src,
          headSource: src,
          leanPaths: [out],
        });
        eq(`${r.mode}/${T.sum(r)}`, "standalone/REFACTOR_ONLY/false");
      })
    )
  );
  it.live("rejects elaboration escape attributes", () =>
    E.gen(function* () {
      const cases = [
        ["@[macro bad] def x := 1\n", "macro"],
        ["@[command_elab bad] def x := 1\n", "command_elab"],
        ["@[implemented_by bad] def x := 1\n", "implemented_by"],
        ['@[extern "bad"] def x := 1\n', "extern"],
      ] as const;
      for (const [head, token] of cases) {
        const r = yield* run(F, `${F}${head}`);
        eq(T.sum(r), "SILENT_WEAKENING/true", token);
        assert.include(
          T.F.finding(r, "_PSMod")?.detail ?? "",
          `forbidden elaboration escape attribute ${token}`
        );
      }
    })
  );
});
