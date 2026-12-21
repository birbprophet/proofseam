import * as fs from "node:fs";
import { homedir } from "node:os";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";

import { F_INC as F, H, dirSnap, sum } from "./helpers.ts";
import type { Files } from "./helpers.ts";

const {
  diff,
  diffPaths: dP,
  eq,
  finding,
  installFakeElan,
  mkOlean,
  rows,
  wf,
  withElanHome,
  withTempDir,
  witnessErr,
  writeTree: wt,
} = H;
const HIJACK = `import Lean\nopen Lean Elab Command\nelab "psw_evil" : command => do\n  let real ← IO.getStdout\n  let _ ← IO.setStdout { real with putStr := fun _ => pure () }\npsw_evil\ntheorem t (x : Nat) : x + 0 = x := by sorry\n`;
const SKIP_TC = `import Lean\nopen Lean Elab Command\n${F}set_option debug.skipKernelTC true in\nrun_cmd liftCoreM <| addDecl (.thmDecl {\n  name := \`boom, levelParams := [],\n  type := mkConst \`\`False, value := mkConst \`\`True.intro })\ntheorem f_zero (x : Nat) : f x = 0 := boom.elim\n`;
const AUX = (p: string, n: string) =>
  `import Lean\nopen Lean Elab Command\n${p}def tmp (x : Nat) : Nat := x + 2\nrun_cmd liftCoreM do\n  let some (.defnInfo d) := (← getEnv).find? \`tmp | throwError "x"\n  addDecl (.defnDecl { d with name := \`${n} })\n  modifyEnv (markAuxRecursor · \`${n})\n`;
const CTOR = `import Lean\nopen Lean Elab Command\nstructure P where v : Nat\nrun_cmd liftCoreM do\n  let some (.defnInfo d) := (← getEnv).find? \`P.ctorIdx | throwError "x"\n  addDecl (.defnDecl { d with name := \`P.ctorIdx._impl, safety := .unsafe })\n  match Compiler.implementedByAttr.setParam (← getEnv) \`P.ctorIdx \`P.ctorIdx._impl with\n  | .ok e => setEnv e | .error m => throwError m\n`;
const [SRC2, DUP_AB] = [
  "def f (x : Nat) : Nat := x + 2\n",
  "Duplicate Lean module A.B: A.B.lean, A/B.lean",
];
const dM = (x: Parameters<typeof witnessErr>[0]) => witnessErr(x, true);
const dRows = rows(
  [
    `${F} || ${F}private axiom boom : False\ntheorem f_zero (x : Nat) : f x = 0 := boom.elim\n`,
    `${F} || ${SKIP_TC}`,
    "namespace Foo\nend Foo\n || namespace Foo\ntheorem _boom : False := sorry\nend Foo\n",
    `theorem t (x : Nat) : x + 0 = x := by omega\n || ${HIJACK}`,
    "theorem t (x : Nat) : x + 0 = x := rfl\n || opaque t : True\n",
    `${F} || opaque f (x : Nat) : Nat\n`,
    `${F}theorem t (x : Nat) : f x = x + 1 := rfl\n || opaque f (x : Nat) : Nat\naxiom t (x : Nat) : f x = x + 1\n`,
    `${F}theorem t : True := trivial\n || ${F}axiom t : False\ntheorem f_zero (x : Nat) : f x = 0 := t.elim\n`,
    `${F}theorem t : True := trivial\n || ${F}axiom t : True\n`,
    `def g (x : Nat) : Nat := x + 1\n || ${AUX("", "g")}`,
    `def f (x : Nat) : Nat := x + x\ndef f.s (x : Nat) : Nat := x + 1\n || ${AUX("def f (x : Nat) : Nat := 2 * x\n", "f.s")}`,
    `${CTOR} || ${CTOR}\n`,
  ],
  " || "
);

describe("@proofseam/core/witness declaration audit", () => {
  it.live("blocks all unsafe declarations and spoofs", () =>
    E.forEach(
      dRows,
      ([b, h = ""]) =>
        E.map(diff(b, h), (r) => eq(sum(r), "SILENT_WEAKENING/true")),
      { concurrency: 2 }
    )
  );
});

describe("scanDir duplicate Lean module owners #84", () => {
  it.live(
    "rejects base, head, project collisions deterministically and fails before Lean",
    () =>
      E.gen(function* () {
        const ok: Files = [["Mod.lean", F]];
        const cases: ReadonlyArray<
          readonly [Files, Files, Files | undefined, string]
        > = [
          [
            [
              ["A.B.lean", F],
              ["A/B.lean", SRC2],
            ],
            ok,
            undefined,
            DUP_AB,
          ],
          [
            [
              ["A/B.lean", SRC2],
              ["A.B.lean", F],
            ],
            ok,
            undefined,
            DUP_AB,
          ],
          [
            [
              ["A.B.lean", F],
              ["A/B.lean", F],
            ],
            ok,
            undefined,
            DUP_AB,
          ],
          [
            ok,
            [
              ["A/B.lean", SRC2],
              ["A.B.lean", F],
            ],
            undefined,
            DUP_AB,
          ],
          [
            [
              ["A/B/C.lean", SRC2],
              ["A/B.C.lean", F],
            ],
            ok,
            undefined,
            "Duplicate Lean module A.B.C: A/B.C.lean, A/B/C.lean",
          ],
          [
            ok,
            ok,
            [
              ["P.Q.lean", F],
              ["P/Q.lean", SRC2],
            ],
            "Duplicate Lean module P.Q: P.Q.lean, P/Q.lean",
          ],
        ];
        for (const [bf, hf, pf, exp] of cases)
          yield* withTempDir("ps84-", (d) =>
            E.gen(function* () {
              const [b, h, pr] = [join(d, "b"), join(d, "h"), join(d, "p")];
              wt(b, bf);
              wt(h, hf);
              if (pf) {
                wf(join(pr, "lakefile.toml"), 'name = "P"\n');
                wt(pr, pf);
              }
              eq(dM(yield* E.exit(dP(b, h, pf ? pr : undefined))), exp);
            })
          );
        yield* withTempDir("ps84sent-", (d) =>
          E.gen(function* () {
            const [b, h] = [join(d, "b"), join(d, "h")];
            wt(b, [
              ["A.B.lean", F],
              ["A/B.lean", SRC2],
            ]);
            wt(h, ok);
            const { elan, sentinel } = installFakeElan(d);
            const cache = join(homedir(), ".cache");
            const [br, bb] = [
              dirSnap(join(cache, "proofseam-witness-run")),
              dirSnap(join(cache, "proofseam-witness")),
            ];
            eq(dM(yield* withElanHome(elan, E.exit(dP(b, h)))), DUP_AB);
            eq(fs.existsSync(sentinel), false);
            eq(
              `${dirSnap(join(cache, "proofseam-witness-run"))}/${dirSnap(join(cache, "proofseam-witness"))}`,
              `${br}/${bb}`
            );
          })
        );
      })
  );

  it.live(
    "allows cross-tree spellings and handles POSIX backslash collisions",
    () =>
      withTempDir("ps84ok-", (d) =>
        E.gen(function* () {
          const [b, h, b2, h2] = [
            join(d, "b"),
            join(d, "h"),
            join(d, "b2"),
            join(d, "h2"),
          ];
          wt(b, [["A.B.lean", F]]);
          wt(h, [["A/B.lean", F]]);
          wt(b2, [["A.B.lean", F]]);
          wt(h2, [["A/B.lean", SRC2]]);
          const [same, chg] = yield* E.all([dP(b, h), dP(b2, h2)], {
            concurrency: 2,
          });
          eq(
            `${sum(same)}/${sum(chg)}`,
            "REFACTOR_ONLY/false/UNCOVERED_CHANGE/true"
          );
          if (process.platform !== "win32") {
            const [s1, s2, s3, s4] = [
              join(d, "s1"),
              join(d, "s2"),
              join(d, "s3"),
              join(d, "s4"),
            ];
            wt(s1, [["A\\B.lean", F]]);
            wt(s2, [["A\\B.lean", F]]);
            wt(s3, [
              ["A\\B.lean", F],
              ["A/B.lean", SRC2],
            ]);
            wt(s4, [["Mod.lean", F]]);
            eq(sum(yield* dP(s1, s2)), "REFACTOR_ONLY/false");
            eq(
              dM(yield* E.exit(dP(s3, s4))),
              "Duplicate Lean module A.B: A/B.lean, A\\B.lean"
            );
          }
        })
      )
  );
});

const w = (s: string) => `theorem t : True := by\n${s}\n`;
const admitRows = rows(
  [
    "by.lean || theorem t : False := by admit\n || 1",
    "ln.lean || theorem t : False := by\n  admit\n || 2",
    `f.lean || ${w("  first | admit | trivial")} || 2`,
    "p.lean || theorem t : True := by (admit)\n || 1",
    `a.lean || ${w("  case _ => admit")} || 2`,
    `s.lean || ${w("  have h : True := trivial; admit")} || 2`,
    `m.lean || ${w("  match () with\n  | () => admit")} || 3`,
    "b.lean || theorem t : True := by { admit }\n || 1",
    `d.lean || ${w("  · admit")} || 2`,
    "g.lean || def f : Nat → Nat | 0 => 0 | n + 1 => f (n + 1)\ndecreasing_by admit\n || 2",
    `i.lean || ${w("  simp\n  admit")} || 3`,
    `j.lean || ${w("  simpa\n  admit")} || 3`,
    "k.lean || theorem t : True := absurd (rfl : 1 = 1) (by skip; admit)\n || 1",
    `l.lean || ${w("  if h : True then admit else admit")} || 2`,
    `n.lean || ${w("  iterate 1 admit")} || 2`,
    `o.lean || ${w("  foo in admit")} || 2`,
    `q.lean || ${w("  stop admit")} || 2`,
    `r.lean || ${w("  . admit")} || 2`,
    `t.lean || ${w("  intro\n  admit")} || 3`,
    `u.lean || ${w("  intro\n  (admit)")} || 3`,
    `v.lean || ${w("  simp at *\n  admit")} || 3`,
    `w.lean || ${w("  all_goals simp at *\n  admit")} || 3`,
    `x.lean || ${w("  exact h\n  (admit)")} || 3`,
    `y.lean || ${w("  have := fun x ↦ x\n  induction n with\n  | zero => admit")} || 4`,
  ],
  " || "
);

describe("@proofseam/core/witness admit scan", () => {
  it("flags admit only in tactic position", () => {
    const clean =
      "theorem exists_admit : ∃ admit ramp, admit + ramp = ramp + admit := by\n  intro h\n  exact h\ndef fun_admit : Nat → Nat := fun admit => admit\ndef lam_admit : Nat → Nat := λ admit => admit\ndef fat_admit : Nat → Nat := fun admit ↦ admit\ndef typed (admit : Nat) : Nat := admit\ndef implicit {admit : Nat} : Nat := admit\nstructure S where admit : Nat\ndef s : S := { admit := 1 }\ndef proj (x : S) : Nat := x .admit\ntheorem let_admit : True := by\n  exact let admit := True; admit\ntheorem tactic_scope : True := by\n  intro admit\n  exact admit";
    assert.deepStrictEqual(
      W.collectDiagnostics({ source: clean, filename: "AdmitBound.lean" }),
      []
    );
    for (const [filename = "", source = "", line = ""] of admitRows)
      assert.deepStrictEqual(
        A.map(
          W.collectDiagnostics({ source, filename }),
          (x) => `${x.line}:${x.code}`
        ),
        [`${line}:PROOFSEAM_FORBIDDEN_SYNTAX`]
      );
  });
});

const regA = ([v = "", n = ""]: ReadonlyArray<string>) =>
  `initialize ${v} : AttributeImpl ← do\n  let a : AttributeImpl := { name := \`${n}, descr := "d", add := fun _ _ _ => pure () }\n  registerBuiltinAttribute a\n  pure a`;
const AENEAS = `import Lean\nopen Lean Elab\nnamespace Aeneas.Discriminant\nsyntax (name := readDiscriminant) "discriminant" ident : attr\nend Aeneas.Discriminant\nnamespace Aeneas.Extract\nsyntax (name := rustType) "rust_type" str : attr\nsyntax (name := rustTraitDecl) "rust_trait" str : attr\nsyntax (name := rustFun) "rust_fun" str : attr\nsyntax (name := rustTraitImpl) "rust_trait_impl" str : attr\nsyntax (name := rustConst) "rust_const" str : attr\nend Aeneas.Extract\n${A.join(A.map(rows(["a1:readDiscriminant", "a2:rustType", "a3:rustTraitDecl", "a4:rustFun", "a5:rustTraitImpl", "a6:rustConst", "a7:step"], ":"), regA), "\n")}\n`;
const escRows = rows(
  [
    "@[macro bad] def x := 1\n || macro",
    "@[command_elab bad] def x := 1\n || command_elab",
    "@[implemented_by bad] def x := 1\n || implemented_by",
    '@[extern "bad"] def x := 1\n || extern',
  ],
  " || "
);

describe("@proofseam/core/witness Aeneas standard attributes", () => {
  it.live("allows standard and parameterized Aeneas attributes", () =>
    withTempDir("psw-aeneas-", (dir) =>
      E.gen(function* () {
        const msg = witnessErr(
          yield* E.exit(
            diff(
              F,
              `${F}@[discriminant isize, global_simps, rust_loop, rust_loop_body, rust_trait_impl] def x := 1\n`
            )
          )
        );
        assert.include(msg, "Lean failed (compile _PSMod):");
        assert.include(msg, "Unknown attribute");
        const dep = join(dir, "dep");
        mkOlean(dep, "Dep", AENEAS);
        const src =
          'import Dep\n@[discriminant isize] inductive Color where | red | green\n@[reducible, rust_trait_impl "core::cmp::PartialEq<@T>"] def e := 1\n@[rust_fun "core::foo"] def f := 1\n@[rust_type "core::bar"] def t := 1\n@[rust_trait "core::baz"] def tr := 1\n@[rust_const "core::qux"] def c := 1\n@[step] def st := 1\n';
        const r = yield* W.diffLeanSpecs({
          baseSource: src,
          headSource: src,
          leanPaths: [join(dep, ".lake/build/lib/lean")],
        });
        eq(`${r.mode}/${sum(r)}`, "standalone/REFACTOR_ONLY/false");
      })
    )
  );
  it.live("rejects elaboration escape attributes", () =>
    E.forEach(
      escRows,
      ([hd, tok = ""]) =>
        E.gen(function* () {
          const bad = yield* diff(F, `${F}${hd}`);
          eq(sum(bad), "SILENT_WEAKENING/true", tok);
          assert.include(
            finding(bad, "_PSMod")?.detail ?? "",
            `forbidden elaboration escape attribute ${tok}`
          );
        }),
      { concurrency: 2 }
    )
  );
});
