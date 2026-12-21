import { assert, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Str from "effect/String";

import { F_INC as f, H, decodeReport } from "./helpers.ts";

const { check, diff, dirOf: dOf, eq, finding: fd, rows } = H;
const c2 = { concurrency: 2 } as const;
const all = <
  const Effs extends ReadonlyArray<E.Effect<unknown, unknown, unknown>>,
>(
  xs: Effs
) => E.all(xs, c2);
const th = (n: string, s: string) => `theorem ${n} ${s}\n`;
const bd = (n: string) => th(n, "(x : Nat) : f x ≥ x := by unfold f; omega");
const ex = (n: string) => th(n, "(x : Nat) : f x = x + 1 := rfl");
const df = (b: string, h: string, t?: string) =>
  diff(f + b, f + h, undefined, t);
const [old, str] = [bd("bound"), ex("precise")];
const fee = "def fee (x : Nat) := x / 10\n";
const feeB = `${fee}${th("cap", "(x : Nat) : fee x ≤ x := by unfold fee; omega")}`;
const rep = (n: number, fn: (i: number) => string) =>
  A.join(
    Array.from({ length: n }, (_, i) => fn(i)),
    ""
  );
const dN = (n: number) =>
  rep(n, (i) => `def f${i} (x : Nat) : Nat := x + ${i + 1}\n`);
const xN = (p: string, n: number) =>
  rep(n, (i) => `theorem ${p}${i} (x : Nat) : f${i} x = x + ${i + 1} := rfl\n`);
const rn = (r: W.WitnessReport, n: string) =>
  `${dOf(r, n)}/${fd(r, n)?.renamedTo}`;
const prs = (r: W.WitnessReport, n: number) => {
  for (let i = 0; i < n; i++) eq(rn(r, `old_${i}`), `equivalent/new_${i}`);
};
const amb = (
  r: W.WitnessReport,
  nm: string | ((x: W.DeclFinding) => boolean),
  d: string
) => {
  const p = typeof nm === "string" ? fd(r, nm) : A.filter(r.findings, nm)[0];
  eq(`${p?.direction}/${p?.renamedTo}`, "unknown/undefined");
  assert.include(p?.detail ?? "", d);
};
const chkAll = (r: W.WitnessReport, ns: ReadonlyArray<string>, d: string) => {
  for (const n of ns) eq(dOf(r, n), d);
};
const wUn = (r: W.WitnessReport, ns: ReadonlyArray<string>) => {
  for (const n of ns) assert.isUndefined(fd(r, n)?.witness);
};

it.live("keeps direction independent of PR title", () =>
  E.forEach(
    [undefined, "Do not change bound", "docs"],
    (t) =>
      E.gen(function* () {
        const [r, w] = yield* all([df(old, str, t), df(str, old, t)]);
        check(r, false);
        const p = fd(yield* decodeReport(JSON.stringify(r)), "bound");
        eq(
          `${r.verdict}/${p?.direction}/${p?.renamedTo}`,
          "SPEC_CHANGED/stronger/precise"
        );
        assert.include(W.renderPrReport(r), "`bound` → `precise`");
        assert.deepStrictEqual(
          r.unmentionedSymbols,
          t === "docs" ? ["bound"] : []
        );
        check(w, true);
        eq(rn(w, "precise"), "weaker/bound");
      }),
    c2
  )
);

it.live(
  "handles additions, removals, reuse, impl witnesses, renames, and invalid Lean",
  () =>
    E.gen(function* () {
      const [add, rem, ru, im] = yield* all([
        df(old, old + str),
        df(old, "", "remove bound"),
        df(old + bd("second"), str),
        diff(f + old, `def f (x : Nat) : Nat := x + 2\n${old}`),
      ]);
      check(add, false);
      eq(dOf(add, "precise"), "added");
      check(rem, true);
      check(ru, true);
      chkAll(ru, ["bound", "second"], "unknown");
      assert.isDefined(fd(im, "f")?.witness);
      wUn(im, ["bound"]);
      assert.strictEqual(dOf(im, "bound"), "unknown");
      check(im, true);
      for (const s of ["invalid Lean", "import _PSMod\n"])
        eq((yield* E.exit(diff(s, s)))._tag, "Failure");
      const cands = [
        [str + bd("same"), true],
        [bd("same") + str, true],
        [str + ex("also"), false],
        [ex("also") + str, false],
        [bd("a") + bd("b"), false],
      ] as const;
      yield* E.forEach(
        cands,
        ([h, u]) =>
          E.gen(function* () {
            const r = yield* df(old, h);
            check(r, !u);
            eq(rn(r, "bound"), u ? "equivalent/same" : "unknown/undefined");
            if (u) eq(dOf(r, "precise"), "added");
          }),
        c2
      );
    })
);

it.live(
  "handles dropped hypotheses, inlined predicates, shadowing, and input domains",
  () =>
    E.gen(function* () {
      const lw = (n: string, h = "") =>
        th(n, `(x : Nat) ${h} : f x ≥ x + 1 := by unfold f; omega`);
      const [pD, lD] = [
        "def positive (x : Nat) : Prop := x > 0\n",
        "def limit : Nat := 10\n",
      ];
      const dm = (rhs: string) =>
        th(
          "bound",
          `(x : Nat) (h : x ≥ 10) : f x ≥ ${rhs} := by unfold f; omega`
        );
      const [d1, d2, d3, inl, sh, dS, dW] = yield* all([
        df(pD + lw("bound", "(_ : positive x)"), pD + lw("bound")),
        df(pD + lw("bound", "(_ : positive x)"), pD + lw("boundAll")),
        df(lD + lw("bound", "(_ : x ≥ limit)"), lD + lw("bound")),
        df(
          "def isValid (x : Nat) : Prop := f x ≥ x + 1\ntheorem bound (x : Nat) : isValid x := by unfold isValid f; omega\n",
          lw("bound")
        ),
        diff(
          "import Std.Data.HashMap.Basic\ndef keep : Nat := 1\n",
          "def keep : Nat := 1\nnamespace Std.HashMap\ntheorem isEmpty_emptyWithCapacity : 1 = 1 := rfl\nend Std.HashMap\n"
        ),
        df(dm("10"), dm("x")),
        df(dm("x"), dm("10")),
      ]);
      for (const r of [d1, d2, d3]) {
        check(r, false);
        eq(dOf(r, "bound"), "stronger");
      }
      eq(fd(d2, "bound")?.renamedTo, "boundAll");
      check(inl, false);
      eq(dOf(inl, "bound"), "equivalent");
      check(sh, false);
      assert.lengthOf(sh.findings, 1);
      eq(dOf(sh, "Std.HashMap.isEmpty_emptyWithCapacity"), "added");
      check(dS, false);
      eq(dOf(dS, "bound"), "stronger");
      check(dW, true);
      eq(dOf(dW, "bound"), "weaker");
    })
);

it.live(
  "resolves bulk exact, unrelated, collision, mixed, and visibility diffs above 36-pair cap",
  () =>
    E.gen(function* () {
      const [d8, d9, d7] = [dN(8), dN(9), dN(7) + f];
      const [o15, n15] = [
        rep(
          15,
          (i) =>
            `theorem old_${i} (x : Nat) (h : x ≥ ${i + 1}) : x + ${i + 1} ≥ ${2 * (i + 1)} := by omega\n`
        ),
        rep(
          15,
          (i) =>
            `theorem new_${i} (x y : Nat) (h : x + y ≥ ${i + 20}) : x + y + 1 ≥ ${i + 21} := by omega\n`
        ),
      ];
      const cB = `${d9}${xN("old_", 7)}${th("dup_old", "(x : Nat) : f7 x = x + 8 := rfl")}${th("dup_left", "(x : Nat) : f8 x = x + 9 := rfl")}${th("dup_right", "(x : Nat) : f8 x = x + 9 := rfl")}`;
      const cH = `${d9}${xN("new_", 7)}${th("dup_a", "(x : Nat) : f7 x = x + 8 := rfl")}${th("dup_b", "(x : Nat) : f7 x = x + 8 := rfl")}${th("dup_target", "(x : Nat) : f8 x = x + 9 := rfl")}`;
      const [eR, uR, cR, mR, vR] = yield* all([
        diff(d8 + xN("old_", 8), d8 + xN("new_", 8)),
        diff(o15, n15),
        diff(cB, cH),
        diff(d7 + xN("old_", 7) + old, d7 + xN("new_", 7) + str),
        diff(
          `${d7}${xN("old_", 7)}private ${bd("secret")}`,
          `${d7}${xN("new_", 7)}${ex("secret")}`
        ),
      ]);
      check(eR, false);
      eq(eR.verdict, "REFACTOR_ONLY");
      prs(eR, 8);
      check(uR, true);
      eq(uR.verdict, "SILENT_WEAKENING");
      assert.lengthOf(uR.findings, 30);
      for (let i = 0; i < 15; i++)
        eq(
          `${fd(uR, `old_${i}`)?.kind}/${dOf(uR, `old_${i}`)}/${fd(uR, `new_${i}`)?.kind}/${dOf(uR, `new_${i}`)}`,
          "SILENT_WEAKENING/removed/SPEC_CHANGED/added"
        );
      check(cR, true);
      prs(cR, 7);
      amb(cR, "dup_old", "ambiguous rename: dup_a, dup_b");
      for (const n of ["dup_left", "dup_right"])
        amb(cR, n, "ambiguous rename: dup_target");
      for (const n of ["dup_a", "dup_b", "dup_target"])
        assert.isUndefined(fd(cR, n));
      check(mR, false);
      prs(mR, 7);
      eq(rn(mR, "bound"), "stronger/precise");
      check(vR, false);
      prs(vR, 7);
      eq(
        A.filter(vR.findings, (x) => x.renamedTo === "secret")[0]?.direction,
        "stronger"
      );
    })
);

it.live(
  "guards result changes, arity refactors, and ambiguous weaker/visibility moves",
  () =>
    E.gen(function* () {
      const f2 = "def f (x : Nat) : Nat := x + 2\n";
      const [wA, wB, prv, pub] = [
        bd("weak_a"),
        bd("weak_b"),
        `private ${bd("vis")}`,
        bd("vis"),
      ];
      const [mod, p1] = [
        `namespace _PSMod\n${pub}end _PSMod\n`,
        th("pos", "(x : Nat) : f x ≥ 1 := by unfold f; omega"),
      ];
      const [ren, tgt, art, w1, w2, tw, v1, v2] = yield* all([
        diff(f + old, f2 + bd("bound2")),
        diff(
          f + p1,
          f2 + th("pos", "(x : Nat) : f x ≥ 2 := by unfold f; omega")
        ),
        diff(
          f + p1,
          "def f (x _ : Nat) : Nat := x + 1\ntheorem pos (x : Nat) : f x 0 ≥ 1 := by unfold f; omega\n"
        ),
        df(str, wA + wB),
        df(str, wB + wA),
        df(ex("e1") + ex("e2"), wA),
        df(prv, pub + mod),
        df(prv, mod + pub),
      ]);
      check(ren, true);
      assert.isDefined(fd(ren, "f")?.witness);
      wUn(ren, ["bound", "bound2"]);
      for (const r of [tgt, art]) {
        check(r, true);
        assert.strictEqual(dOf(r, "pos"), "unknown");
        wUn(r, ["pos"]);
      }
      assert.isDefined(fd(tgt, "f")?.witness);
      for (const r of [w1, w2]) {
        check(r, true);
        amb(r, "precise", "ambiguous rename: weak_a, weak_b");
      }
      check(tw, true);
      for (const n of ["e1", "e2"]) eq(rn(tw, n), "unknown/undefined");
      for (const r of [v1, v2]) {
        check(r, true);
        amb(
          r,
          (x) => Str.endsWith(".vis")(x.name),
          "ambiguous rename: _PSMod.vis, vis"
        );
      }
    })
);

const thr = (e: string, c: string, n = "eligible") =>
  `def limit (x : Nat) := ${e}\ntheorem ${n} (x : Nat) (h : limit x ≥ 10) : ${c} := by unfold limit at h; omega\n`;
const clp = (n: string) =>
  `def limit (_ : Nat) := ${n}\ndef clamp (x : Nat) := max x (limit x)\ntheorem bound (x : Nat) : clamp x ≥ limit x := by unfold clamp; omega\n`;
const saf = (h: string, r = "x + fee x ≥ 10", n = "safe") =>
  `${fee}${th(n, `(x : Nat) (h : ${h}) : ${r} := by first | contradiction | omega`)}`;
const lmP = (p: string) =>
  `${fee}def limit (x : Nat) : Prop := ${p}\ntheorem safe (x : Nat) (h : limit x) : x + fee x ≥ 10 := by unfold limit at h; first | contradiction | omega\n`;
const vlF = (p: string, q: string) =>
  `${fee}def validFee (x : Nat) : Prop := ${p}\ntheorem cap (x : Nat) : validFee x := by ${q}\n`;
const [cq, el, tot, bS] = [
  "x / 10 ≥ 1",
  thr("x", "x / 10 ≥ 1"),
  "def total (x : Nat) := x + fee x\n",
  saf("x ≥ 10"),
];
const [pk, af, cf0, sc0, mC] = [
  "def pick {α : Type u} (a _ : α) : α := a\n",
  "abbrev FeeFn := Nat → Nat\ndef fee : FeeFn := fun x => x / 10\n",
  "structure Cfg where fee : Nat → Nat\ndef cfg : Cfg := ⟨fun x => x / 10⟩\n",
  "class Scorer (α : Type) where score : α → Nat\ninstance : Scorer Nat where score x := x + 1\n",
  "def maxFee : Nat := 100\n",
];
const cp = (d: string, a: string, b: string) =>
  `${d}${th("cap", a)} || ${d}${b}`;
const cRows = rows(
  [
    `${el} || ${thr("0", cq)}`,
    `${el} || ${thr("x / 100", cq)}`,
    `${el} || ${thr("0", `${cq} ∧ x = 999`, "renamed")}`,
    `${clp("7")} || ${clp("1")}`,
    `${feeB} || ${fee}${th("cap", "(x : Nat) : 1 = 1 := rfl")}`,
    `${feeB} || ${fee}${th("dummy", "(x : Nat) : 1 = 1 := rfl")}`,
    "namespace Std.BaseMutex\ntheorem new : 1 = 1 := rfl\nend Std.BaseMutex\n || import Std.Sync.Mutex\ndef keep : Nat := 1\n",
    `${bS} || ${saf("False", "fee x = 999")}`,
    `${bS} || ${saf("False", "fee x = 999", "renamed")}`,
    `${bS} || ${saf("x ≥ 100")}`,
    `${bS} || ${saf("x ≥ 10", "fee x = fee x")}`,
    `${lmP("x ≥ 10")} || ${lmP("False")}`,
    `${lmP("x ≥ 10")} || ${lmP("x ≥ 100")}`,
    `${vlF("fee x ≤ x", "unfold validFee fee; omega")} || ${vlF("True", "trivial")}`,
    `${feeB}${tot} || ${fee}${tot}${th("cap", "(x : Nat) : total x = total x := rfl")}`,
    `${feeB}${tot} || ${fee}${tot}${th("dummy", "(x : Nat) : total x = total x := rfl")}`,
    cp(
      pk,
      "(x y : Nat) : pick x y = x := rfl",
      th("cap", "(x y : Nat) : True := trivial")
    ),
    cp(
      pk,
      "(x y : Nat) : pick x y = x := rfl",
      th("dummy", "(x y : Nat) : 1 = 1 := rfl")
    ),
    cp(
      af,
      "(x : Nat) : fee x ≤ x := by unfold fee; omega",
      th("cap", "(x : Nat) : True := trivial")
    ),
    cp(
      cf0,
      "(x : Nat) : cfg.fee x ≤ x := by simp [cfg]; omega",
      th("cap", "(x : Nat) : True := trivial")
    ),
    cp(
      sc0,
      "(x : Nat) : Scorer.score x ≥ 1 := by change x + 1 ≥ 1; omega",
      th("cap", "(x : Nat) : True := trivial")
    ),
    cp(mC, ": maxFee > 0 := by decide", th("cap", ": True := trivial")),
    "def limit : Nat := 100\ntheorem cap : limit > 0 := by decide\n || def limit : Nat := 50 + 50\ntheorem cap : True := trivial\n",
  ],
  " || "
);

it.live("blocks contract loss cases (part 1)", () =>
  E.forEach(
    A.take(cRows, 12),
    ([b, h = ""]) => E.map(diff(b, h), (r) => check(r, true)),
    c2
  )
);

it.live(
  "blocks contract loss cases (part 2) and compares Prop aliases and binders",
  () =>
    E.gen(function* () {
      yield* E.forEach(
        A.drop(cRows, 12),
        ([b, h = ""]) => E.map(diff(b, h), (r) => check(r, true)),
        c2
      );
      const pS = (p: string, q: string) =>
        `abbrev Spec := Prop\n${fee}def valid (x : Nat) : Spec := ${p}\ntheorem cap (x : Nat) : valid x := by ${q}\n`;
      const vS = (e: string) =>
        `def f (x y : Nat) : Nat := x + y + 1\ntheorem bound (x : Nat) (h : x ≥ 10) (y : Nat) : f x y ≥ x + y${e} := by unfold f; omega\n`;
      const [wk, eqv, rS, rW] = yield* all([
        diff(pS("fee x ≤ x", "unfold valid fee; omega"), pS("True", "trivial")),
        diff(pS("fee x ≤ x", "unfold valid fee; omega"), feeB),
        diff(vS(""), vS(" + 1")),
        diff(vS(" + 1"), vS("")),
      ]);
      check(wk, true);
      check(eqv, false);
      eq(dOf(eqv, "cap"), "equivalent");
      check(rS, false);
      eq(dOf(rS, "bound"), "stronger");
      check(rW, true);
      eq(dOf(rW, "bound"), "weaker");
    })
);

it.live(
  "blocks equivalent weakening across PR prose variations and CLI --gate",
  () =>
    H.withTempDir("witness-prose-", (dir) =>
      E.gen(function* () {
        const f3 = "def f (x : Nat) : Nat := x + 3\n";
        const [pB, pLe] = [
          `${f3}${th("positive", "(x : Nat) : f x ≥ 3 := by unfold f; omega")}`,
          `${f3}${th("positive", "(x : Nat) : 2 ≤ f x := by unfold f; omega")}`,
        ];
        const prose = rows(
          [
            " ||  || 0",
            "positive ||  || 0",
            "Weaken positive intentionally || Allow 2 <= f x for positive || 0",
            "Did positive weaken? || Should positive still require >= 3? || 0",
            "Do not weaken positive || No change to positive || 0",
            "docs || typo fix || 1",
          ],
          " || "
        );
        for (const [lbl, headSource, ren] of [
          [
            "ge",
            `${f3}${th("positive", "(x : Nat) : f x ≥ 2 := by unfold f; omega")}`,
            undefined,
          ],
          ["le", pLe, undefined],
          [
            "le-renamed",
            `${f3}${th("positive_new", "(x : Nat) : 2 ≤ f x := by unfold f; omega")}`,
            "positive_new",
          ],
        ] as const)
          yield* E.forEach(
            prose,
            ([t, b = "", u = ""]) =>
              E.gen(function* () {
                const r = yield* W.diffLeanSpecs({
                  baseSource: pB,
                  headSource,
                  prTitle: t === "" ? undefined : t,
                  prBody: b === "" ? undefined : b,
                });
                check(r, true);
                eq(
                  `${r.verdict}/${dOf(r, "positive")}/${fd(r, "positive")?.renamedTo}`,
                  `SILENT_WEAKENING/weaker/${ren}`,
                  lbl
                );
                assert.deepStrictEqual(
                  r.unmentionedSymbols,
                  u === "1" ? ["positive"] : []
                );
              }),
            c2
          );
        const [bp, hp] = H.writePair(dir, pB, pLe);
        yield* E.forEach(
          rows(
            [
              "Weaken positive intentionally || Explicit disclosure for positive",
              "Did positive change? || Why is 2 <= f x weaker?",
              "Do not weaken positive || Keep positive unchanged",
            ],
            " || "
          ),
          ([t, b = ""]) =>
            E.gen(function* () {
              const cli = yield* W.runCli([
                bp,
                hp,
                "--gate",
                "--pr-title",
                t,
                "--pr-body",
                b,
              ]);
              eq(
                `${cli.exitCode}/${cli.report?.verdict}/${cli.report?.blocking}`,
                "2/SILENT_WEAKENING/true"
              );
              assert.include(cli.output, "(BLOCK)");
            }),
          c2
        );
      })
    )
);

const am = (t: string, s: string) =>
  `abbrev Amount := Nat\ndef f (x : Amount) : Amount := x + 1\ntheorem cap (x : ${t}) : f x ${s}\n`;
const [wA, eA] = [
  am("Amount", "≥ x := Nat.le_succ x"),
  am("Amount", "= x + 1 := rfl"),
];
const fb = (v: string) =>
  `abbrev FeeFn := Nat → Nat\ntheorem cap (g : FeeFn) (x : Nat) (h : g x ≥ 10) : g x ≥ ${v} := by omega\n`;
const pd = (s: string, g = false) =>
  `${fee}abbrev Pred ${g ? "(α : Type) := α" : ":= Nat"} → Prop\ndef valid : Pred${g ? " Nat" : ""} := fun x => ${s}\ntheorem cap (x : Nat) : valid x := by unfold valid; first | trivial | unfold fee; omega\n`;
const sc = (v: string, st: string) =>
  `class Scorer (α : Type) where score : α → Nat\ninstance : Scorer Nat where score x := ${v}\ntheorem ${st}\n`;
const scB = sc(
  "x + 1",
  "cap (x : Nat) : Scorer.score x ≥ 1 := by change x + 1 ≥ 1; omega"
);
const cf = (d: string, b: string) =>
  `structure Cfg where fee : Nat → Nat\ndef cfg : Cfg := ⟨fun x => x / ${d}⟩\ntheorem cap (x : Nat) : cfg.fee x ≤ ${b} := by change x / ${d} ≤ ${b}; omega\n`;
const mF = "def maxFee : Nat := 100\ntheorem cap : maxFee ≥ 50 := by decide\n";
const tRows = rows(
  [
    `${wA} || ${eA} || stronger || 0`,
    `${eA} || ${wA} || weaker || 0`,
    `${wA} || ${am("Nat", "≥ x := Nat.le_succ x")} || equivalent || 0`,
    `${fb("5")} || ${fb("10")} || stronger || 0`,
    `${scB} || ${sc("x", "cap (x : Nat) : Scorer.score x ≥ 0 := by omega")} || weaker || 0`,
    `${scB} || ${sc("x + 2", "dummy (x : Nat) : 1 = 1 := rfl")} || removed || 0`,
    `${cf("10", "x")} || ${cf("5", "x + 1")} || weaker || 0`,
    `${mF} || def maxFee : Nat := 50\ntheorem dummy : 1 = 1 := rfl\n || removed || 0`,
    `${mF} || def maxFee : Nat := 50\ntheorem cap : maxFee ≥ 10 := by decide\n || weaker || 0`,
    `${pd("fee x ≤ x")} || ${pd("fee x = x / 10")} || stronger || 1`,
    `${pd("fee x ≤ x", true)} || ${pd("fee x = x / 10", true)} || stronger || 1`,
    `${pd("fee x ≤ x")} || ${pd("fee x < x + 1")} || equivalent || 1`,
    `${pd("fee x ≤ x")} || ${pd("True")} || weaker || 1`,
  ],
  " || "
);

it.live(
  "compares typed guarantees, predicates, aliases, guarded helpers, and type families",
  () =>
    E.gen(function* () {
      yield* E.forEach(
        tRows,
        ([b, h = "", d = "", cv = ""]) =>
          E.gen(function* () {
            const r = yield* diff(b, h);
            chkAll(r, cv === "1" ? ["cap", "valid"] : ["cap"], d);
            check(r, d === "weaker" || d === "removed");
          }),
        c2
      );
      const idS = (t: string) =>
        `abbrev Amount := ${t}\ndef Wrapped := Option Amount\ndef identityAmount (x : Amount) : Amount := x\ndef wrap (x : Wrapped) : Wrapped := x\ntheorem kept (x : Amount) : identityAmount x = x := rfl\ntheorem wrapped (x : Wrapped) : wrap x = x := rfl\n`;
      const gS = (v: string, r: string) =>
        `def valid (x : Nat) : Prop := ${v}\ndef guarded (x : Nat) (_ : valid x) : Nat := x\ndef P (x : Nat) (_ : valid x) : Prop := ${r}\ntheorem cap (x : Nat) (h : valid x) : guarded x h = x := rfl\ntheorem t (x : Nat) (h : valid x) : P x h → True := fun _ => trivial\n`;
      const fam = (c: string, s: string) =>
        `abbrev Amount (b : Bool) : Type := ${c}\ndef b1 (b : Bool) (x : Amount b) : Amount b := x\ntheorem kept (b : Bool) (x : Amount b) : b1 b x = x := rfl\ndef sz (n : Nat) := ${s}\ndef idVec (n : Nat) (x : BitVec (sz n)) := x\ntheorem keptVec (n : Nat) (x : BitVec (sz n)) : idVec n x = x := rfl\n`;
      const exH = (d: string, r: string) =>
        `${d}\ndef apply (x : Nat) (_ : check x) : Nat := x\ndef weak (x : Nat) (_ : check x) : Prop := ${r}\ntheorem t (x : Nat) (h : check x) : weak x h → True := fun _ => trivial\n`;
      const [chg, eqv, gEq, gWk, rF, rE] = yield* all([
        df(idS("Nat"), idS("Bool")),
        df(idS("Nat"), idS("id Nat")),
        df(gS("x ≤ 10", "x > 0"), gS("x < 11", "x > 0")),
        df(gS("x ≤ 10", "x > 0"), gS("x < 11", "True")),
        df(
          fam("if b then Nat else Bool", "n + 0"),
          fam("if !b then Bool else Nat", "0 + n")
        ),
        diff(
          exH(
            "def rate (x : Nat) : Nat := x + 0\ndef check (x : Nat) : Prop := rate x ≤ x",
            "x > 0"
          ),
          exH(
            "def rate (x : Nat) : Nat := 0 + x\ndef mid (x : Nat) : Prop := rate x < x + 1\ndef check (x : Nat) : Prop := mid x",
            "True"
          )
        ),
      ]);
      check(chg, true);
      check(eqv, false);
      for (const n of ["identityAmount", "wrap"]) {
        eq(dOf(chg, n), "incomparable");
        assert.include(W.renderPrReport(chg), `\`${n}\` (def)`);
        eq(dOf(eqv, n), "equivalent");
      }
      for (const [r, d, blk] of [
        [gEq, "equivalent", false],
        [gWk, "weaker", true],
      ] as const) {
        chkAll(r, ["valid", "guarded", "cap"], "equivalent");
        eq(dOf(r, "P"), d);
        check(r, blk);
      }
      chkAll(rF, ["b1", "idVec", "kept", "keptVec"], "equivalent");
      check(rF, false);
      chkAll(rE, ["rate", "check", "apply"], "equivalent");
      eq(dOf(rE, "weak"), "weaker");
      check(rE, true);
    })
);
