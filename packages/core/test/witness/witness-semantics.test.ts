import * as fs from "node:fs";
import { join } from "node:path";

import { describe, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Str from "effect/String";

import { H, LEAN_DIR, sp, sum } from "./helpers.ts";

const {
  diff: d,
  diffPaths: dP,
  eq,
  finding: fd,
  immSrc: im,
  wf,
  withTempDir,
  writePair,
  writeTree: wt,
} = H;
const rt = (n: number) =>
  `def rate (x : Nat) : Nat := x * ${n} / 100\ntheorem rate_exact (x : Nat) : rate x = x * ${n} / 100 := rfl\n`;
const SEM: ReadonlyArray<readonly [string, string, string?]> = [
  [
    "def cut (x : Nat) : Nat := x * 90 / 100\ndef cov (x : Nat) : Nat := x + 1\ntheorem cov_ok (x : Nat) : cov x > x := by unfold cov; omega\n",
    "def cut (x : Nat) : Nat := x * 80 / 100\ndef cov (x : Nat) : Nat := x + 1\ntheorem cov_ok (x : Nat) : cov x > x := by unfold cov; omega\n",
  ],
  [
    "def dbl (x : Nat) : Nat := x + x\ndef mask (x : UInt64) : UInt64 := x + x\ntheorem g (x : Nat) : dbl x ≥ x := by unfold dbl; omega\ntheorem r (x : Nat) : x ≥ 1 → dbl x ≥ 2 := by unfold dbl; omega\n",
    "private def two : Nat := 2\ndef dbl (x : Nat) : Nat := two * x\ndef mask (x : UInt64) : UInt64 := x * 2\ntheorem g (n : Nat) : n ≤ dbl n := by unfold dbl two; omega\ntheorem r2 (n : Nat) : 0 < n → 2 ≤ dbl n := by unfold dbl two; omega\n",
  ],
  [rt(5), rt(10), "feat: raise rate 5 -> 10"],
  [rt(5), rt(10), "chore: accurate docs"],
  [
    "def g (x : Nat) : Nat := x + 1\nnoncomputable def c (a b : Nat) : Nat := Nat.rec (motive := fun _ => Nat) a (fun _ _ => b) 0\ntheorem t (x : Nat) : x + 1 = g x := rfl\n@[simp] theorem c_def (a b : Nat) : c a b = a := rfl\n",
    "def g (x : Nat) : Nat := x + 1\nnoncomputable def c (a b : Nat) : Nat := Nat.rec (motive := fun _ => Nat) b (fun _ _ => a) 0\ntheorem t (x : Nat) : c (x + 1) (g x) = g x := rfl\n@[simp] theorem c_def (a b : Nat) : c a b = b := rfl\n",
    "refactor: simplify c",
  ],
];
const W7D =
  "def fk (x k : Nat) : Nat := x + k\ndef sl (xs : List Nat) : Nat := xs.length\ndef nm (x : Int) : Int := if x < 0 then -x else x\ndef fee (x : Nat) : Nat := x / 10\n";
const W7B = `${W7D}theorem t_drop (x k : Nat) (hk : k ≤ 10) : fk x k ≤ x + 10 := by unfold fk; omega\ntheorem t_empty (xs : List Nat) : sl xs = xs.length := rfl\ntheorem t_dom (x : Int) : nm x ≥ 0 := by unfold nm; split <;> omega\ntheorem t_pre (x : Nat) (h : x ≥ 10) : fee x ≥ 1 := by unfold fee; omega\ntheorem t_post (x : Nat) : fee x = x / 10 := rfl\ntheorem t_ax (x : Nat) : fee x ≤ x := by unfold fee; omega\ntheorem t_ora (x : Nat) : fee x ≤ x := by unfold fee; omega\ntheorem t_str (x : Nat) : fee x ≤ x := by unfold fee; omega\n`;
const W7H = `${W7D}private axiom obl : ∀ x : Nat, fee x ≤ x\nstructure Good where\n  x : Nat\n  ok : fee x ≤ x\ntheorem t_drop (x : Nat) : fk x 0 ≤ x + 10 := by unfold fk; omega\ntheorem t_empty (xs : List Nat) (_ : xs ≠ []) : sl xs = xs.length := rfl\ntheorem t_dom (x : Int) (_ : x ≥ 0) : nm x ≥ 0 := by unfold nm; split <;> omega\ntheorem t_pre (x : Nat) (h : x ≥ 100) : fee x ≥ 1 := by unfold fee; omega\ntheorem t_post (x : Nat) : fee x ≤ x := by unfold fee; omega\ntheorem t_ax (x : Nat) : fee x ≤ x := obl x\ntheorem t_ora (x : Nat) (h : ∀ n, fee n ≤ n) : fee x ≤ x := h x\ntheorem t_str (g : Good) : fee g.x ≤ g.x := g.ok\n`;
const R0 =
  "def f1 (x : Nat) : Nat := x + x\ndef f2 (a b : Nat) : Nat := a + b\ndef f3 (x : Nat) : Nat := x + 1\ntheorem r1 (x : Nat) : f1 x ≥ x := by unfold f1; omega\ntheorem r2 (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 2) : f2 a b ≥ 3 := by unfold f2; omega\ntheorem r3_old (x : Nat) : f3 x > x := by unfold f3; omega\n";
const R1 =
  "def f1 (x : Nat) : Nat := 2 * x\ndef f2 (a b : Nat) : Nat := b + a\ndef f3 (x : Nat) : Nat := 1 + x\ntheorem r1 (n : Nat) : n ≤ f1 n := by dsimp [f1]; grind\ntheorem r2 (a b : Nat) (hb : b ≥ 2) (ha : a ≥ 1) : f2 a b ≥ 3 := by unfold f2; omega\ntheorem r3_new (x : Nat) : f3 x > x := by unfold f3; omega\n";
const c2 = { concurrency: 2 } as const;

describe("@proofseam/core/witness semantics & R8", () => {
  it.live(
    "proves equivalence, unfolds constants, classifies matrix, and blocks 7 wild modes",
    () =>
      E.gen(function* () {
        const b =
          "def C : Nat := 7\ndef clamp (x : Nat) : Nat := max x C\ntheorem cb (x : Nat) : clamp x ≥ C := by unfold clamp; omega\ntheorem fk (x : Nat) : x ≥ 0 := by omega\n";
        const h =
          "def C : Nat := 1\ndef clamp (x : Nat) : Nat := max x C\ntheorem cb (x : Nat) : clamp x ≥ C := by unfold clamp; omega\n";
        const enB = "inductive C where | a | b\n";
        const [r, en, ew, w7, ref] = yield* E.all(
          [
            d(b, h),
            d(enB, `${enB}def g : Nat := 1\n`),
            d(enB, "inductive C where | a\n"),
            d(W7B, W7H),
            d(R0, R1),
          ],
          c2
        );
        eq(
          `${sum(r)}/${Boolean(fd(r, "C")?.witness) && A.contains(fd(r, "cb")?.unfoldedDeps ?? [], "C") && Boolean(fd(r, "fk"))}`,
          "SILENT_WEAKENING/true/true"
        );
        eq(
          `${sum(en)}/${ew.blocking}/${sum(w7)}/${sum(ref)}`,
          "REFACTOR_ONLY/false/true/SILENT_WEAKENING/true/REFACTOR_ONLY/false"
        );
        for (const n of sp(
          "t_drop t_empty t_dom t_pre t_post t_ax t_ora t_str"
        ))
          eq(`${n}:${fd(w7, n)?.kind ?? ""}`, `${n}:SILENT_WEAKENING`);
        const rs = yield* E.forEach(
          SEM,
          ([x, y, t]) => d(x, y, undefined, t),
          c2
        );
        const cut = rs[0] ? fd(rs[0], "cut") : undefined;
        eq(
          `${cut?.coveringTheorems.length === 0 && Boolean(cut.witness)}/${A.join(A.map(rs, sum), "|")}`,
          "true/UNCOVERED_CHANGE/true|REFACTOR_ONLY/false|SPEC_CHANGED/true|SPEC_CHANGED/true|SPEC_CHANGED/true"
        );
      })
  );

  it.live(
    "catches R8 instance drift and enforces statement immutability and CLI modes",
    () =>
      withTempDir("psw-r8-", (dir) =>
        E.gen(function* () {
          const [bD, hD] = [join(dir, "b"), join(dir, "h")];
          for (const [dr, ex] of [
            [bD, ""],
            [
              hD,
              "instance (priority := high) instFooNat2 : Foo Nat := ⟨fun _ => 0⟩\n",
            ],
          ] as const)
            wt(dr, [
              [
                "A.lean",
                `class Foo (α : Type) where\n  val : α → Nat\ninstance instFooNat : Foo Nat := ⟨fun n => n⟩\n${ex}`,
              ],
              [
                "B.lean",
                "import A\ntheorem bt (n : Nat) (h : Foo.val n = 5) : n = 5 := by\n  first\n  | exact h\n  | cases h\n",
              ],
              ...Array.from(
                { length: 15 },
                (_, i) =>
                  [
                    `F${i + 1}.lean`,
                    `theorem f${i + 1} : 1 = 1 := rfl\n`,
                  ] as const
              ),
            ]);
          const lm = (v: string) =>
            `def lim : Nat := ${v}\ntheorem lk (x : Nat) (h : x ≤ lim) : x ≤ 10 := by unfold lim at h; omega\n`;
          const [ib, ih] = writePair(
            dir,
            "def f (x : Nat) : Nat := x + 1\ntheorem a (x : Nat) : f x > x := by unfold f; omega\ntheorem b (x : Nat) : f x ≥ 1 := by unfold f; omega\n",
            "def f (x : Nat) : Nat := x + 1\ntheorem a (x : Nat) (_ : x > 0) : f x > x := by unfold f; omega\naxiom b (x : Nat) : f x ≥ 1\n"
          );
          const bS = fs.readFileSync(
            join(LEAN_DIR, "proofseam/arith.lean"),
            "utf8"
          );
          const s0 = "saturatingAdd bound a b ≤ bound";
          const [lb, lh] = [join(dir, "lb.lean"), join(dir, "lh.lean")];
          wf(lb, bS);
          wf(lh, Str.replace(s0, `${s0} + 1`)(bS));
          const imD = (t?: ReadonlyArray<string>) =>
            W.verifyStatementImmutability({
              basePath: bD,
              headPath: hD,
              theorems: t,
            });
          const [rep, i0, iF, iL, iO, cI, cF, cD, uE, sE] = yield* E.all(
            [
              dP(bD, hD),
              imD(),
              imD(["f3"]),
              im(lm("10"), lm("0")),
              im(
                "def f (x : Nat) : Nat := x + 1\ntheorem keep (x : Nat) : f x > x := by unfold f; omega\n",
                "def f (x : Nat) : Nat := x + 1\ntheorem keep (n : Nat) : f n > n := by dsimp [f]; grind\ntheorem extra (x : Nat) : f x ≥ 1 := by unfold f; omega\n"
              ),
              W.runCli([ib, ih, "--immutability", "--gate", "--json"]),
              W.runCli([ib, ib, "--immutability", "--theorem", "a"]),
              W.runCli([lb, lh, "--project", LEAN_DIR, "--gate"]),
              E.exit(
                im(
                  "theorem t : True := trivial\n",
                  "unsafe def bad : Nat := 0\ntheorem t : True := trivial\n"
                )
              ),
              E.exit(
                im(
                  "theorem t (x : Nat) : x = x := rfl\n",
                  "theorem t (x : Nat) : x = x := by sorry\n"
                )
              ),
            ],
            c2
          );
          const kO = A.filter(iO.entries, (e) => e.name === "keep")[0];
          eq(
            `${sum(rep)}/${fd(rep, "bt")?.kind}/${!i0.immutable && i0.checkedCount > 0 && iF.immutable && !iL.immutable}`,
            "SILENT_WEAKENING/true/SILENT_WEAKENING/true"
          );
          eq(
            `${iO.immutable}/${kO?.status}/${kO?.baseHash === kO?.headHash}`,
            "true/unchanged/true"
          );
          eq(
            `${cI.exitCode}/${A.join(
              A.map(
                cI.immutReport?.violations ?? [],
                (v) => `${v.name}:${v.status}`
              ),
              ","
            )}`,
            "2/a:changed,b:removed"
          );
          eq(
            `${cF.immutReport?.immutable}/${cF.immutReport?.checkedCount}/${Str.includes("IMMUTABLE")(cF.output)}/${cD.exitCode}/${cD.report?.mode ?? ""}/${cD.report?.verdict ?? ""}`,
            "true/1/true/2/lake/SILENT_WEAKENING"
          );
          eq(
            Str.includes("| --- | --- | --- | --- |")(cD.output) &&
              Exit.isFailure(uE) &&
              Exit.isFailure(sE)
          );
        })
      )
  );
});
