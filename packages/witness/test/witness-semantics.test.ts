import * as fs from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/witness";
import { runCli } from "@proofseam/witness/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Str from "effect/String";

import * as T from "./helpers.ts";

const LEAN = fileURLToPath(new URL("../../../lean", import.meta.url));
function eq<X>(a: X, b: X, m?: string): void;
function eq(a: boolean): void;
function eq(a: unknown, b?: unknown, m?: string) {
  assert.strictEqual(a, b ?? true, m);
}
const sp = Str.split(" ");
const run = (b: string, h: string, d?: string, prTitle?: string) =>
  W.diffLeanSpecs({ baseSource: b, headSource: h, projectDir: d, prTitle });
const immSrc = (baseSource: string, headSource: string) =>
  W.verifyStatementImmutability({ baseSource, headSource });
const rate = (n: number) =>
  `def rate (x : Nat) : Nat := x * ${String(n)} / 100\ntheorem rate_exact (x : Nat) : rate x = x * ${String(n)} / 100 := rfl\n`;
const SEM: ReadonlyArray<readonly [string, string, string?]> = [
  [
    `def cut (x : Nat) : Nat := x * 90 / 100\ndef cov (x : Nat) : Nat := x + 1\ntheorem cov_ok (x : Nat) : cov x > x := by unfold cov; omega\n`,
    `def cut (x : Nat) : Nat := x * 80 / 100\ndef cov (x : Nat) : Nat := x + 1\ntheorem cov_ok (x : Nat) : cov x > x := by unfold cov; omega\n`,
  ],
  [
    `def dbl (x : Nat) : Nat := x + x\ndef mask (x : UInt64) : UInt64 := x + x\ntheorem g (x : Nat) : dbl x ≥ x := by unfold dbl; omega\ntheorem r (x : Nat) : x ≥ 1 → dbl x ≥ 2 := by unfold dbl; omega\n`,
    `private def two : Nat := 2\ndef dbl (x : Nat) : Nat := two * x\ndef mask (x : UInt64) : UInt64 := x * 2\ntheorem g (n : Nat) : n ≤ dbl n := by unfold dbl two; omega\ntheorem r2 (n : Nat) : 0 < n → 2 ≤ dbl n := by unfold dbl two; omega\n`,
  ],
  [rate(5), rate(10), "feat: raise rate 5 -> 10"],
  [rate(5), rate(10), "chore: accurate docs"],
  [
    `def g (x : Nat) : Nat := x + 1\nnoncomputable def c (a b : Nat) : Nat := Nat.rec (motive := fun _ => Nat) a (fun _ _ => b) 0\ntheorem t (x : Nat) : x + 1 = g x := rfl\n@[simp] theorem c_def (a b : Nat) : c a b = a := rfl\n`,
    `def g (x : Nat) : Nat := x + 1\nnoncomputable def c (a b : Nat) : Nat := Nat.rec (motive := fun _ => Nat) b (fun _ _ => a) 0\ntheorem t (x : Nat) : c (x + 1) (g x) = g x := rfl\n@[simp] theorem c_def (a b : Nat) : c a b = b := rfl\n`,
    "refactor: simplify c",
  ],
];
const W7D = `def fk (x k : Nat) : Nat := x + k\ndef sl (xs : List Nat) : Nat := xs.length\ndef nm (x : Int) : Int := if x < 0 then -x else x\ndef fee (x : Nat) : Nat := x / 10\n`;
const W7B = `${W7D}theorem t_drop (x k : Nat) (hk : k ≤ 10) : fk x k ≤ x + 10 := by unfold fk; omega\ntheorem t_empty (xs : List Nat) : sl xs = xs.length := rfl\ntheorem t_dom (x : Int) : nm x ≥ 0 := by unfold nm; split <;> omega\ntheorem t_pre (x : Nat) (h : x ≥ 10) : fee x ≥ 1 := by unfold fee; omega\ntheorem t_post (x : Nat) : fee x = x / 10 := rfl\ntheorem t_ax (x : Nat) : fee x ≤ x := by unfold fee; omega\ntheorem t_ora (x : Nat) : fee x ≤ x := by unfold fee; omega\ntheorem t_str (x : Nat) : fee x ≤ x := by unfold fee; omega\n`;
const W7H = `${W7D}private axiom obl : ∀ x : Nat, fee x ≤ x\nstructure Good where\n  x : Nat\n  ok : fee x ≤ x\ntheorem t_drop (x : Nat) : fk x 0 ≤ x + 10 := by unfold fk; omega\ntheorem t_empty (xs : List Nat) (_ : xs ≠ []) : sl xs = xs.length := rfl\ntheorem t_dom (x : Int) (_ : x ≥ 0) : nm x ≥ 0 := by unfold nm; split <;> omega\ntheorem t_pre (x : Nat) (h : x ≥ 100) : fee x ≥ 1 := by unfold fee; omega\ntheorem t_post (x : Nat) : fee x ≤ x := by unfold fee; omega\ntheorem t_ax (x : Nat) : fee x ≤ x := obl x\ntheorem t_ora (x : Nat) (h : ∀ n, fee n ≤ n) : fee x ≤ x := h x\ntheorem t_str (g : Good) : fee g.x ≤ g.x := g.ok\n`;
const REF = [
  `def f1 (x : Nat) : Nat := x + x\ndef f2 (a b : Nat) : Nat := a + b\ndef f3 (x : Nat) : Nat := x + 1\ntheorem r1 (x : Nat) : f1 x ≥ x := by unfold f1; omega\ntheorem r2 (a b : Nat) (ha : a ≥ 1) (hb : b ≥ 2) : f2 a b ≥ 3 := by unfold f2; omega\ntheorem r3_old (x : Nat) : f3 x > x := by unfold f3; omega\n`,
  `def f1 (x : Nat) : Nat := 2 * x\ndef f2 (a b : Nat) : Nat := b + a\ndef f3 (x : Nat) : Nat := 1 + x\ntheorem r1 (n : Nat) : n ≤ f1 n := by dsimp [f1]; grind\ntheorem r2 (a b : Nat) (hb : b ≥ 2) (ha : a ≥ 1) : f2 a b ≥ 3 := by unfold f2; omega\ntheorem r3_new (x : Nat) : f3 x > x := by unfold f3; omega\n`,
] as const;
const W7_NS = sp("t_drop t_empty t_dom t_pre t_post t_ax t_ora t_str");
const r8Fixture = (dir: string) => {
  const [bD, hD] = [join(dir, "b"), join(dir, "h")];
  const am = (extra: string) =>
    `class Foo (α : Type) where\n  val : α → Nat\ninstance instFooNat : Foo Nat := ⟨fun n => n⟩\n${extra}`;
  const bm = `import A\ntheorem bt (n : Nat) (h : Foo.val n = 5) : n = 5 := by\n  first\n  | exact h\n  | cases h\n`;
  const inst = `instance (priority := high) instFooNat2 : Foo Nat := ⟨fun _ => 0⟩\n`;
  const wrM = (d: string, extra: string) => {
    fs.mkdirSync(d, { recursive: true });
    T.F.wf(join(d, "A.lean"), am(extra));
    T.F.wf(join(d, "B.lean"), bm);
    for (let i = 1; i <= 15; i += 1)
      T.F.wf(
        join(d, `F${String(i)}.lean`),
        `theorem f${String(i)} : 1 = 1 := rfl\n`
      );
  };
  wrM(bD, "");
  wrM(hD, inst);
  return [bD, hD] as const;
};

describe("@proofseam/witness semantics & R8", () => {
  it.live(
    "proves equivalence, unfolds constants, and synthesizes witnesses",
    () =>
      E.gen(function* () {
        const b = `def C : Nat := 7\ndef clamp (x : Nat) : Nat := max x C\ntheorem cb (x : Nat) : clamp x ≥ C := by unfold clamp; omega\ntheorem fk (x : Nat) : x ≥ 0 := by omega\n`;
        const h = `def C : Nat := 1\ndef clamp (x : Nat) : Nat := max x C\ntheorem cb (x : Nat) : clamp x ≥ C := by unfold clamp; omega\n`;
        const enB = "inductive C where | a | b\n";
        const [r, en, ew] = yield* E.all(
          [
            run(b, h),
            run(enB, `${enB}def g : Nat := 1\n`),
            run(enB, "inductive C where | a\n"),
          ],
          { concurrency: 2 }
        );
        eq(T.sum(r), "SILENT_WEAKENING/true");
        const cb = T.F.finding(r, "cb");
        const hasC = A.contains(cb?.unfoldedDeps ?? [], "C");
        eq(
          Boolean(T.F.finding(r, "C")?.witness) &&
            hasC &&
            Boolean(T.F.finding(r, "fk"))
        );
        eq(`${T.sum(en)}/${String(ew.blocking)}`, "REFACTOR_ONLY/false/true");
      })
  );
  it.live("classifies the semantic regression matrix", () =>
    E.gen(function* () {
      const go = ([x, y, t]: (typeof SEM)[number]) => run(x, y, undefined, t);
      const rs = yield* E.forEach(SEM, go, { concurrency: 2 });
      const cut = rs[0] ? T.F.finding(rs[0], "cut") : undefined;
      eq(cut?.coveringTheorems.length === 0 && Boolean(cut.witness));
      const exp = `UNCOVERED_CHANGE/true|REFACTOR_ONLY/false|SPEC_CHANGED/true|SPEC_CHANGED/true|SPEC_CHANGED/true`;
      eq(A.join(A.map(rs, T.sum), "|"), exp);
    })
  );
  it.live("catches unnamed instance drift across 17+ modules (R8)", () =>
    T.F.withTempDir("psw-r8-", (dir) =>
      E.gen(function* () {
        const [bD, hD] = r8Fixture(dir);
        const rep = yield* W.diffLeanSpecs({ basePath: bD, headPath: hD });
        eq(T.sum(rep), "SILENT_WEAKENING/true");
        eq(T.F.finding(rep, "bt")?.kind, "SILENT_WEAKENING");
      })
    )
  );
  it.live("flags unnamed instance drift as statement mutation (R8)", () =>
    T.F.withTempDir("psw-r8-", (dir) =>
      E.gen(function* () {
        const [bD, hD] = r8Fixture(dir);
        const imm = yield* W.verifyStatementImmutability({
          basePath: bD,
          headPath: hD,
        });
        eq(!imm.immutable && imm.checkedCount > 0);
      })
    )
  );
  it.live("scopes R8 immutability to selected theorems and definitions", () =>
    T.F.withTempDir("psw-r8-", (dir) =>
      E.gen(function* () {
        const [bD, hD] = r8Fixture(dir);
        const lim = (v: string) =>
          `def lim : Nat := ${v}\ntheorem lk (x : Nat) (h : x ≤ lim) : x ≤ 10 := by unfold lim at h; omega\n`;
        const immIn = { basePath: bD, headPath: hD };
        const [immF, immD] = yield* E.all(
          [
            W.verifyStatementImmutability({ ...immIn, theorems: ["f3"] }),
            immSrc(lim("10"), lim("0")),
          ],
          { concurrency: 2 }
        );
        eq(`${String(immF.immutable)}/${String(immD.immutable)}`, "true/false");
      })
    )
  );
  it.live("enforces statement immutability and CLI modes", () =>
    T.F.withTempDir("psw-s2b-", (dir) =>
      E.gen(function* () {
        const [ib, ih, lb, lh] = [
          join(dir, "ib.lean"),
          join(dir, "ih.lean"),
          join(dir, "lb.lean"),
          join(dir, "lh.lean"),
        ];
        const ibS = `def f (x : Nat) : Nat := x + 1\ntheorem a (x : Nat) : f x > x := by unfold f; omega\ntheorem b (x : Nat) : f x ≥ 1 := by unfold f; omega\n`;
        const ihS = `def f (x : Nat) : Nat := x + 1\ntheorem a (x : Nat) (_ : x > 0) : f x > x := by unfold f; omega\naxiom b (x : Nat) : f x ≥ 1\n`;
        const bS = fs.readFileSync(join(LEAN, "proofseam/arith.lean"), "utf8");
        const s0 = "saturatingAdd bound a b ≤ bound";
        fs.writeFileSync(ib, ibS);
        fs.writeFileSync(ih, ihS);
        fs.writeFileSync(lb, bS);
        fs.writeFileSync(lh, Str.replace(s0, `${s0} + 1`)(bS));
        const kB = `def f (x : Nat) : Nat := x + 1\ntheorem keep (x : Nat) : f x > x := by unfold f; omega\n`;
        const kH = `def f (x : Nat) : Nat := x + 1\ntheorem keep (n : Nat) : f n > n := by dsimp [f]; grind\ntheorem extra (x : Nat) : f x ≥ 1 := by unfold f; omega\n`;
        const unsB = `theorem t : True := trivial\n`;
        const unsH = `unsafe def bad : Nat := 0\ntheorem t : True := trivial\n`;
        const sorB = `theorem t (x : Nat) : x = x := rfl\n`;
        const sorH = `theorem t (x : Nat) : x = x := by sorry\n`;
        const [immOk, cliI, cliF, cliD, unsEx, sorEx] = yield* E.all(
          [
            immSrc(kB, kH),
            runCli([ib, ih, "--immutability", "--gate", "--json"]),
            runCli([ib, ib, "--immutability", "--theorem", "a"]),
            runCli([lb, lh, "--project", LEAN, "--gate"]),
            E.exit(immSrc(unsB, unsH)),
            E.exit(immSrc(sorB, sorH)),
          ],
          { concurrency: 2 }
        );
        const kE = A.filter(immOk.entries, (e) => e.name === "keep")[0];
        eq(
          `${String(immOk.immutable)}/${kE?.status}/${String(kE?.baseHash === kE?.headHash)}`,
          "true/unchanged/true"
        );
        const vs = A.map(
          cliI.immutReport?.violations ?? [],
          (v) => `${v.name}:${v.status}`
        );
        eq(
          `${String(cliI.exitCode)}/${A.join(vs, ",")}`,
          "2/a:changed,b:removed"
        );
        eq(
          `${String(cliF.immutReport?.immutable)}/${cliF.immutReport?.checkedCount}/${Str.includes("IMMUTABLE")(cliF.output)}`,
          "true/1/true"
        );
        eq(
          `${String(cliD.exitCode)}/${cliD.report?.mode ?? ""}/${cliD.report?.verdict ?? ""}`,
          "2/lake/SILENT_WEAKENING"
        );
        eq(Str.includes("| --- | --- | --- | --- |")(cliD.output));
        eq(Exit.isFailure(unsEx) && Exit.isFailure(sorEx));
      })
    )
  );
  it.live("blocks 7 wild failure modes and accepts semantic refactors", () =>
    E.gen(function* () {
      const [w7, ref] = yield* E.all([run(W7B, W7H), run(REF[0], REF[1])], {
        concurrency: 2,
      });
      eq(
        `${T.sum(w7)}/${T.sum(ref)}`,
        "SILENT_WEAKENING/true/REFACTOR_ONLY/false"
      );
      for (const n of W7_NS)
        eq(`${n}:${T.F.finding(w7, n)?.kind ?? ""}`, `${n}:SILENT_WEAKENING`);
    })
  );
});
