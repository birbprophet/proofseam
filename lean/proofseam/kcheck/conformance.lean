import proofseam.kcheck.inductive
import proofseam.kcheck.policy

namespace Proofseam.KCheck.Conformance

open Proofseam.Kcheck.Inductive

def depth : Level → Nat
  | .zero | .param _ => 0
  | .succ a => depth a + 1
  | .max a b | .imax a b => max (depth a) (depth b)

def params : Level → List Nat
  | .zero => []
  | .param i => [i]
  | .succ a => params a
  | .max a b | .imax a b => params a ++ params b

theorem eval_congr (l : Level) (f g : Nat → Nat)
    (h : ∀ i ∈ params l, f i = g i) : l.eval f = l.eval g := by
  induction l with
  | zero => rfl
  | param i => exact h i (by simp [params])
  | succ a ih => rw [Level.eval, Level.eval, ih h]
  | max a b ha hb | imax a b ha hb =>
    simp only [params, List.forall_mem_append] at h
    rw [Level.eval, Level.eval, ha h.1, hb h.2]

def assignments (bound : Nat) : List Nat → List (Nat → Nat)
  | [] => [fun _ => 0]
  | i :: is => (assignments bound is).flatMap fun f =>
    (List.range (bound + 1)).map fun n j => if j = i then n else f j

theorem assignments_cover (bound : Nat) (ids : List Nat) (f : Nat → Nat)
    (h : ∀ i, f i ≤ bound) :
    ∃ g ∈ assignments bound ids, ∀ i ∈ ids, g i = f i := by
  induction ids with
  | nil => exact ⟨fun _ => 0, by simp [assignments], by simp⟩
  | cons i is ih =>
    obtain ⟨g, hg, eq⟩ := ih
    refine ⟨fun j => if j = i then f i else g j, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr
        ⟨f i, List.mem_range.mpr (Nat.lt_succ_of_le (h i)), rfl⟩⟩
    · intro j hj
      dsimp only
      split
      · subst j
        rfl
      · rename_i ne
        exact eq j ((List.mem_cons.mp hj).resolve_left ne)

def compress (cap shift : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if f i = 0 then 0 else min (cap + 1) (max 1 (f i - shift))

theorem compress_zero (l : Level) (cap shift : Nat) (f : Nat → Nat) :
    l.eval (compress cap shift f) = 0 ↔ l.eval f = 0 := by
  induction l with
  | zero => rfl
  | param i => simp only [Level.eval, compress]; split <;> omega
  | succ => simp [Level.eval]
  | max a b ha hb => simp only [Level.eval, Nat.max_eq_max, Nat.max_eq_zero_iff, ha, hb]
  | imax a b _ hb =>
    simp only [Level.eval, hb, Nat.max_eq_max]
    split <;> omega

theorem compress_le (l : Level) (cap shift : Nat) (f : Nat → Nat) (k : Nat)
    (hc : k ≤ cap) (hs : shift = 0 ∨ depth l < k) :
    l.eval (compress cap shift f) ≤ k ↔ l.eval f ≤ k + shift := by
  induction l generalizing k with
  | zero => simp [Level.eval]
  | param i =>
    simp only [Level.eval, compress]
    simp only [depth] at hs
    split <;> omega
  | succ a ih =>
    simp only [depth] at hs
    simp only [Level.eval]
    cases k with
    | zero => omega
    | succ k =>
      have h := ih k (by omega) (by omega)
      omega
  | max a b ha hb | imax a b ha hb =>
    simp only [depth] at hs
    have left := ha k hc (by omega)
    have right := hb k hc (by omega)
    simp only [Level.eval, Nat.max_eq_max, compress_zero]
    first
    | exact Nat.max_le.trans ((and_congr left right).trans Nat.max_le.symm)
    | split
      · simp
      · rw [Nat.max_le, Nat.max_le, left, right]

def isEquiv (a b : Level) : Bool :=
  let cap := max (depth a) (depth b) + 1
  (assignments (cap + 1) (params a ++ params b).eraseDups).all fun f =>
    decide (a.eval f = b.eval f)

theorem isEquiv_iff (a b : Level) : isEquiv a b = true ↔ a.Leq b ∧ b.Leq a := by
  rw [isEquiv, List.all_eq_true]
  constructor
  · intro h
    suffices eq : ∀ f, a.eval f = b.eval f from
      ⟨fun f => Nat.le_of_eq (eq f), fun f => Nat.le_of_eq (eq f).symm⟩
    intro f
    let cap := max (depth a) (depth b) + 1
    let threshold := min (a.eval f) (b.eval f)
    let k := min threshold cap
    let shift := threshold - cap
    let small := compress cap shift f
    obtain ⟨g, hg, agree⟩ := assignments_cover (cap + 1)
      (params a ++ params b).eraseDups small (by intro i; unfold small compress; split <;> omega)
    simp only [List.mem_eraseDups, List.forall_mem_append] at agree
    have eq := of_decide_eq_true (h g hg)
    rw [eval_congr a g small agree.1, eval_congr b g small agree.2] at eq
    have ha := compress_le a cap shift f k (by omega) (by unfold shift k cap; omega)
    have hb := compress_le b cap shift f k (by omega) (by unfold shift k cap; omega)
    unfold small at eq
    unfold k shift threshold at ha hb
    unfold shift threshold at eq
    omega
  · rintro ⟨ab, ba⟩ f _
    exact decide_eq_true (Nat.le_antisymm (ab f) (ba f))

def permits (p : AxiomPolicy) (used : List String) : Bool := p.allAllowed used

theorem permits_iff (p : AxiomPolicy) (used : List String) :
    permits p used = true ↔ ∀ name ∈ used, p.isAllowed name = true :=
  List.all_eq_true

def fastPath (e : Expr) (offset : Nat) : Bool := !e.hasLooseBVarGe offset

theorem fastPath_sound (e v : Expr) (offset fv : Nat) (h : fastPath e offset = true) :
    Expr.instantiateAt offset v e = e ∧ (e.hasFVar = false → e.abstractAt offset fv = e) := by
  have closed := (Bool.not_eq_true' _).mp h
  exact ⟨Expr.instantiateAt_closed e v offset closed,
    fun hf => Expr.abstractAt_no_fvar_closed e offset fv hf closed⟩

inductive Arithmetic where
  | div (a b : Nat)
  | mod (a b : Nat)
  | lit (n : Nat)

def value : Arithmetic → Nat
  | .div a b => natKernelDiv a b
  | .mod a b => natKernelMod a b
  | .lit n => n

def defEq (a b : Arithmetic) : Bool := decide (value a = value b)

theorem defEq_iff (a b : Arithmetic) : defEq a b = true ↔ value a = value b :=
  by simp [defEq]

theorem defEq_refl (a : Arithmetic) : defEq a a = true :=
  (defEq_iff a a).mpr rfl

theorem defEq_symm (a b : Arithmetic) : defEq a b = defEq b a :=
  Bool.eq_iff_iff.mpr ((defEq_iff a b).trans (eq_comm.trans (defEq_iff b a).symm))

theorem defEq_trans (a b c : Arithmetic) (ab : defEq a b = true) (bc : defEq b c = true) :
    defEq a c = true :=
  (defEq_iff a c).mpr (((defEq_iff a b).mp ab).trans ((defEq_iff b c).mp bc))

def positive (members : Nat) (fields : List Shape) : Bool := fields.all (strictPositivity members)

theorem positive_sound (members : Nat) (fields : List Shape) (h : positive members fields = true) :
    ∀ s ∈ fields, Positive members s :=
  fun s hs => strictPositivity_sound (List.all_eq_true.mp h s hs)

def canEliminate (ctors : List (List Field)) : Bool := largeElimination ctors

theorem canEliminate_sound {α : Type} (indices : Nat → α) (ctors : List (List Field))
    (h : canEliminate ctors = true) : Subsingleton (Alternatives indices ctors) :=
  largeElimination_sound indices h

private def row (domain : String) (verdict : Bool) (tokens : List String) : String :=
  "[" ++ domain.quote ++ "," ++ toString verdict ++ "," ++ (String.intercalate " " tokens).quote ++ "]"

private def levelTokens : Level → List String
  | .zero => ["zero"]
  | .param i => ["param", toString i]
  | .succ a => "succ" :: levelTokens a
  | .max a b => "max" :: levelTokens a ++ levelTokens b
  | .imax a b => "imax" :: levelTokens a ++ levelTokens b

private def levelRows (i j : Nat) : List String :=
  let u := Level.param i
  let a := (List.range (i % 5)).foldl (fun l _ => l.succ) u
  let b := Level.param j
  let one := Level.succ .zero
  let guard := Level.max u b
  let c := Level.imax a b
  let pairs : List (Level × Level) := [
    (.max a b, .max b a), (.max (.succ a) (.succ b), .succ (.max a b)),
    (.max (.succ a) b, .succ (.max a b)), (.max a (.succ a), .succ a),
    (.imax a .zero, .zero), (.imax a (.succ b), .max a (.succ b)),
    (.imax one b, b), (.imax (.succ one) b, b), (.imax a b, .max a b),
    (.imax u b, .imax b u), (.imax a b, .imax (.max a b) b),
    (.succ (.imax a b), .imax (.succ a) b), (.max .zero a, b),
    (.imax one guard, guard), (.imax (.succ a) guard, .max (.succ a) guard),
    (.imax c (.succ a), .max c (.succ a)), (.imax c b, .succ c)]
  pairs.map fun (x, y) => row "level" (isEquiv x y) (levelTokens x ++ levelTokens y)

private def policyRow (p : AxiomPolicy) (used : List String) : String :=
  let tokens := match p with
    | .strict => ["strict"]
    | .standard => ["standard"]
    | .custom names => "custom" :: toString names.length :: names
  row "policy" (permits p used) (tokens ++ used)

private def exprTokens : Expr → List String
  | .bvar i => ["b", toString i]
  | .fvar i => ["f", toString i]
  | .sort l => "sort" :: levelTokens l
  | .app a b => "app" :: exprTokens a ++ exprTokens b
  | .lam a b => "lam" :: exprTokens a ++ exprTokens b
  | .forallE a b => "pi" :: exprTokens a ++ exprTokens b
  | .letE a b c => "let" :: exprTokens a ++ exprTokens b ++ exprTokens c
  | .mdata a => "meta" :: exprTokens a

private def substRows (i j : Nat) : List String :=
  let ty := Expr.sort .zero
  let v := Expr.app (.bvar (j % 4)) (.fvar j)
  let body := fun n => Expr.app (.bvar n) (.app (.fvar i) (.fvar j))
  let count := 3 + i % 9
  let nest := fun e => (List.range count).foldl (fun t n =>
    match (n + j) % 3 with
    | 0 => Expr.lam ty t
    | 1 => Expr.forallE ty t
    | _ => Expr.letE ty (.fvar j) t) e
  let terms : List Expr := [
    .lam ty (.forallE ty (.app (.bvar 0) (.bvar 1))),
    .lam ty (.forallE ty (body 1)), .lam ty (.forallE ty (body 2)),
    .lam (body 0) (.letE ty (body 1) (.mdata (body 3))),
    .letE ty (.fvar i) (.lam ty (.letE ty (body 0) (body 2))),
    .app (body 0) (.lam ty (body 0)), .lam ty (body 32), .lam ty (body 33),
    nest (body (count - 1)), nest (body count), nest (body (count + 1))]
  terms.map fun e => row "subst" (fastPath e 0) (toString i :: exprTokens e ++ exprTokens v ++
    exprTokens (Expr.instantiateAt 0 v e) ++ exprTokens (e.abstractAt 0 i))

private def arithmeticTokens : Arithmetic → List String
  | .div a b => ["div", toString a, toString b]
  | .mod a b => ["mod", toString a, toString b]
  | .lit n => ["lit", toString n]

private def defEqRows (a b : Nat) : List String :=
  let pairs : List (Arithmetic × Arithmetic) := [
    (.div a 0, .mod a 1), (.mod a 0, .div a 1), (.div a b, .mod a b),
    (.mod a b, .div (2 * (a % b)) 2), (.div a b, .mod (a / b + 1) (a + 2))]
  pairs.map fun (x, y) => row "defeq" (defEq x y)
    (arithmeticTokens x ++ arithmeticTokens (.lit (value x)) ++ arithmeticTokens y)

private def shapeTokens : Shape → List String
  | .atom => ["atom"]
  | .family i args => "family" :: toString i :: shapeTokens args
  | .pi a b => "pi" :: shapeTokens a ++ shapeTokens b
  | .nested a b => "nested" :: shapeTokens a ++ shapeTokens b

private def positiveRow (fields : List Shape) : String :=
  row "positive" (positive 1 fields) (toString fields.length :: fields.flatMap shapeTokens)

private def fieldTokens : Field → List String
  | .proof _ => ["proof"]
  | .indexed i => ["index", toString i]
  | .hidden => ["hidden"]

private def eliminationRow (ctors : List (List Field)) : String :=
  row "elim" (canEliminate ctors) (toString ctors.length :: ctors.flatMap fun fs =>
    toString fs.length :: fs.flatMap fieldTokens)

private def gates : List String :=
  let r := Shape.family 0 .atom
  let shapes : List (List Shape) := [
    [r], [.pi .atom r], [.pi .atom (.pi .atom r)], [r, .pi .atom r],
    [.pi (.pi .atom .atom) r, r], [.pi r .atom], [.pi r r],
    [.pi (.pi r .atom) r], [.pi .atom (.pi r r)], [r, .pi r .atom]]
  let p := Field.proof (∀ q : Prop, q → q)
  let ctors : List (List (List Field)) := [
    [], [[]], [[p]], [[p, p]], [[.indexed 0]], [[p, .indexed 0]], [[.hidden]],
    [[p, .hidden]], [[.indexed 0, .hidden]], [[], []], [[p], [p]]]
  shapes.map positiveRow ++ ctors.map eliminationRow

private def step (s : Nat) : Nat := (1664525 * s + 1013904223) % 4294967296

def vectors (seed : Nat) : List String :=
  let fixed := [policyRow .standard standardAxioms, policyRow .standard ["sorryAx"],
    policyRow .strict ["propext"], policyRow .standard ["Classical.Choice"]]
  gates ++ fixed ++ (List.range 16).flatMap fun n =>
    let s := step (step (seed + n))
    let i := s % 100000 + 1
    let j := i + 1 + step s % 100
    let name := "Extra." ++ toString i
    let p := AxiomPolicy.standard.withAllowed name
    levelRows i j ++ substRows i j ++ defEqRows s (step s % 97 + 1) ++
      [policyRow p [name, "Quot.sound"], policyRow p [name, name ++ "x"],
       policyRow .standard ["propext", name], policyRow (.custom [name, name]) [name]]

def emit (seed : Nat) : IO Unit :=
  (vectors seed).forM IO.println

end Proofseam.KCheck.Conformance
