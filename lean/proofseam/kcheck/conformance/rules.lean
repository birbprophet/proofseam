import proofseam.kcheck.inductive
import proofseam.kcheck.policy
import proofseam.kcheck.whnf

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

theorem permits_iff_nonvacuous : ∃ used : List String, ∃ name : String, name ∈ used :=
  ⟨[""], "", List.mem_cons_self⟩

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

def hintOrderCheck (a b c : ReducibilityHint) : Bool :=
  !ReducibilityHint.gt a a &&
  (!ReducibilityHint.gt a b || !ReducibilityHint.gt b a) &&
  (!(ReducibilityHint.gt a b && ReducibilityHint.gt b c) || ReducibilityHint.gt a c) &&
  (ReducibilityHint.gt a b || ReducibilityHint.gt b a || decide (a = b)) &&
  decide (ReducibilityHint.gt a b =
    decide (b.rank.1 < a.rank.1 ∨ (a.rank.1 = b.rank.1 ∧ b.rank.2 < a.rank.2)))

theorem hint_gt_trichotomy (a b : ReducibilityHint) :
    ReducibilityHint.gt a b = true ∨ ReducibilityHint.gt b a = true ∨ a = b := by
  cases a with
  | irreducible =>
    cases b with
    | irreducible => exact Or.inr (Or.inr rfl)
    | regular h => exact Or.inr (Or.inl (ReducibilityHint.regular_beats_irreducible h))
    | abbrevHint => exact Or.inr (Or.inl ReducibilityHint.abbrev_beats_irreducible)
  | regular h1 =>
    cases b with
    | irreducible => exact Or.inl (ReducibilityHint.regular_beats_irreducible h1)
    | regular h2 =>
      by_cases hlt : h2 < h1
      · exact Or.inl (by rw [ReducibilityHint.regular_height_order]; exact decide_eq_true hlt)
      · by_cases hgt : h1 < h2
        · exact Or.inr (Or.inl (by rw [ReducibilityHint.regular_height_order]; exact decide_eq_true hgt))
        · have heq : h1 = h2 := by omega
          exact Or.inr (Or.inr (congrArg ReducibilityHint.regular heq))
    | abbrevHint => exact Or.inr (Or.inl (ReducibilityHint.abbrev_beats_regular h1))
  | abbrevHint =>
    cases b with
    | irreducible => exact Or.inl ReducibilityHint.abbrev_beats_irreducible
    | regular h => exact Or.inl (ReducibilityHint.abbrev_beats_regular h)
    | abbrevHint => exact Or.inr (Or.inr rfl)

theorem hintOrderCheck_true (a b c : ReducibilityHint) : hintOrderCheck a b c = true := by
  unfold hintOrderCheck
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨ReducibilityHint.gt_irrefl a, ?_⟩, ?_⟩, ?_⟩, decide_eq_true rfl⟩
  · cases hab : ReducibilityHint.gt a b
    · exact Or.inl rfl
    · exact Or.inr (ReducibilityHint.gt_asymm a b hab)
  · cases hab : ReducibilityHint.gt a b
    · exact Or.inl rfl
    · cases hbc : ReducibilityHint.gt b c
      · exact Or.inl rfl
      · exact Or.inr (ReducibilityHint.gt_trans a b c hab hbc)
  · rcases hint_gt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (decide_eq_true h)

def natDivModCheck (a b : Nat) : Bool :=
  decide (b * natKernelDiv a b + natKernelMod a b = a) &&
  (decide (b ≠ 0) || decide (natKernelDiv a b = 0 ∧ natKernelMod a b = a)) &&
  (decide (b = 0) || decide (natKernelMod a b < b))

theorem natDivModCheck_true (a b : Nat) : natDivModCheck a b = true := by
  unfold natDivModCheck
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨natKernelDiv_mod_identity a b, ?_⟩, ?_⟩
  · by_cases hb : b = 0
    · subst hb
      exact Or.inr ⟨natKernelDiv_zero a, natKernelMod_zero a⟩
    · exact Or.inl hb
  · by_cases hb : b = 0
    · exact Or.inl hb
    · refine Or.inr ?_
      simp only [natKernelMod, hb, ↓reduceIte]
      exact Nat.mod_lt a (Nat.pos_of_ne_zero hb)

theorem liftLooseBVars_add (e : Expr) (c a b : Nat) :
    Expr.liftLooseBVars c b (Expr.liftLooseBVars c a e) = Expr.liftLooseBVars c (a + b) e := by
  induction e generalizing c with
  | bvar idx =>
    by_cases hle : c ≤ idx
    · have hle' : c ≤ idx + a := Nat.le_trans hle (Nat.le_add_right idx a)
      simp only [Expr.liftLooseBVars, hle, hle', ↓reduceIte, Nat.add_assoc]
    · simp only [Expr.liftLooseBVars, hle, ↓reduceIte]
  | fvar _ => rfl
  | sort _ => rfl
  | app _ _ ihf iha => simp only [Expr.liftLooseBVars, ihf c, iha c]
  | lam _ _ iht ihb => simp only [Expr.liftLooseBVars, iht c, ihb (c + 1)]
  | forallE _ _ iht ihb => simp only [Expr.liftLooseBVars, iht c, ihb (c + 1)]
  | letE _ _ _ iht ihv ihb => simp only [Expr.liftLooseBVars, iht c, ihv c, ihb (c + 1)]
  | mdata _ ih => simp only [Expr.liftLooseBVars, ih c]

theorem liftLooseBVars_stripMData (e : Expr) (c a : Nat) :
    Expr.stripMData (Expr.liftLooseBVars c a e) = Expr.liftLooseBVars c a (Expr.stripMData e) := by
  induction e with
  | bvar _ =>
    simp only [Expr.liftLooseBVars, Expr.stripMData]
    split <;> rfl
  | mdata _ ih => exact ih
  | _ => rfl

theorem instantiateAt_stripMData_of_clean (e v : Expr) (offset : Nat) (hv : isMData v = false) :
    Expr.stripMData (Expr.instantiateAt offset v e) =
    Expr.instantiateAt offset v (Expr.stripMData e) := by
  induction e with
  | bvar _ =>
    simp only [Expr.instantiateAt, Expr.stripMData]
    split
    · rfl
    · split
      · cases v with
        | bvar _ =>
          simp only [Expr.liftLooseBVars]
          split <;> rfl
        | mdata _ => exact Bool.noConfusion hv
        | _ => rfl
      · rfl
  | mdata _ ih => exact ih
  | _ => rfl

theorem stripMData_instantiateAt (e v : Expr) (offset : Nat) :
    Expr.stripMData (Expr.instantiateAt offset v e) =
    Expr.stripMData (Expr.instantiateAt offset v (Expr.stripMData e)) := by
  induction e with
  | mdata _ ih => exact ih
  | _ => rfl

theorem abstractAt_stripMData (e : Expr) (offset fv : Nat) :
    Expr.stripMData (Expr.abstractAt offset fv e) = Expr.abstractAt offset fv (Expr.stripMData e) := by
  induction e with
  | bvar _ =>
    simp only [Expr.abstractAt, Expr.stripMData]
    split <;> rfl
  | fvar _ =>
    simp only [Expr.abstractAt, Expr.stripMData]
    split <;> rfl
  | mdata _ ih => exact ih
  | _ => rfl

def substCheck (e v : Expr) (c a b offset fv : Nat) : Bool :=
  decide (Expr.liftLooseBVars c 0 e = e) &&
  decide (Expr.liftLooseBVars c b (Expr.liftLooseBVars c a e) = Expr.liftLooseBVars c (a + b) e) &&
  (e.hasLooseBVarGe c || decide (Expr.liftLooseBVars c a e = e)) &&
  (e.hasLooseBVarGe offset || decide (Expr.instantiateAt offset v e = e)) &&
  (e.hasFVar || e.hasLooseBVarGe offset || decide (Expr.abstractAt offset fv e = e)) &&
  decide (Expr.instantiateAt offset (.fvar fv) (Expr.abstractAt offset fv e) = e) &&
  decide (Expr.stripMData (Expr.stripMData e) = Expr.stripMData e) &&
  !isMData (Expr.stripMData e) &&
  decide (Expr.stripMData (Expr.liftLooseBVars c a e) = Expr.liftLooseBVars c a (Expr.stripMData e)) &&
  decide (Expr.stripMData (Expr.instantiateAt offset v e) =
    Expr.stripMData (Expr.instantiateAt offset v (Expr.stripMData e))) &&
  (isMData v || decide (Expr.stripMData (Expr.instantiateAt offset v e) =
    Expr.instantiateAt offset v (Expr.stripMData e))) &&
  decide (Expr.stripMData (Expr.abstractAt offset fv e) = Expr.abstractAt offset fv (Expr.stripMData e))

theorem substCheck_true (e v : Expr) (c a b offset fv : Nat) :
    substCheck e v c a b offset fv = true := by
  unfold substCheck
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Expr.liftLooseBVars_zero e c, liftLooseBVars_add e c a b⟩, ?_⟩, ?_⟩, ?_⟩,
    Expr.instantiateAt_abstractAt e offset fv⟩, Expr.stripMData_idempotent e⟩,
    stripMData_not_mdata e⟩, liftLooseBVars_stripMData e c a⟩,
    stripMData_instantiateAt e v offset⟩, ?_⟩, abstractAt_stripMData e offset fv⟩
  · cases h : e.hasLooseBVarGe c
    · exact Or.inr (Expr.liftLooseBVars_closed e c a h)
    · exact Or.inl rfl
  · cases h : e.hasLooseBVarGe offset
    · exact Or.inr (Expr.instantiateAt_closed e v offset h)
    · exact Or.inl rfl
  · cases hf : e.hasFVar
    · cases hb : e.hasLooseBVarGe offset
      · exact Or.inr (Expr.abstractAt_no_fvar_closed e offset fv hf hb)
      · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
  · cases hv : isMData v
    · exact Or.inr (instantiateAt_stripMData_of_clean e v offset hv)
    · exact Or.inl rfl

end Proofseam.KCheck.Conformance
