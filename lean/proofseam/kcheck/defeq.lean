namespace Proofseam.KCheck

inductive ReducibilityHint where
  | irreducible
  | regular (height : Nat)
  | abbrevHint
deriving DecidableEq, Repr

namespace ReducibilityHint

def rank : ReducibilityHint → Nat × Nat
  | .abbrevHint => (2, 0)
  | .regular h => (1, h)
  | .irreducible => (0, 0)

def gt (a b : ReducibilityHint) : Bool :=
  let ra := rank a
  let rb := rank b
  decide (rb.1 < ra.1 ∨ (ra.1 = rb.1 ∧ rb.2 < ra.2))

theorem abbrev_beats_regular (h : Nat) : gt .abbrevHint (.regular h) = true := by
  unfold gt
  rw [decide_eq_true_eq]
  simp only [rank]
  omega

theorem abbrev_beats_irreducible : gt .abbrevHint .irreducible = true := by
  decide

theorem regular_beats_irreducible (h : Nat) : gt (.regular h) .irreducible = true := by
  unfold gt
  rw [decide_eq_true_eq]
  simp only [rank]
  omega

theorem regular_height_order (h1 h2 : Nat) :
    gt (.regular h1) (.regular h2) = decide (h2 < h1) := by
  simp only [gt, rank]
  by_cases h : h2 < h1
  · simp [h]
  · simp [h]

theorem gt_irrefl (h : ReducibilityHint) : gt h h = false := by
  cases h with
  | irreducible => decide
  | abbrevHint => decide
  | regular n =>
    simp only [gt, rank, Nat.lt_irrefl, and_false, or_self, decide_false]

theorem gt_asymm (a b : ReducibilityHint) (hab : gt a b = true) : gt b a = false := by
  simp only [gt, decide_eq_true_eq] at hab
  simp only [gt, decide_eq_false_iff_not]
  omega

theorem gt_trans (a b c : ReducibilityHint)
    (hab : gt a b = true) (hbc : gt b c = true) : gt a c = true := by
  simp only [gt, decide_eq_true_eq] at hab hbc ⊢
  omega

end ReducibilityHint

def natKernelDiv (a b : Nat) : Nat :=
  if b = 0 then 0 else a / b

def natKernelMod (a b : Nat) : Nat :=
  if b = 0 then a else a % b

theorem natKernelDiv_zero (a : Nat) : natKernelDiv a 0 = 0 :=
  rfl

theorem natKernelMod_zero (a : Nat) : natKernelMod a 0 = a :=
  rfl

theorem natKernelDiv_mod_identity (a b : Nat) :
    b * natKernelDiv a b + natKernelMod a b = a := by
  by_cases hb : b = 0
  · subst hb
    simp [natKernelDiv, natKernelMod]
  · simp only [natKernelDiv, natKernelMod, hb, ↓reduceIte]
    exact Nat.div_add_mod a b

theorem natKernelSub_le_zero (a b : Nat) (h : a ≤ b) : a - b = 0 :=
  Nat.sub_eq_zero_of_le h

end Proofseam.KCheck
