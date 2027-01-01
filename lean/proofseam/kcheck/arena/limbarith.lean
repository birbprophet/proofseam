import proofseam.kcheck.arena.limbs

namespace Proofseam.KCheck.Arena
private theorem evalLimbs_addCarryList (base : Nat) (xs : List Nat) (carry : Nat) (hb : 2 ≤ base) :
    evalLimbs base (addCarryList base carry xs) = evalLimbs base xs + carry := by
  induction xs generalizing carry with
  | nil => simp only [addCarryList, evalLimbs, Nat.zero_add]; exact evalLimbs_encodeLimbs base carry hb
  | cons x xs ih =>
    simp only [addCarryList, evalLimbs]; rw [ih ((x + carry) / base)]; simp only [Nat.mul_add]
    have hdm := Nat.div_add_mod (x + carry) base; omega

private theorem addCarryList_bounded (base : Nat) (xs : List Nat) (carry : Nat) (hb : 2 ≤ base) :
    ∀ z ∈ addCarryList base carry xs, z < base := by
  induction xs generalizing carry with
  | nil => simpa only [addCarryList] using encodeLimbs_bounded base carry hb
  | cons x xs ih =>
    intro z hz; simp only [addCarryList, List.mem_cons] at hz
    cases hz with | inl heq => subst heq; exact Nat.mod_lt _ (by omega) | inr htail => exact ih ((x + carry) / base) z htail

theorem evalLimbs_addLimbsCarry (base : Nat) (a b : List Nat) (carry : Nat) (hb : 2 ≤ base) :
    evalLimbs base (addLimbsCarry base a b carry) = evalLimbs base a + evalLimbs base b + carry := by
  induction a generalizing b carry with
  | nil => simp only [addLimbsCarry, evalLimbs, Nat.zero_add]; exact evalLimbs_addCarryList base b carry hb
  | cons x xs iha =>
    cases b with
    | nil => simp only [addLimbsCarry, evalLimbs, Nat.add_zero]; simpa only [evalLimbs] using evalLimbs_addCarryList base (x :: xs) carry hb
    | cons y ys =>
      simp only [addLimbsCarry, evalLimbs]; rw [iha ys ((x + y + carry) / base)]; simp only [Nat.mul_add]
      have hdm := Nat.div_add_mod (x + y + carry) base; omega

theorem addLimbsCarry_bounded (base : Nat) (a b : List Nat) (carry : Nat) (hb : 2 ≤ base) :
    ∀ x ∈ addLimbsCarry base a b carry, x < base := by
  induction a generalizing b carry with
  | nil => simpa only [addLimbsCarry] using addCarryList_bounded base b carry hb
  | cons x xs iha =>
    cases b with
    | nil => simpa only [addLimbsCarry] using addCarryList_bounded base (x :: xs) carry hb
    | cons y ys =>
      intro z hz; simp only [addLimbsCarry, List.mem_cons] at hz
      cases hz with | inl heq => subst heq; exact Nat.mod_lt _ (by omega) | inr htail => exact iha ys ((x + y + carry) / base) z htail

theorem addLimbs_sound (base : Nat) (a b : List Nat) (hb : 2 ≤ base) :
    evalLimbs base (addLimbs base a b) = evalLimbs base a + evalLimbs base b ∧
    isCanonicalLimbs base (addLimbs base a b) = true :=
  ⟨by unfold addLimbs; rw [evalLimbs_trimLimbs, evalLimbs_addLimbsCarry base a b 0 hb, Nat.add_zero],
   trimLimbs_canonical base (addLimbsCarry base a b 0) (addLimbsCarry_bounded base a b 0 hb)⟩

theorem isCanonicalDecimal_single (d : Nat) (h : d < 10) :
    isCanonicalDecimal [d] = true :=
  JsonCodec.isCanonicalDecimal_single d h

theorem isCanonicalDecimal_leading_zero (d : Nat) (ds : List Nat) :
    isCanonicalDecimal (0 :: d :: ds) = false :=
  JsonCodec.isCanonicalDecimal_leading_zero d ds

theorem isCanonicalDecimal_nonempty (digits : List Nat)
    (h : isCanonicalDecimal digits = true) :
    digits ≠ [] ∧ ∀ d ∈ digits, d < 10 :=
  JsonCodec.isCanonicalDecimal_nonempty digits h

theorem evalDecimalAux_eq (acc : Nat) (ds : List Nat) :
    evalDecimalAux acc ds = acc * 10 ^ ds.length + evalDecimal ds :=
  JsonCodec.evalDecimalAux_eq acc ds

theorem evalDecimal_cons (d : Nat) (ds : List Nat) :
    evalDecimal (d :: ds) = d * 10 ^ ds.length + evalDecimal ds :=
  JsonCodec.evalDecimal_cons d ds

private theorem evalLimbs_append_singleton (base : Nat) (xs : List Nat) (d : Nat) :
    evalLimbs base (xs ++ [d]) = evalLimbs base xs + base ^ xs.length * d := by
  induction xs with
  | nil => simp [evalLimbs]
  | cons x xs ih =>
    simp only [List.cons_append, evalLimbs, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm base (base ^ xs.length)]
    omega

theorem evalDecimal_eq_evalLimbs_reverse (digits : List Nat) :
    evalDecimal digits = evalLimbs 10 digits.reverse := by
  induction digits with
  | nil => rfl
  | cons d ds ih =>
    rw [evalDecimal_cons, List.reverse_cons, evalLimbs_append_singleton, ← ih,
      List.length_reverse, Nat.mul_comm d (10 ^ ds.length), Nat.add_comm]

theorem isCanonicalDecimal_zero_iff (digits : List Nat) (h : isCanonicalDecimal digits = true) :
    evalDecimal digits = 0 ↔ digits = [0] :=
  JsonCodec.isCanonicalDecimal_zero_iff digits h

private theorem getLast?_append_singleton {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => rfl
  | cons _ ys ih => cases ys with | nil => rfl | cons _ _ => simpa [List.getLast?_cons_cons] using ih

theorem isCanonicalDecimal_reverse_canonical_limbs (digits : List Nat)
    (h : isCanonicalDecimal digits = true) (hne : digits ≠ [0]) :
    isCanonicalLimbs 10 digits.reverse = true := by
  have hne_all := isCanonicalDecimal_nonempty digits h
  unfold isCanonicalLimbs
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun x hx => hne_all.2 x (List.mem_reverse.mp hx), ?_⟩
  cases digits with
  | nil => exact absurd rfl hne_all.1
  | cons d ds =>
    rw [List.reverse_cons, getLast?_append_singleton]
    simp only [ne_eq, Option.some.injEq]
    cases ds with
    | nil => intro hd0; exact hne (by subst hd0; rfl)
    | cons _ _ => simp only [isCanonicalDecimal, JsonCodec.isCanonicalDecimal, Bool.and_eq_true, decide_eq_true_eq] at h; omega

theorem canonical_decimal_eq_iff (a b : List Nat)
    (ha : isCanonicalDecimal a = true) (hb : isCanonicalDecimal b = true) :
    a = b ↔ evalDecimal a = evalDecimal b := by
  refine ⟨fun h => h ▸ rfl, fun hev => ?_⟩
  by_cases ha0 : a = [0]
  · subst ha0; exact ((isCanonicalDecimal_zero_iff b hb).mp hev.symm).symm
  · have hb0 : b ≠ [0] := fun h => ha0 ((isCanonicalDecimal_zero_iff a ha).mp (by rw [hev, h]; rfl))
    have hrev_ev : evalLimbs 10 a.reverse = evalLimbs 10 b.reverse := by
      rw [← evalDecimal_eq_evalLimbs_reverse, ← evalDecimal_eq_evalLimbs_reverse, hev]
    have hrev := (canonical_limbs_eq_iff 10 a.reverse b.reverse (by omega)
      (isCanonicalDecimal_reverse_canonical_limbs a ha ha0)
      (isCanonicalDecimal_reverse_canonical_limbs b hb hb0)).mpr hrev_ev
    simpa using congrArg List.reverse hrev

end Proofseam.KCheck.Arena
