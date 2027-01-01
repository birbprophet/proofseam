import proofseam.kcheck.arena.exportdag

namespace Proofseam.KCheck.Arena
def encodeLimbs (base n : Nat) : List Nat :=
  encodeLimbsFuel base n n

def cmpLimbsLE : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match cmpLimbsLE as bs with
    | .eq => compare a b
    | ord => ord

def cmpLimbs (a b : List Nat) : Ordering :=
  match compare a.length b.length with
  | .eq => cmpLimbsLE a b
  | ord => ord

def addCarryList (base : Nat) : Nat → List Nat → List Nat
  | carry, [] => encodeLimbs base carry
  | carry, x :: xs =>
    let s := x + carry
    (s % base) :: addCarryList base (s / base) xs

def addLimbsCarry (base : Nat) : List Nat → List Nat → Nat → List Nat
  | [], bs, carry => addCarryList base carry bs
  | a :: as, [], carry => addCarryList base carry (a :: as)
  | a :: as, b :: bs, carry =>
    let s := a + b + carry
    (s % base) :: addLimbsCarry base as bs (s / base)

def addLimbs (base : Nat) (a b : List Nat) : List Nat :=
  trimLimbs (addLimbsCarry base a b 0)

abbrev isCanonicalDecimal := JsonCodec.isCanonicalDecimal

abbrev evalDecimalAux := JsonCodec.evalDecimalAux

abbrev evalDecimal := JsonCodec.evalDecimal

theorem evalLimbs_trimLimbs (base : Nat) (ls : List Nat) :
    evalLimbs base (trimLimbs ls) = evalLimbs base ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    unfold trimLimbs; dsimp only; split
    · rename_i h; simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rw [h.1] at ih; simp only [evalLimbs, h.2, ← ih, Nat.mul_zero, Nat.add_zero]
    · simp only [evalLimbs, ih]

theorem trimLimbs_no_trailing_zero (ls : List Nat) :
    (trimLimbs ls).getLast? ≠ some 0 := by
  induction ls with
  | nil => simp [trimLimbs]
  | cons x xs ih =>
    unfold trimLimbs; dsimp only; split
    · simp
    · rename_i h
      cases hrest : trimLimbs xs with
      | nil => simp only [hrest, List.isEmpty_nil, Bool.true_and, beq_iff_eq] at h; simp [h]
      | cons y ys => rw [hrest] at ih; simpa [List.getLast?_cons_cons] using ih

theorem trimLimbs_mem_subset (ls : List Nat) :
    ∀ x ∈ trimLimbs ls, x ∈ ls := by
  induction ls with
  | nil => simp [trimLimbs]
  | cons y ys ih =>
    unfold trimLimbs; dsimp only; split
    · simp
    · intro x hx
      cases List.mem_cons.mp hx with
      | inl hxy => subst hxy; exact List.mem_cons_self
      | inr hxs => exact List.mem_cons_of_mem y (ih x hxs)

theorem trimLimbs_bounded (base : Nat) (ls : List Nat) (h : ∀ x ∈ ls, x < base) :
    ∀ x ∈ trimLimbs ls, x < base :=
  fun x hx => h x (trimLimbs_mem_subset ls x hx)

theorem trimLimbs_canonical (base : Nat) (ls : List Nat) (h : ∀ x ∈ ls, x < base) :
    isCanonicalLimbs base (trimLimbs ls) = true := by
  unfold isCanonicalLimbs; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨trimLimbs_bounded base ls h, trimLimbs_no_trailing_zero ls⟩

theorem trimLimbs_of_no_trailing_zero (ls : List Nat) (h : ls.getLast? ≠ some 0) :
    trimLimbs ls = ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at h; simp [trimLimbs, h]
    | cons y ys =>
      have ih' := ih (by simpa [List.getLast?_cons_cons] using h)
      unfold trimLimbs; rw [ih']; simp

theorem trimLimbs_idempotent (ls : List Nat) :
    trimLimbs (trimLimbs ls) = trimLimbs ls :=
  trimLimbs_of_no_trailing_zero (trimLimbs ls) (trimLimbs_no_trailing_zero ls)

private theorem encodeLimbsFuel_eq_of_le (base : Nat) (hb : 2 ≤ base) :
    ∀ f1 f2 n, n ≤ f1 → n ≤ f2 → encodeLimbsFuel base f1 n = encodeLimbsFuel base f2 n := by
  intro f1; induction f1 with
  | zero => intro f2 n h1 _; have hn0 : n = 0 := by omega
            subst hn0; cases f2 <;> simp [encodeLimbsFuel]
  | succ k1 ih =>
    intro f2 n h1 h2
    by_cases hn0 : n = 0
    · subst hn0; cases f2 <;> simp [encodeLimbsFuel]
    · cases f2 with
      | zero => omega
      | succ k2 =>
        have hlt : n / base < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by omega)
        simp only [encodeLimbsFuel, hn0, ↓reduceIte]; congr 1; exact ih k2 (n / base) (by omega) (by omega)

theorem encodeLimbs_zero (base : Nat) : encodeLimbs base 0 = [] := rfl

theorem encodeLimbs_pos (base n : Nat) (hb : 2 ≤ base) (h0 : n ≠ 0) :
    encodeLimbs base n = (n % base) :: encodeLimbs base (n / base) := by
  cases n with
  | zero => exact absurd rfl h0
  | succ k =>
    have hlt : (k + 1) / base < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
    unfold encodeLimbs; simp only [encodeLimbsFuel, Nat.succ_ne_zero, ↓reduceIte]; congr 1
    exact encodeLimbsFuel_eq_of_le base hb k ((k + 1) / base) ((k + 1) / base) (by omega) (Nat.le_refl _)

theorem evalLimbs_encodeLimbs (base n : Nat) (hb : 2 ≤ base) :
    evalLimbs base (encodeLimbs base n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; rfl
    · have hlt : n / base < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      rw [encodeLimbs_pos base n hb h0]; simp only [evalLimbs, ih (n / base) hlt]
      rw [Nat.add_comm]; exact Nat.div_add_mod n base

theorem encodeLimbs_bounded (base n : Nat) (hb : 2 ≤ base) :
    ∀ x ∈ encodeLimbs base n, x < base := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [encodeLimbs_zero]
    · have hlt : n / base < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      rw [encodeLimbs_pos base n hb h0]; intro x hx
      cases List.mem_cons.mp hx with
      | inl hxm => subst hxm; exact Nat.mod_lt n (by omega)
      | inr hxr => exact ih (n / base) hlt x hxr

theorem encodeLimbs_no_trailing_zero (base n : Nat) (hb : 2 ≤ base) :
    (encodeLimbs base n).getLast? ≠ some 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [encodeLimbs_zero]
    · have hlt : n / base < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      rw [encodeLimbs_pos base n hb h0]
      cases htail : encodeLimbs base (n / base) with
      | nil =>
        have heval := evalLimbs_encodeLimbs base (n / base) hb; rw [htail] at heval; simp only [evalLimbs] at heval
        have hmod : n % base ≠ 0 := by have hdm := Nat.div_add_mod n base; rw [← heval, Nat.mul_zero, Nat.zero_add] at hdm; omega
        simp [hmod]
      | cons y ys => have ih' := ih (n / base) hlt; rw [htail] at ih'; simpa [List.getLast?_cons_cons] using ih'

theorem encodeLimbs_canonical (base n : Nat) (hb : 2 ≤ base) :
    isCanonicalLimbs base (encodeLimbs base n) = true := by
  unfold isCanonicalLimbs; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨encodeLimbs_bounded base n hb, encodeLimbs_no_trailing_zero base n hb⟩

private theorem canonical_eval_zero_iff (base : Nat) (ls : List Nat)
    (hb : 2 ≤ base) (hc : isCanonicalLimbs base ls = true) :
    evalLimbs base ls = 0 ↔ ls = [] := by
  unfold isCanonicalLimbs at hc; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  refine ⟨fun hev => ?_, fun hnil => by subst hnil; rfl⟩
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalLimbs] at hev; have hx0 : x = 0 := by omega
    have hxs0 : evalLimbs base xs = 0 := by
      rcases Nat.mul_eq_zero.mp (show base * evalLimbs base xs = 0 by omega) with _ | h2; omega; exact h2
    cases xs with
    | nil => have hne := hc.2; simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hne; exact absurd hx0 hne
    | cons y ys =>
      have : y :: ys = [] := ih ⟨fun z hz => hc.1 z (List.mem_cons_of_mem x hz), by simpa [List.getLast?_cons_cons] using hc.2⟩ hxs0
      contradiction

theorem encodeLimbs_evalLimbs (base : Nat) (ls : List Nat)
    (hb : 2 ≤ base) (hc : isCanonicalLimbs base ls = true) :
    encodeLimbs base (evalLimbs base ls) = ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    have hne : evalLimbs base (x :: xs) ≠ 0 := fun h0 => by have := (canonical_eval_zero_iff base (x :: xs) hb hc).mp h0; contradiction
    unfold isCanonicalLimbs at hc; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    have hxlt : x < base := hc.1 x List.mem_cons_self
    have hdiv : (x + base * evalLimbs base xs) / base = evalLimbs base xs := by
      rw [Nat.add_mul_div_left x (evalLimbs base xs) (by omega), Nat.div_eq_of_lt hxlt, Nat.zero_add]
    have hmod : (x + base * evalLimbs base xs) % base = x := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxlt]
    rw [encodeLimbs_pos base (evalLimbs base (x :: xs)) hb hne]; simp only [evalLimbs, hmod, hdiv]
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hc' : isCanonicalLimbs base (y :: ys) = true := by
        unfold isCanonicalLimbs; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        exact ⟨fun z hz => hc.1 z (List.mem_cons_of_mem x hz), by simpa [List.getLast?_cons_cons] using hc.2⟩
      rw [ih hc']

theorem canonical_limbs_eq_iff (base : Nat) (a b : List Nat)
    (hb : 2 ≤ base) (ha : isCanonicalLimbs base a = true) (hb' : isCanonicalLimbs base b = true) :
    a = b ↔ evalLimbs base a = evalLimbs base b :=
  ⟨fun h => h ▸ rfl, fun h => by rw [← encodeLimbs_evalLimbs base a hb ha, ← encodeLimbs_evalLimbs base b hb hb', h]⟩

private theorem evalLimbs_lt_pow (base : Nat) (ls : List Nat) (h : ∀ x ∈ ls, x < base) :
    evalLimbs base ls < base ^ ls.length := by
  induction ls with
  | nil => simp [evalLimbs]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self; have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [evalLimbs, List.length_cons, Nat.pow_succ]
    have hmul := Nat.mul_le_mul_left base hxs; rw [Nat.mul_succ, Nat.mul_comm base (base ^ xs.length)] at hmul; omega

private theorem canonical_eval_ge_pow (base : Nat) (ls : List Nat)
    (hc : isCanonicalLimbs base ls = true) (hne : ls ≠ []) :
    base ^ (ls.length - 1) ≤ evalLimbs base ls := by
  induction ls with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    unfold isCanonicalLimbs at hc; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hc
      simp only [evalLimbs, List.length_singleton, Nat.sub_self, Nat.pow_zero, Nat.mul_zero, Nat.add_zero]; omega
    | cons y ys =>
      have hc' : isCanonicalLimbs base (y :: ys) = true := by
        unfold isCanonicalLimbs; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        exact ⟨fun z hz => hc.1 z (List.mem_cons_of_mem x hz), by simpa [List.getLast?_cons_cons] using hc.2⟩
      have ih' := ih hc' (List.cons_ne_nil y ys)
      simp only [List.length_cons, Nat.add_sub_cancel] at ih' ⊢; rw [evalLimbs, Nat.pow_succ]
      have hmul := Nat.mul_le_mul_left base ih'; rw [Nat.mul_comm base (base ^ ys.length)] at hmul; omega

private theorem cmpLimbsLE_eq_compare (base : Nat) (a b : List Nat)
    (hlen : a.length = b.length)
    (ha : ∀ x ∈ a, x < base) (hb : ∀ x ∈ b, x < base) :
    cmpLimbsLE a b = compare (evalLimbs base a) (evalLimbs base b) := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hx := ha x List.mem_cons_self; have hy := hb y List.mem_cons_self
      have ih' := ih ys hlen (fun z hz => ha z (List.mem_cons_of_mem x hz)) (fun z hz => hb z (List.mem_cons_of_mem y hz))
      simp only [cmpLimbsLE, evalLimbs, ih']
      by_cases hlt : evalLimbs base xs < evalLimbs base ys
      · have h1 : compare (evalLimbs base xs) (evalLimbs base ys) = .lt := by simp [compare, compareOfLessAndEq, hlt]
        have hmul := Nat.mul_le_mul_left base hlt; rw [Nat.mul_succ] at hmul
        have hlt' : x + base * evalLimbs base xs < y + base * evalLimbs base ys := by omega
        rw [h1]; simp [compare, compareOfLessAndEq, hlt']
      · by_cases heq : evalLimbs base xs = evalLimbs base ys
        · rw [heq, show compare (evalLimbs base ys) (evalLimbs base ys) = .eq by simp [compare, compareOfLessAndEq]]
          by_cases hxy : x < y
          · simp [compare, compareOfLessAndEq, hxy, show x + base * evalLimbs base ys < y + base * evalLimbs base ys by omega]
          · by_cases hxe : x = y
            · subst hxe; simp [compare, compareOfLessAndEq]
            · simp [compare, compareOfLessAndEq, hxy, hxe, show ¬ (x + base * evalLimbs base ys < y + base * evalLimbs base ys) by omega]
        · have h1 : compare (evalLimbs base xs) (evalLimbs base ys) = .gt := by simp [compare, compareOfLessAndEq, hlt, heq]
          have hmul := Nat.mul_le_mul_left base (show evalLimbs base ys < evalLimbs base xs by omega); rw [Nat.mul_succ] at hmul
          rw [h1]; simp [compare, compareOfLessAndEq, show ¬ (x + base * evalLimbs base xs < y + base * evalLimbs base ys) by omega,
            show x + base * evalLimbs base xs ≠ y + base * evalLimbs base ys by omega]

theorem cmpLimbs_canonical_eq_compare (base : Nat) (a b : List Nat)
    (hb : 2 ≤ base) (ha : isCanonicalLimbs base a = true) (hb' : isCanonicalLimbs base b = true) :
    cmpLimbs a b = compare (evalLimbs base a) (evalLimbs base b) := by
  have ha_b : ∀ x ∈ a, x < base := by unfold isCanonicalLimbs at ha; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ha; exact ha.1
  have hb_b : ∀ x ∈ b, x < base := by unfold isCanonicalLimbs at hb'; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb'; exact hb'.1
  unfold cmpLimbs
  by_cases hlt : a.length < b.length
  · have hbne : b ≠ [] := fun h0 => by subst h0; simp at hlt
    have hev : evalLimbs base a < evalLimbs base b :=
      Nat.lt_of_lt_of_le (evalLimbs_lt_pow base a ha_b) (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (canonical_eval_ge_pow base b hb' hbne))
    rw [show compare a.length b.length = .lt by simp [compare, compareOfLessAndEq, hlt]]; simp [compare, compareOfLessAndEq, hev]
  · by_cases heq : a.length = b.length
    · rw [show compare a.length b.length = .eq by simp [compare, compareOfLessAndEq, heq]]; exact cmpLimbsLE_eq_compare base a b heq ha_b hb_b
    · have hane : a ≠ [] := fun h0 => by subst h0; simp only [List.length_nil] at hlt heq; omega
      have hev : evalLimbs base b < evalLimbs base a :=
        Nat.lt_of_lt_of_le (evalLimbs_lt_pow base b hb_b) (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (canonical_eval_ge_pow base a ha hane))
      rw [show compare a.length b.length = .gt by simp [compare, compareOfLessAndEq, hlt, heq]]
      simp [compare, compareOfLessAndEq, show ¬ (evalLimbs base a < evalLimbs base b) by omega, show evalLimbs base a ≠ evalLimbs base b by omega]

end Proofseam.KCheck.Arena
