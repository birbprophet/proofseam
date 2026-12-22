namespace Proofseam.KCheck.Arena

structure ExportState where
  namesLen : Nat
  levelsLen : Nat
  exprsLen : Nat
  usedIds : Nat
  maxIds : Nat
  deriving DecidableEq, Repr

def ExportState.init (maxIds : Nat) : ExportState :=
  { namesLen := 1, levelsLen := 1, exprsLen := 0, usedIds := 0, maxIds := maxIds }

inductive ExportRecord where
  | nameStr (id pre : Nat) (emptyPart : Bool)
  | nameNum (id pre : Nat)
  | levelSucc (id inner : Nat)
  | levelParam (id nameIdx : Nat)
  | levelMax (id lhs rhs : Nat)
  | levelIMax (id lhs rhs : Nat)
  | exprBVar (id idx : Nat)
  | exprSort (id lvl : Nat)
  | exprConst (id nameIdx : Nat) (us : List Nat)
  | exprApp (id fnIdx argIdx : Nat)
  | exprLam (id nameIdx tyIdx bodyIdx : Nat)
  | exprForall (id nameIdx tyIdx bodyIdx : Nat)
  | exprLet (id nameIdx tyIdx valIdx bodyIdx : Nat)
  | exprProj (id typeNameIdx structIdx : Nat)
  | exprMData (id innerIdx : Nat)
  deriving Repr

def recordId : ExportRecord → Nat
  | .nameStr id _ _ => id
  | .nameNum id _ => id
  | .levelSucc id _ => id
  | .levelParam id _ => id
  | .levelMax id _ _ => id
  | .levelIMax id _ _ => id
  | .exprBVar id _ => id
  | .exprSort id _ => id
  | .exprConst id _ _ => id
  | .exprApp id _ _ => id
  | .exprLam id _ _ _ => id
  | .exprForall id _ _ _ => id
  | .exprLet id _ _ _ _ => id
  | .exprProj id _ _ => id
  | .exprMData id _ => id

def expectedId (st : ExportState) : ExportRecord → Nat
  | .nameStr _ _ _ | .nameNum _ _ => st.namesLen
  | .levelSucc _ _ | .levelParam _ _ | .levelMax _ _ _ | .levelIMax _ _ _ => st.levelsLen
  | .exprBVar _ _ | .exprSort _ _ | .exprConst _ _ _ | .exprApp _ _ _
  | .exprLam _ _ _ _ | .exprForall _ _ _ _ | .exprLet _ _ _ _ _
  | .exprProj _ _ _ | .exprMData _ _ => st.exprsLen

def sameKindChildren : ExportRecord → List Nat
  | .nameStr _ pre _ => [pre]
  | .nameNum _ pre => [pre]
  | .levelSucc _ inner => [inner]
  | .levelParam _ _ => []
  | .levelMax _ lhs rhs => [lhs, rhs]
  | .levelIMax _ lhs rhs => [lhs, rhs]
  | .exprBVar _ _ => []
  | .exprSort _ _ => []
  | .exprConst _ _ _ => []
  | .exprApp _ fnIdx argIdx => [fnIdx, argIdx]
  | .exprLam _ _ tyIdx bodyIdx => [tyIdx, bodyIdx]
  | .exprForall _ _ tyIdx bodyIdx => [tyIdx, bodyIdx]
  | .exprLet _ _ tyIdx valIdx bodyIdx => [tyIdx, valIdx, bodyIdx]
  | .exprProj _ _ structIdx => [structIdx]
  | .exprMData _ innerIdx => [innerIdx]

def strictNameRefs : ExportRecord → List Nat
  | .levelParam _ nameIdx => [nameIdx]
  | .exprConst _ nameIdx _ => [nameIdx]
  | .exprProj _ typeNameIdx _ => [typeNameIdx]
  | _ => []

def prefixNameRefs : ExportRecord → List Nat
  | .nameStr _ pre _ => [pre]
  | .nameNum _ pre => [pre]
  | .exprLam _ nameIdx _ _ => [nameIdx]
  | .exprForall _ nameIdx _ _ => [nameIdx]
  | .exprLet _ nameIdx _ _ _ => [nameIdx]
  | _ => []

def levelRefs : ExportRecord → List Nat
  | .levelSucc _ inner => [inner]
  | .levelMax _ lhs rhs => [lhs, rhs]
  | .levelIMax _ lhs rhs => [lhs, rhs]
  | .exprSort _ lvl => [lvl]
  | .exprConst _ _ us => us
  | _ => []

def exprRefs : ExportRecord → List Nat
  | .exprApp _ fnIdx argIdx => [fnIdx, argIdx]
  | .exprLam _ _ tyIdx bodyIdx => [tyIdx, bodyIdx]
  | .exprForall _ _ tyIdx bodyIdx => [tyIdx, bodyIdx]
  | .exprLet _ _ tyIdx valIdx bodyIdx => [tyIdx, valIdx, bodyIdx]
  | .exprProj _ _ structIdx => [structIdx]
  | .exprMData _ innerIdx => [innerIdx]
  | _ => []

def stepExport (st : ExportState) (rec : ExportRecord) : Option ExportState :=
  if decide (st.usedIds < st.maxIds) && decide (recordId rec = expectedId st rec) then
    match rec with
    | .nameStr _ pre emptyPart =>
      if decide (pre < st.namesLen) && !emptyPart then
        some { st with namesLen := st.namesLen + 1, usedIds := st.usedIds + 1 }
      else none
    | .nameNum _ pre =>
      if decide (pre < st.namesLen) then
        some { st with namesLen := st.namesLen + 1, usedIds := st.usedIds + 1 }
      else none
    | .levelSucc _ inner =>
      if decide (inner < st.levelsLen) then
        some { st with levelsLen := st.levelsLen + 1, usedIds := st.usedIds + 1 }
      else none
    | .levelParam _ nameIdx =>
      if decide (0 < nameIdx ∧ nameIdx < st.namesLen) then
        some { st with levelsLen := st.levelsLen + 1, usedIds := st.usedIds + 1 }
      else none
    | .levelMax _ lhs rhs =>
      if decide (lhs < st.levelsLen ∧ rhs < st.levelsLen) then
        some { st with levelsLen := st.levelsLen + 1, usedIds := st.usedIds + 1 }
      else none
    | .levelIMax _ lhs rhs =>
      if decide (lhs < st.levelsLen ∧ rhs < st.levelsLen) then
        some { st with levelsLen := st.levelsLen + 1, usedIds := st.usedIds + 1 }
      else none
    | .exprBVar _ _ =>
      some { st with exprsLen := st.exprsLen + 1, usedIds := st.usedIds + 1 }
    | .exprSort _ lvl =>
      if decide (lvl < st.levelsLen) then
        some { st with exprsLen := st.exprsLen + 1, usedIds := st.usedIds + 1 }
      else none
    | .exprConst _ nameIdx us =>
      if decide (0 < nameIdx ∧ nameIdx < st.namesLen) && us.all (fun u => decide (u < st.levelsLen)) then
        some { st with exprsLen := st.exprsLen + 1, usedIds := st.usedIds + 1 }
      else none
    | .exprApp _ fnIdx argIdx =>
      if decide (fnIdx < st.exprsLen ∧ argIdx < st.exprsLen) then
        some { st with exprsLen := st.exprsLen + 1, usedIds := st.usedIds + 1 }
      else none
    | .exprLam _ nameIdx tyIdx bodyIdx =>
      if decide (nameIdx < st.namesLen ∧ tyIdx < st.exprsLen ∧ bodyIdx < st.exprsLen) then
        some { st with exprsLen := st.exprsLen + 1, usedIds := st.usedIds + 1 }
      else none
    | .exprForall _ nameIdx tyIdx bodyIdx =>
      if decide (nameIdx < st.namesLen ∧ tyIdx < st.exprsLen ∧ bodyIdx < st.exprsLen) then
        some { st with exprsLen := st.exprsLen + 1, usedIds := st.usedIds + 1 }
      else none
    | .exprLet _ nameIdx tyIdx valIdx bodyIdx =>
      if decide (nameIdx < st.namesLen ∧ tyIdx < st.exprsLen ∧ valIdx < st.exprsLen ∧ bodyIdx < st.exprsLen) then
        some { st with exprsLen := st.exprsLen + 1, usedIds := st.usedIds + 1 }
      else none
    | .exprProj _ typeNameIdx structIdx =>
      if decide (0 < typeNameIdx ∧ typeNameIdx < st.namesLen ∧ structIdx < st.exprsLen) then
        some { st with exprsLen := st.exprsLen + 1, usedIds := st.usedIds + 1 }
      else none
    | .exprMData _ innerIdx =>
      if decide (innerIdx < st.exprsLen) then
        some { st with exprsLen := st.exprsLen + 1, usedIds := st.usedIds + 1 }
      else none
  else none

def runExport (st : ExportState) : List ExportRecord → Option ExportState
  | [] => some st
  | r :: rs =>
    match stepExport st r with
    | some st' => runExport st' rs
    | none => none

theorem stepExport_strict_dag (st st' : ExportState) (rec : ExportRecord)
    (h : stepExport st rec = some st') :
    ∀ c ∈ sameKindChildren rec, c < recordId rec := by
  unfold stepExport at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hid := hcond.2
    cases rec <;> simp only [recordId, expectedId, sameKindChildren] at hid h ⊢
    all_goals
      try (
        intro c hc
        exact False.elim (List.not_mem_nil hc)
      )
      try (
        split at h
        · rename_i hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          omega
        · contradiction
      )
  · contradiction

theorem stepExport_forward_ref_rejected (st : ExportState) (rec : ExportRecord)
    (h : ∃ c ∈ sameKindChildren rec, recordId rec ≤ c) :
    stepExport st rec = none := by
  cases hstep : stepExport st rec with
  | none => rfl
  | some st' =>
    obtain ⟨c, hmem, hge⟩ := h
    have hlt := stepExport_strict_dag st st' rec hstep c hmem
    omega

theorem stepExport_self_cycle_rejected (st : ExportState) (rec : ExportRecord)
    (h : recordId rec ∈ sameKindChildren rec) :
    stepExport st rec = none :=
  stepExport_forward_ref_rejected st rec ⟨recordId rec, h, Nat.le_refl _⟩

theorem stepExport_bad_id_rejected (st : ExportState) (rec : ExportRecord)
    (h : recordId rec ≠ expectedId st rec) :
    stepExport st rec = none := by
  unfold stepExport
  have hf : decide (recordId rec = expectedId st rec) = false := decide_eq_false h
  simp [hf]

theorem stepExport_id_limit_rejected (st : ExportState) (rec : ExportRecord)
    (h : st.maxIds ≤ st.usedIds) :
    stepExport st rec = none := by
  unfold stepExport
  have hf : decide (st.usedIds < st.maxIds) = false := decide_eq_false (Nat.not_lt_of_ge h)
  simp [hf]

theorem stepExport_bounds_sound (st st' : ExportState) (rec : ExportRecord)
    (h : stepExport st rec = some st') :
    (∀ n ∈ strictNameRefs rec, 0 < n ∧ n < st.namesLen) ∧
    (∀ p ∈ prefixNameRefs rec, p < st.namesLen) ∧
    (∀ l ∈ levelRefs rec, l < st.levelsLen) ∧
    (∀ e ∈ exprRefs rec, e < st.exprsLen) ∧
    st.usedIds < st.maxIds ∧ st'.usedIds = st.usedIds + 1 := by
  unfold stepExport at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    cases rec <;> dsimp only at h
    all_goals
      simp only [strictNameRefs, prefixNameRefs, levelRefs, exprRefs]
      first
      | (cases h; exact ⟨by simp, by simp, by simp, by simp, hcond.1, rfl⟩)
      | (split at h
         · rename_i hok
           cases h
           simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
           refine ⟨?_, ?_, ?_, ?_, hcond.1, rfl⟩
           all_goals
             intro x hx
             first
             | exact False.elim (List.not_mem_nil hx)
             | exact hok.2 x hx
             | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega)
         · contradiction)
  · contradiction

theorem stepExport_monotonic (st st' : ExportState) (rec : ExportRecord)
    (h : stepExport st rec = some st') :
    st.namesLen ≤ st'.namesLen ∧
    st.levelsLen ≤ st'.levelsLen ∧
    st.exprsLen ≤ st'.exprsLen ∧
    st'.usedIds = st.usedIds + 1 ∧
    st'.maxIds = st.maxIds := by
  unfold stepExport at h
  split at h
  · cases rec <;> dsimp only at h
    all_goals
      first
      | (cases h; dsimp only; exact ⟨by omega, by omega, by omega, rfl, rfl⟩)
      | (split at h
         · cases h
           dsimp only
           exact ⟨by omega, by omega, by omega, rfl, rfl⟩
         · contradiction)
  · contradiction

theorem runExport_preserves_invariants (st st' : ExportState) (recs : List ExportRecord)
    (hn : 1 ≤ st.namesLen) (hl : 1 ≤ st.levelsLen) (hu : st.usedIds ≤ st.maxIds)
    (h : runExport st recs = some st') :
    1 ≤ st'.namesLen ∧
    1 ≤ st'.levelsLen ∧
    st'.usedIds ≤ st'.maxIds ∧
    st'.usedIds = st.usedIds + recs.length ∧
    ∀ r ∈ recs, ∀ c ∈ sameKindChildren r, c < recordId r := by
  induction recs generalizing st with
  | nil =>
    cases h
    exact ⟨hn, hl, hu, by simp, by simp⟩
  | cons r rs ih =>
    unfold runExport at h
    cases hstep : stepExport st r with
    | none =>
      rw [hstep] at h
      contradiction
    | some st1 =>
      rw [hstep] at h
      have hmono := stepExport_monotonic st st1 r hstep
      have hbd := stepExport_bounds_sound st st1 r hstep
      have hdag := stepExport_strict_dag st st1 r hstep
      have hrec := ih st1 (by omega) (by omega) (by omega) h
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro x hx
        cases List.mem_cons.mp hx with
        | inl hxr =>
          subst hxr
          exact hdag
        | inr hxrs =>
          exact hrec.2.2.2.2 x hxrs

def validPath (adj : Nat → Nat → Bool) : List Nat → Bool
  | [] => false
  | [_] => true
  | u :: v :: rest => adj u v && validPath adj (v :: rest)

theorem dag_path_strictly_decreasing (adj : Nat → Nat → Bool)
    (hdec : ∀ a b, adj a b = true → b < a) :
    ∀ (u v : Nat) (rest : List Nat) (w : Nat),
      validPath adj (u :: v :: rest) = true →
      (v :: rest).getLast? = some w →
      w < u := by
  intro u v rest
  induction rest generalizing u v with
  | nil =>
    intro w hp hlast
    simp only [validPath, Bool.and_true] at hp
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    exact hdec u v hp
  | cons x xs ih =>
    intro w hp hlast
    rw [validPath, Bool.and_eq_true] at hp
    have huv : v < u := hdec u v hp.1
    have hlast' : (x :: xs).getLast? = some w := by
      simpa [List.getLast?_cons_cons] using hlast
    have hwx : w < v := ih v x w hp.2 hlast'
    exact Nat.lt_trans hwx huv

def limbBase : Nat := 2 ^ 64

theorem limbBase_ge_two : 2 ≤ limbBase := by
  decide

def trimLimbs : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := trimLimbs xs
    if rest.isEmpty && x == 0 then [] else x :: rest

def isCanonicalLimbs (base : Nat) (ls : List Nat) : Bool :=
  ls.all (fun x => decide (x < base)) && decide (ls.getLast? ≠ some 0)

def evalLimbs (base : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + base * evalLimbs base xs

def encodeLimbsFuel (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n =>
    if n = 0 then []
    else (n % base) :: encodeLimbsFuel base fuel (n / base)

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

def isCanonicalDecimal (digits : List Nat) : Bool :=
  match digits with
  | [] => false
  | [d] => decide (d < 10)
  | d :: ds => decide (0 < d ∧ d < 10) && ds.all (fun x => decide (x < 10))

def evalDecimalAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | d :: ds => evalDecimalAux (acc * 10 + d) ds

def evalDecimal (digits : List Nat) : Nat :=
  evalDecimalAux 0 digits

theorem evalLimbs_trimLimbs (base : Nat) (ls : List Nat) :
    evalLimbs base (trimLimbs ls) = evalLimbs base ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    unfold trimLimbs
    dsimp only
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rw [h.1] at ih
      simp only [evalLimbs, h.2, ← ih, Nat.mul_zero, Nat.add_zero]
    · simp only [evalLimbs, ih]

theorem trimLimbs_no_trailing_zero (ls : List Nat) :
    (trimLimbs ls).getLast? ≠ some 0 := by
  induction ls with
  | nil => simp [trimLimbs]
  | cons x xs ih =>
    unfold trimLimbs
    dsimp only
    split
    · simp
    · rename_i h
      cases hrest : trimLimbs xs with
      | nil =>
        simp only [hrest, List.isEmpty_nil, Bool.true_and, beq_iff_eq] at h
        simp [h]
      | cons y ys =>
        rw [hrest] at ih
        simpa [List.getLast?_cons_cons] using ih

theorem trimLimbs_mem_subset (ls : List Nat) :
    ∀ x ∈ trimLimbs ls, x ∈ ls := by
  induction ls with
  | nil => simp [trimLimbs]
  | cons y ys ih =>
    unfold trimLimbs
    dsimp only
    split
    · simp
    · intro x hx
      cases List.mem_cons.mp hx with
      | inl hxy =>
        subst hxy
        exact List.mem_cons_self
      | inr hxs => exact List.mem_cons_of_mem y (ih x hxs)

theorem trimLimbs_bounded (base : Nat) (ls : List Nat) (h : ∀ x ∈ ls, x < base) :
    ∀ x ∈ trimLimbs ls, x < base := by
  intro x hx
  exact h x (trimLimbs_mem_subset ls x hx)

theorem trimLimbs_canonical (base : Nat) (ls : List Nat) (h : ∀ x ∈ ls, x < base) :
    isCanonicalLimbs base (trimLimbs ls) = true := by
  unfold isCanonicalLimbs
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨trimLimbs_bounded base ls h, trimLimbs_no_trailing_zero ls⟩

theorem trimLimbs_of_no_trailing_zero (ls : List Nat) (h : ls.getLast? ≠ some 0) :
    trimLimbs ls = ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at h
      simp [trimLimbs, h]
    | cons y ys =>
      have h' : (y :: ys).getLast? ≠ some 0 := by
        simpa [List.getLast?_cons_cons] using h
      have ih' := ih h'
      unfold trimLimbs
      rw [ih']
      simp

theorem trimLimbs_idempotent (ls : List Nat) :
    trimLimbs (trimLimbs ls) = trimLimbs ls :=
  trimLimbs_of_no_trailing_zero (trimLimbs ls) (trimLimbs_no_trailing_zero ls)

private theorem encodeLimbsFuel_eq_of_le (base : Nat) (hb : 2 ≤ base) :
    ∀ f1 f2 n, n ≤ f1 → n ≤ f2 → encodeLimbsFuel base f1 n = encodeLimbsFuel base f2 n := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n h1 _
    have hn0 : n = 0 := by omega
    subst hn0
    cases f2 <;> simp [encodeLimbsFuel]
  | succ k1 ih =>
    intro f2 n h1 h2
    by_cases hn0 : n = 0
    · subst hn0
      cases f2 <;> simp [encodeLimbsFuel]
    · cases f2 with
      | zero => omega
      | succ k2 =>
        have hlt : n / base < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by omega)
        simp only [encodeLimbsFuel, hn0, ↓reduceIte]
        congr 1
        exact ih k2 (n / base) (by omega) (by omega)

theorem encodeLimbs_zero (base : Nat) : encodeLimbs base 0 = [] :=
  rfl

theorem encodeLimbs_pos (base n : Nat) (hb : 2 ≤ base) (h0 : n ≠ 0) :
    encodeLimbs base n = (n % base) :: encodeLimbs base (n / base) := by
  cases n with
  | zero => exact absurd rfl h0
  | succ k =>
    have hlt : (k + 1) / base < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
    unfold encodeLimbs
    simp only [encodeLimbsFuel, Nat.succ_ne_zero, ↓reduceIte]
    congr 1
    exact encodeLimbsFuel_eq_of_le base hb k ((k + 1) / base) ((k + 1) / base) (by omega) (Nat.le_refl _)

theorem evalLimbs_encodeLimbs (base n : Nat) (hb : 2 ≤ base) :
    evalLimbs base (encodeLimbs base n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      rfl
    · have hlt : n / base < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      rw [encodeLimbs_pos base n hb h0]
      simp only [evalLimbs, ih (n / base) hlt]
      rw [Nat.add_comm]
      exact Nat.div_add_mod n base

theorem encodeLimbs_bounded (base n : Nat) (hb : 2 ≤ base) :
    ∀ x ∈ encodeLimbs base n, x < base := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [encodeLimbs_zero]
    · have hlt : n / base < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      rw [encodeLimbs_pos base n hb h0]
      intro x hx
      cases List.mem_cons.mp hx with
      | inl hxm =>
        subst hxm
        exact Nat.mod_lt n (by omega)
      | inr hxr =>
        exact ih (n / base) hlt x hxr

theorem encodeLimbs_no_trailing_zero (base n : Nat) (hb : 2 ≤ base) :
    (encodeLimbs base n).getLast? ≠ some 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [encodeLimbs_zero]
    · have hlt : n / base < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      rw [encodeLimbs_pos base n hb h0]
      cases htail : encodeLimbs base (n / base) with
      | nil =>
        have heval := evalLimbs_encodeLimbs base (n / base) hb
        rw [htail] at heval
        simp only [evalLimbs] at heval
        have hq0 : n / base = 0 := heval.symm
        have hmod : n % base ≠ 0 := by
          have hdm := Nat.div_add_mod n base
          rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
          omega
        simp [hmod]
      | cons y ys =>
        have ih' := ih (n / base) hlt
        rw [htail] at ih'
        simpa [List.getLast?_cons_cons] using ih'

theorem encodeLimbs_canonical (base n : Nat) (hb : 2 ≤ base) :
    isCanonicalLimbs base (encodeLimbs base n) = true := by
  unfold isCanonicalLimbs
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨encodeLimbs_bounded base n hb, encodeLimbs_no_trailing_zero base n hb⟩

private theorem canonical_eval_zero_iff (base : Nat) (ls : List Nat)
    (hb : 2 ≤ base) (hc : isCanonicalLimbs base ls = true) :
    evalLimbs base ls = 0 ↔ ls = [] := by
  unfold isCanonicalLimbs at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  constructor
  · intro hev
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      simp only [evalLimbs] at hev
      have hx0 : x = 0 := by omega
      have hxs0 : evalLimbs base xs = 0 := by
        have hmul : base * evalLimbs base xs = 0 := by omega
        rcases Nat.mul_eq_zero.mp hmul with h1 | h2
        · omega
        · exact h2
      cases xs with
      | nil =>
        have hne := hc.2
        simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hne
        exact absurd hx0 hne
      | cons y ys =>
        have hxs_nil : y :: ys = [] := ih (by
          refine ⟨fun z hz => hc.1 z (List.mem_cons_of_mem x hz), ?_⟩
          simpa [List.getLast?_cons_cons] using hc.2) hxs0
        contradiction
  · intro hnil
    subst hnil
    rfl

theorem encodeLimbs_evalLimbs (base : Nat) (ls : List Nat)
    (hb : 2 ≤ base) (hc : isCanonicalLimbs base ls = true) :
    encodeLimbs base (evalLimbs base ls) = ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    have hne : evalLimbs base (x :: xs) ≠ 0 := by
      intro h0
      have hnil := (canonical_eval_zero_iff base (x :: xs) hb hc).mp h0
      contradiction
    unfold isCanonicalLimbs at hc
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    have hxlt : x < base := hc.1 x List.mem_cons_self
    have hdiv : (x + base * evalLimbs base xs) / base = evalLimbs base xs := by
      rw [Nat.add_mul_div_left x (evalLimbs base xs) (by omega), Nat.div_eq_of_lt hxlt, Nat.zero_add]
    have hmod : (x + base * evalLimbs base xs) % base = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxlt]
    rw [encodeLimbs_pos base (evalLimbs base (x :: xs)) hb hne]
    simp only [evalLimbs, hmod, hdiv]
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hc' : isCanonicalLimbs base (y :: ys) = true := by
        unfold isCanonicalLimbs
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        refine ⟨fun z hz => hc.1 z (List.mem_cons_of_mem x hz), ?_⟩
        simpa [List.getLast?_cons_cons] using hc.2
      rw [ih hc']

theorem canonical_limbs_eq_iff (base : Nat) (a b : List Nat)
    (hb : 2 ≤ base) (ha : isCanonicalLimbs base a = true) (hb' : isCanonicalLimbs base b = true) :
    a = b ↔ evalLimbs base a = evalLimbs base b := by
  constructor
  · intro h
    rw [h]
  · intro h
    have h1 := encodeLimbs_evalLimbs base a hb ha
    have h2 := encodeLimbs_evalLimbs base b hb hb'
    rw [← h1, ← h2, h]

private theorem evalLimbs_lt_pow (base : Nat) (ls : List Nat) (h : ∀ x ∈ ls, x < base) :
    evalLimbs base ls < base ^ ls.length := by
  induction ls with
  | nil => simp [evalLimbs]
  | cons x xs ih =>
    have hx : x < base := h x List.mem_cons_self
    have hxs : evalLimbs base xs < base ^ xs.length :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [evalLimbs, List.length_cons, Nat.pow_succ]
    have hmul : base * (evalLimbs base xs + 1) ≤ base * base ^ xs.length :=
      Nat.mul_le_mul_left base hxs
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm base (base ^ xs.length)] at hmul
    omega

private theorem canonical_eval_ge_pow (base : Nat) (ls : List Nat)
    (hc : isCanonicalLimbs base ls = true) (hne : ls ≠ []) :
    base ^ (ls.length - 1) ≤ evalLimbs base ls := by
  induction ls with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    unfold isCanonicalLimbs at hc
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hc
      simp only [evalLimbs, List.length_singleton, Nat.sub_self, Nat.pow_zero, Nat.mul_zero, Nat.add_zero]
      omega
    | cons y ys =>
      have hc' : isCanonicalLimbs base (y :: ys) = true := by
        unfold isCanonicalLimbs
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        refine ⟨fun z hz => hc.1 z (List.mem_cons_of_mem x hz), ?_⟩
        simpa [List.getLast?_cons_cons] using hc.2
      have ih' := ih hc' (List.cons_ne_nil y ys)
      simp only [List.length_cons, Nat.add_sub_cancel] at ih' ⊢
      rw [evalLimbs, Nat.pow_succ]
      have hmul : base * base ^ ys.length ≤ base * evalLimbs base (y :: ys) :=
        Nat.mul_le_mul_left base ih'
      rw [Nat.mul_comm base (base ^ ys.length)] at hmul
      omega

private theorem cmpLimbsLE_eq_compare (base : Nat) (a b : List Nat)
    (hlen : a.length = b.length)
    (ha : ∀ x ∈ a, x < base) (hb : ∀ x ∈ b, x < base) :
    cmpLimbsLE a b = compare (evalLimbs base a) (evalLimbs base b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hx : x < base := ha x List.mem_cons_self
      have hy : y < base := hb y List.mem_cons_self
      have ih' := ih ys hlen
        (fun z hz => ha z (List.mem_cons_of_mem x hz))
        (fun z hz => hb z (List.mem_cons_of_mem y hz))
      simp only [cmpLimbsLE, evalLimbs, ih']
      by_cases hlt : evalLimbs base xs < evalLimbs base ys
      · have h1 : compare (evalLimbs base xs) (evalLimbs base ys) = .lt := by
          simp [compare, compareOfLessAndEq, hlt]
        have hmul : base * (evalLimbs base xs + 1) ≤ base * evalLimbs base ys :=
          Nat.mul_le_mul_left base hlt
        rw [Nat.mul_add, Nat.mul_one] at hmul
        have hlt' : x + base * evalLimbs base xs < y + base * evalLimbs base ys := by omega
        rw [h1]
        simp [compare, compareOfLessAndEq, hlt']
      · by_cases heq : evalLimbs base xs = evalLimbs base ys
        · rw [heq]
          have h1 : compare (evalLimbs base ys) (evalLimbs base ys) = .eq := by
            simp [compare, compareOfLessAndEq]
          rw [h1]
          by_cases hxy : x < y
          · have hxy' : x + base * evalLimbs base ys < y + base * evalLimbs base ys := by omega
            simp [compare, compareOfLessAndEq, hxy, hxy']
          · by_cases hxe : x = y
            · subst hxe
              simp [compare, compareOfLessAndEq]
            · have hnot : ¬ (x + base * evalLimbs base ys < y + base * evalLimbs base ys) := by omega
              simp [compare, compareOfLessAndEq, hxy, hxe, hnot]
        · have hgt : evalLimbs base ys < evalLimbs base xs := by omega
          have h1 : compare (evalLimbs base xs) (evalLimbs base ys) = .gt := by
            simp [compare, compareOfLessAndEq, hlt, heq]
          have hmul : base * (evalLimbs base ys + 1) ≤ base * evalLimbs base xs :=
            Nat.mul_le_mul_left base hgt
          rw [Nat.mul_add, Nat.mul_one] at hmul
          have hnot : ¬ (x + base * evalLimbs base xs < y + base * evalLimbs base ys) := by omega
          have hne : x + base * evalLimbs base xs ≠ y + base * evalLimbs base ys := by omega
          rw [h1]
          simp [compare, compareOfLessAndEq, hnot, hne]

theorem cmpLimbs_canonical_eq_compare (base : Nat) (a b : List Nat)
    (hb : 2 ≤ base) (ha : isCanonicalLimbs base a = true) (hb' : isCanonicalLimbs base b = true) :
    cmpLimbs a b = compare (evalLimbs base a) (evalLimbs base b) := by
  have ha_b : ∀ x ∈ a, x < base := by
    unfold isCanonicalLimbs at ha
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ha
    exact ha.1
  have hb_b : ∀ x ∈ b, x < base := by
    unfold isCanonicalLimbs at hb'
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb'
    exact hb'.1
  unfold cmpLimbs
  by_cases hlt : a.length < b.length
  · have hcmp : compare a.length b.length = .lt := by
      simp [compare, compareOfLessAndEq, hlt]
    have hbne : b ≠ [] := by
      intro h0
      subst h0
      simp at hlt
    have h1 := evalLimbs_lt_pow base a ha_b
    have h2 := canonical_eval_ge_pow base b hb' hbne
    have hpow : base ^ a.length ≤ base ^ (b.length - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hev : evalLimbs base a < evalLimbs base b := Nat.lt_of_lt_of_le h1 (Nat.le_trans hpow h2)
    rw [hcmp]
    simp [compare, compareOfLessAndEq, hev]
  · by_cases heq : a.length = b.length
    · have hcmp : compare a.length b.length = .eq := by
        simp [compare, compareOfLessAndEq, heq]
      rw [hcmp]
      exact cmpLimbsLE_eq_compare base a b heq ha_b hb_b
    · have hgt : b.length < a.length := by omega
      have hcmp : compare a.length b.length = .gt := by
        simp [compare, compareOfLessAndEq, hlt, heq]
      have hane : a ≠ [] := by
        intro h0
        subst h0
        simp at hgt
      have h1 := evalLimbs_lt_pow base b hb_b
      have h2 := canonical_eval_ge_pow base a ha hane
      have hpow : base ^ b.length ≤ base ^ (a.length - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hev : evalLimbs base b < evalLimbs base a := Nat.lt_of_lt_of_le h1 (Nat.le_trans hpow h2)
      have hnotlt : ¬ (evalLimbs base a < evalLimbs base b) := by omega
      have hne : evalLimbs base a ≠ evalLimbs base b := by omega
      rw [hcmp]
      simp [compare, compareOfLessAndEq, hnotlt, hne]

private theorem evalLimbs_addCarryList (base : Nat) (xs : List Nat) (carry : Nat) (hb : 2 ≤ base) :
    evalLimbs base (addCarryList base carry xs) = evalLimbs base xs + carry := by
  induction xs generalizing carry with
  | nil =>
    simp only [addCarryList, evalLimbs, Nat.zero_add]
    exact evalLimbs_encodeLimbs base carry hb
  | cons x xs ih =>
    simp only [addCarryList, evalLimbs]
    rw [ih ((x + carry) / base)]
    simp only [Nat.mul_add]
    have hdm := Nat.div_add_mod (x + carry) base
    omega

private theorem addCarryList_bounded (base : Nat) (xs : List Nat) (carry : Nat) (hb : 2 ≤ base) :
    ∀ z ∈ addCarryList base carry xs, z < base := by
  induction xs generalizing carry with
  | nil =>
    simpa only [addCarryList] using encodeLimbs_bounded base carry hb
  | cons x xs ih =>
    intro z hz
    simp only [addCarryList, List.mem_cons] at hz
    cases hz with
    | inl heq =>
      subst heq
      exact Nat.mod_lt _ (by omega)
    | inr htail =>
      exact ih ((x + carry) / base) z htail

theorem evalLimbs_addLimbsCarry (base : Nat) (a b : List Nat) (carry : Nat) (hb : 2 ≤ base) :
    evalLimbs base (addLimbsCarry base a b carry) = evalLimbs base a + evalLimbs base b + carry := by
  induction a generalizing b carry with
  | nil =>
    simp only [addLimbsCarry, evalLimbs, Nat.zero_add]
    exact evalLimbs_addCarryList base b carry hb
  | cons x xs iha =>
    cases b with
    | nil =>
      simp only [addLimbsCarry, evalLimbs, Nat.add_zero]
      simpa only [evalLimbs] using evalLimbs_addCarryList base (x :: xs) carry hb
    | cons y ys =>
      simp only [addLimbsCarry, evalLimbs]
      rw [iha ys ((x + y + carry) / base)]
      simp only [Nat.mul_add]
      have hdm := Nat.div_add_mod (x + y + carry) base
      omega

theorem addLimbsCarry_bounded (base : Nat) (a b : List Nat) (carry : Nat) (hb : 2 ≤ base) :
    ∀ x ∈ addLimbsCarry base a b carry, x < base := by
  induction a generalizing b carry with
  | nil =>
    simpa only [addLimbsCarry] using addCarryList_bounded base b carry hb
  | cons x xs iha =>
    cases b with
    | nil =>
      simpa only [addLimbsCarry] using addCarryList_bounded base (x :: xs) carry hb
    | cons y ys =>
      intro z hz
      simp only [addLimbsCarry, List.mem_cons] at hz
      cases hz with
      | inl heq =>
        subst heq
        exact Nat.mod_lt _ (by omega)
      | inr htail =>
        exact iha ys ((x + y + carry) / base) z htail

theorem addLimbs_sound (base : Nat) (a b : List Nat) (hb : 2 ≤ base) :
    evalLimbs base (addLimbs base a b) = evalLimbs base a + evalLimbs base b ∧
    isCanonicalLimbs base (addLimbs base a b) = true := by
  unfold addLimbs
  refine ⟨?_, ?_⟩
  · rw [evalLimbs_trimLimbs, evalLimbs_addLimbsCarry base a b 0 hb, Nat.add_zero]
  · exact trimLimbs_canonical base (addLimbsCarry base a b 0) (addLimbsCarry_bounded base a b 0 hb)

theorem isCanonicalDecimal_single (d : Nat) (h : d < 10) :
    isCanonicalDecimal [d] = true := by
  simp [isCanonicalDecimal, h]

theorem isCanonicalDecimal_leading_zero (d : Nat) (ds : List Nat) :
    isCanonicalDecimal (0 :: d :: ds) = false := by
  simp [isCanonicalDecimal]

theorem isCanonicalDecimal_nonempty (digits : List Nat)
    (h : isCanonicalDecimal digits = true) :
    digits ≠ [] ∧ ∀ d ∈ digits, d < 10 := by
  cases digits with
  | nil => simp [isCanonicalDecimal] at h
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [isCanonicalDecimal, decide_eq_true_eq] at h
      exact ⟨List.cons_ne_nil _ _, fun d hd => by
        simp only [List.mem_singleton] at hd
        omega⟩
    | cons y ys =>
      simp only [isCanonicalDecimal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      refine ⟨List.cons_ne_nil _ _, fun d hd => ?_⟩
      cases List.mem_cons.mp hd with
      | inl hdx => omega
      | inr hdt => exact h.2 d hdt

inductive ArenaNode where
  | bvar (idx : Nat)
  | app (fnIdx argIdx : Nat)
  | lam (tyIdx bodyIdx : Nat)
  | forallE (tyIdx bodyIdx : Nat)
  | letE (tyIdx valIdx bodyIdx : Nat)
  deriving DecidableEq, Repr

def nodeChildren : ArenaNode → List Nat
  | .bvar _ => []
  | .app f a => [f, a]
  | .lam t b => [t, b]
  | .forallE t b => [t, b]
  | .letE t v b => [t, v, b]

def childrenLt (limit : Nat) (node : ArenaNode) : Bool :=
  (nodeChildren node).all (fun c => decide (c < limit))

structure DualArena where
  exportNodes : List ArenaNode
  sessionNodes : List ArenaNode
  exportCap : Nat
  sessionCap : Nat
  deriving DecidableEq, Repr

def DualArena.empty (exportCap sessionCap : Nat) : DualArena :=
  { exportNodes := [], sessionNodes := [], exportCap := exportCap, sessionCap := sessionCap }

def DualArena.allNodes (a : DualArena) : List ArenaNode :=
  a.exportNodes ++ a.sessionNodes

def DualArena.getNode (a : DualArena) (id : Nat) : Option ArenaNode :=
  (a.allNodes)[id]?

def DualArena.WellFormed (a : DualArena) : Prop :=
  a.exportNodes.length ≤ a.exportCap ∧
  a.sessionNodes.length ≤ a.sessionCap ∧
  (∀ i node, a.exportNodes[i]? = some node → ∀ c ∈ nodeChildren node, c < i) ∧
  (∀ j node, a.sessionNodes[j]? = some node → ∀ c ∈ nodeChildren node, c < a.exportNodes.length + j)

def findIndexAux {α : Type} [BEq α] (target : α) (idx : Nat) : List α → Option Nat
  | [] => none
  | x :: xs => if x == target then some idx else findIndexAux target (idx + 1) xs

def findIndex? {α : Type} [BEq α] (xs : List α) (target : α) : Option Nat :=
  findIndexAux target 0 xs

private theorem findIndexAux_spec {α : Type} [DecidableEq α] (target : α) (offset : Nat)
    (xs : List α) (idx : Nat) (h : findIndexAux target offset xs = some idx) :
    offset ≤ idx ∧ xs[idx - offset]? = some target := by
  induction xs generalizing offset with
  | nil =>
    simp [findIndexAux] at h
  | cons x xs ih =>
    unfold findIndexAux at h
    split at h
    · rename_i heq
      cases h
      simp only [beq_iff_eq] at heq
      subst heq
      exact ⟨Nat.le_refl _, by simp⟩
    · have ih' := ih (offset + 1) h
      have hgt : offset < idx := by omega
      have hsub : idx - offset = (idx - (offset + 1)) + 1 := by omega
      refine ⟨by omega, ?_⟩
      rw [hsub, List.getElem?_cons_succ]
      exact ih'.2

theorem findIndex?_spec {α : Type} [DecidableEq α] (xs : List α) (target : α) (idx : Nat)
    (h : findIndex? xs target = some idx) :
    xs[idx]? = some target := by
  have h1 := findIndexAux_spec target 0 xs idx h
  simpa using h1.2

def insertExport (a : DualArena) (node : ArenaNode) : Option (DualArena × Nat) :=
  if !a.sessionNodes.isEmpty then none
  else if !childrenLt a.exportNodes.length node then none
  else
    match findIndex? a.exportNodes node with
    | some idx => some (a, idx)
    | none =>
      if a.exportNodes.length < a.exportCap then
        some ({ a with exportNodes := a.exportNodes ++ [node] }, a.exportNodes.length)
      else none

def insertSession (a : DualArena) (node : ArenaNode) : Option (DualArena × Nat) :=
  let total := a.exportNodes.length + a.sessionNodes.length
  if !childrenLt total node then none
  else
    match findIndex? a.exportNodes node with
    | some idx => some (a, idx)
    | none =>
      match findIndex? a.sessionNodes node with
      | some j => some (a, a.exportNodes.length + j)
      | none =>
        if a.sessionNodes.length < a.sessionCap then
          some ({ a with sessionNodes := a.sessionNodes ++ [node] }, total)
        else none

def tryInsertExport (a : DualArena) (node : ArenaNode) : DualArena × Option Nat :=
  match insertExport a node with
  | some (a', id) => (a', some id)
  | none => (a, none)

def tryInsertSession (a : DualArena) (node : ArenaNode) : DualArena × Option Nat :=
  match insertSession a node with
  | some (a', id) => (a', some id)
  | none => (a, none)

def rollbackSession (a : DualArena) (mark : Nat) : Option DualArena :=
  if decide (a.exportNodes.length ≤ mark ∧ mark ≤ a.exportNodes.length + a.sessionNodes.length) then
    some { a with sessionNodes := a.sessionNodes.take (mark - a.exportNodes.length) }
  else none

def evictSession (a : DualArena) : DualArena :=
  { a with sessionNodes := [] }

def evictCacheAbove (limit : Nat) (cache : List (Option Nat)) : List (Option Nat) :=
  (cache.take limit).map fun entry =>
    match entry with
    | some target => if target < limit then some target else none
    | none => none

theorem DualArena.empty_wf (ec sc : Nat) : (DualArena.empty ec sc).WellFormed := by
  refine ⟨Nat.zero_le ec, Nat.zero_le sc, ?_, ?_⟩ <;> simp [DualArena.empty]

theorem insertExport_failed_unchanged (a : DualArena) (node : ArenaNode)
    (h : insertExport a node = none) :
    tryInsertExport a node = (a, none) := by
  simp [tryInsertExport, h]

theorem insertSession_failed_unchanged (a : DualArena) (node : ArenaNode)
    (h : insertSession a node = none) :
    tryInsertSession a node = (a, none) := by
  simp [tryInsertSession, h]

theorem insertExport_preserves_wf (a a' : DualArena) (node : ArenaNode) (id : Nat)
    (hwf : a.WellFormed) (h : insertExport a node = some (a', id)) :
    a'.WellFormed ∧
    a'.getNode id = some node ∧
    a'.sessionNodes = [] ∧
    a'.exportCap = a.exportCap ∧
    a'.sessionCap = a.sessionCap ∧
    ∀ k < a.exportNodes.length, a'.getNode k = a.getNode k := by
  unfold insertExport at h
  cases hses : a.sessionNodes.isEmpty with
  | false => simp [hses] at h
  | true =>
    have hsnil : a.sessionNodes = [] := List.isEmpty_iff.mp hses
    cases hch : childrenLt a.exportNodes.length node with
    | false => simp [hses, hch] at h
    | true =>
      simp only [hses, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hch] at h
      cases hfind : findIndex? a.exportNodes node with
      | some found =>
        have hget : a.exportNodes[found]? = some node := findIndex?_spec a.exportNodes node found hfind
        simp only [hfind] at h
        cases h
        refine ⟨hwf, ?_, hsnil, rfl, rfl, fun _ _ => rfl⟩
        simp [DualArena.getNode, DualArena.allNodes, hsnil, hget]
      | none =>
        simp only [hfind] at h
        split at h
        · rename_i hcap
          cases h
          have hch_prop : ∀ c ∈ nodeChildren node, c < a.exportNodes.length := by
            unfold childrenLt at hch
            simpa only [List.all_eq_true, decide_eq_true_eq] using hch
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, hsnil, rfl, rfl, ?_⟩
          · simp only [List.length_append, List.length_singleton]
            omega
          · exact hwf.2.1
          · intro i nd hi
            by_cases hlt : i < a.exportNodes.length
            · rw [List.getElem?_append_left hlt] at hi
              exact hwf.2.2.1 i nd hi
            · have hge := Nat.le_of_not_lt hlt
              rw [List.getElem?_append_right hge] at hi
              have hi_eq : i = a.exportNodes.length := by
                cases hdiff : i - a.exportNodes.length with
                | zero => omega
                | succ d =>
                  rw [hdiff] at hi
                  simp at hi
              subst hi_eq
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi
              exact hch_prop
          · intro j nd hj
            rw [hsnil] at hj
            simp at hj
          · simp [DualArena.getNode, DualArena.allNodes, hsnil]
          · intro k hk
            simp only [DualArena.getNode, DualArena.allNodes, hsnil, List.append_nil]
            exact List.getElem?_append_left hk
        · contradiction

theorem insertSession_preserves_wf (a a' : DualArena) (node : ArenaNode) (id : Nat)
    (hwf : a.WellFormed) (h : insertSession a node = some (a', id)) :
    a'.WellFormed ∧
    a'.getNode id = some node ∧
    a'.exportNodes = a.exportNodes ∧
    a'.exportCap = a.exportCap ∧
    a'.sessionCap = a.sessionCap ∧
    ∀ k < a.exportNodes.length + a.sessionNodes.length, a'.getNode k = a.getNode k := by
  unfold insertSession at h
  dsimp only at h
  cases hch : childrenLt (a.exportNodes.length + a.sessionNodes.length) node with
  | false => simp [hch] at h
  | true =>
    simp only [hch, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hf1 : findIndex? a.exportNodes node with
    | some found =>
      have hget : a.exportNodes[found]? = some node := findIndex?_spec a.exportNodes node found hf1
      have hlt : found < a.exportNodes.length := by
        cases Nat.lt_or_ge found a.exportNodes.length with
        | inl hlt => exact hlt
        | inr hge =>
          rw [List.getElem?_eq_none hge] at hget
          contradiction
      simp only [hf1] at h
      cases h
      refine ⟨hwf, ?_, rfl, rfl, rfl, fun _ _ => rfl⟩
      rw [DualArena.getNode, DualArena.allNodes, List.getElem?_append_left hlt, hget]
    | none =>
      simp only [hf1] at h
      cases hf2 : findIndex? a.sessionNodes node with
      | some j =>
        have hget : a.sessionNodes[j]? = some node := findIndex?_spec a.sessionNodes node j hf2
        simp only [hf2] at h
        cases h
        refine ⟨hwf, ?_, rfl, rfl, rfl, fun _ _ => rfl⟩
        rw [DualArena.getNode, DualArena.allNodes,
          List.getElem?_append_right (Nat.le_add_right a.exportNodes.length j),
          Nat.add_sub_cancel_left, hget]
      | none =>
        simp only [hf2] at h
        split at h
        · rename_i hcap
          cases h
          have hch_prop : ∀ c ∈ nodeChildren node, c < a.exportNodes.length + a.sessionNodes.length := by
            unfold childrenLt at hch
            simpa only [List.all_eq_true, decide_eq_true_eq] using hch
          refine ⟨⟨hwf.1, ?_, hwf.2.2.1, ?_⟩, ?_, rfl, rfl, rfl, ?_⟩
          · simp only [List.length_append, List.length_singleton]
            omega
          · intro j nd hj
            by_cases hlt : j < a.sessionNodes.length
            · rw [List.getElem?_append_left hlt] at hj
              exact hwf.2.2.2 j nd hj
            · have hge := Nat.le_of_not_lt hlt
              rw [List.getElem?_append_right hge] at hj
              have hj_eq : j = a.sessionNodes.length := by
                cases hdiff : j - a.sessionNodes.length with
                | zero => omega
                | succ d =>
                  rw [hdiff] at hj
                  simp at hj
              subst hj_eq
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hj
              subst hj
              exact hch_prop
          · rw [DualArena.getNode, DualArena.allNodes,
              List.getElem?_append_right (Nat.le_add_right a.exportNodes.length a.sessionNodes.length),
              Nat.add_sub_cancel_left, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            rfl
          · intro k hk
            simp only [DualArena.getNode, DualArena.allNodes]
            by_cases hke : k < a.exportNodes.length
            · rw [List.getElem?_append_left hke, List.getElem?_append_left hke]
            · have hge := Nat.le_of_not_lt hke
              rw [List.getElem?_append_right hge, List.getElem?_append_right hge]
              exact List.getElem?_append_left (by omega)
        · contradiction

theorem insertSession_export_cap_independent (a : DualArena) (node : ArenaNode)
    (hexp : a.exportNodes.length = a.exportCap)
    (hses : a.sessionNodes.length < a.sessionCap)
    (hch : childrenLt (a.exportNodes.length + a.sessionNodes.length) node = true)
    (hf1 : findIndex? a.exportNodes node = none)
    (hf2 : findIndex? a.sessionNodes node = none) :
    insertSession a node =
      some ({ a with sessionNodes := a.sessionNodes ++ [node] },
            a.exportNodes.length + a.sessionNodes.length) := by
  have _ := hexp
  simp [insertSession, hch, hf1, hf2, hses]

theorem insertSession_cap_enforced (a : DualArena) (node : ArenaNode)
    (hcap : a.sessionCap ≤ a.sessionNodes.length)
    (hf1 : findIndex? a.exportNodes node = none)
    (hf2 : findIndex? a.sessionNodes node = none) :
    insertSession a node = none := by
  unfold insertSession
  dsimp only
  cases hch : childrenLt (a.exportNodes.length + a.sessionNodes.length) node with
  | false => simp
  | true =>
    have hnotlt : ¬ (a.sessionNodes.length < a.sessionCap) := Nat.not_lt_of_ge hcap
    simp [hf1, hf2, hnotlt]

theorem rollbackSession_preserves_export_ids (a a' : DualArena) (mark : Nat)
    (h : rollbackSession a mark = some a') :
    a'.exportNodes = a.exportNodes ∧
    a'.exportCap = a.exportCap ∧
    a'.sessionCap = a.sessionCap ∧
    (∀ id < a.exportNodes.length, a'.getNode id = a.getNode id) ∧
    (∀ id, mark ≤ id → a'.getNode id = none) := by
  unfold rollbackSession at h
  split at h
  · rename_i hcond
    cases h
    simp only [decide_eq_true_eq] at hcond
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro id hid
      simp only [DualArena.getNode, DualArena.allNodes, List.getElem?_append_left hid]
    · intro id hid
      simp only [DualArena.getNode, DualArena.allNodes]
      apply List.getElem?_eq_none
      simp only [List.length_append, List.length_take]
      omega
  · contradiction

theorem rollbackSession_preserves_wf (a a' : DualArena) (mark : Nat)
    (hwf : a.WellFormed) (h : rollbackSession a mark = some a') :
    a'.WellFormed := by
  unfold rollbackSession at h
  split at h
  · rename_i hcond
    cases h
    simp only [decide_eq_true_eq] at hcond
    refine ⟨hwf.1, ?_, hwf.2.2.1, ?_⟩
    · simp only [List.length_take]
      exact Nat.le_trans (Nat.min_le_right _ _) hwf.2.1
    · intro j node hj
      by_cases hlt : j < mark - a.exportNodes.length
      · rw [List.getElem?_take_of_lt hlt] at hj
        exact hwf.2.2.2 j node hj
      · have hnone : (a.sessionNodes.take (mark - a.exportNodes.length))[j]? = none := by
          apply List.getElem?_eq_none
          simp only [List.length_take]
          omega
        rw [hnone] at hj
        contradiction
  · contradiction

theorem rollbackSession_below_export_rejected (a : DualArena) (mark : Nat)
    (h : mark < a.exportNodes.length) :
    rollbackSession a mark = none := by
  unfold rollbackSession
  have hf : decide (a.exportNodes.length ≤ mark ∧ mark ≤ a.exportNodes.length + a.sessionNodes.length) = false := by
    apply decide_eq_false
    omega
  simp [hf]

theorem evictSession_eq_rollback (a : DualArena) :
    rollbackSession a a.exportNodes.length = some (evictSession a) := by
  unfold rollbackSession evictSession
  simp

def runSessionInserts (a : DualArena) : List ArenaNode → DualArena
  | [] => a
  | n :: ns => runSessionInserts (tryInsertSession a n).1 ns

theorem runSessionInserts_preserves_export (a : DualArena) (ns : List ArenaNode) :
    (runSessionInserts a ns).exportNodes = a.exportNodes ∧
    (runSessionInserts a ns).exportCap = a.exportCap ∧
    (runSessionInserts a ns).sessionCap = a.sessionCap := by
  induction ns generalizing a with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons n ns ih =>
    unfold runSessionInserts
    have hstep : (tryInsertSession a n).1.exportNodes = a.exportNodes ∧
        (tryInsertSession a n).1.exportCap = a.exportCap ∧
        (tryInsertSession a n).1.sessionCap = a.sessionCap := by
      unfold tryInsertSession
      cases h : insertSession a n with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some p =>
        unfold insertSession at h
        dsimp only at h
        split at h
        · contradiction
        · split at h
          · cases h; exact ⟨rfl, rfl, rfl⟩
          · split at h
            · cases h; exact ⟨rfl, rfl, rfl⟩
            · split at h
              · cases h; exact ⟨rfl, rfl, rfl⟩
              · contradiction
    have ih' := ih (tryInsertSession a n).1
    exact ⟨ih'.1.trans hstep.1, ih'.2.1.trans hstep.2.1, ih'.2.2.trans hstep.2.2⟩

theorem evictSession_exact_restore (a : DualArena) (ns : List ArenaNode)
    (hclean : a.sessionNodes = []) :
    rollbackSession (runSessionInserts a ns) a.exportNodes.length = some a := by
  have hp := runSessionInserts_preserves_export a ns
  have hrb := evictSession_eq_rollback (runSessionInserts a ns)
  rw [hp.1] at hrb
  rw [hrb]
  congr 1
  cases a with
  | mk en sn ec sc =>
    simp only at hclean
    subst hclean
    simp only [evictSession]
    have h1 := hp.1
    have h2 := hp.2.1
    have h3 := hp.2.2
    simp only at h1 h2 h3
    rw [h1, h2, h3]

theorem evictCacheAbove_no_dangling (limit : Nat) (cache : List (Option Nat)) :
    ∀ entry ∈ evictCacheAbove limit cache, ∀ target, entry = some target → target < limit := by
  intro entry hmem target heq
  unfold evictCacheAbove at hmem
  obtain ⟨orig, _, horig⟩ := List.mem_map.mp hmem
  cases orig with
  | none =>
    simp only at horig
    rw [← horig] at heq
    contradiction
  | some t =>
    simp only at horig
    split at horig
    · rename_i hlt
      rw [← horig] at heq
      cases heq
      exact hlt
    · rw [← horig] at heq
      contradiction

inductive ArenaOp where
  | expBVar (idx : Nat)
  | expApp (fnIdx argIdx : Nat)
  | expLam (tyIdx bodyIdx : Nat)
  | expForall (tyIdx bodyIdx : Nat)
  | sesBVar (idx : Nat)
  | sesApp (fnIdx argIdx : Nat)
  | sesLam (tyIdx bodyIdx : Nat)
  | sesForall (tyIdx bodyIdx : Nat)
  | rollback (mark : Nat)
  | evict
  deriving Repr

def stepArenaOp (a : DualArena) : ArenaOp → DualArena × Bool
  | .expBVar idx =>
    let (a', r) := tryInsertExport a (.bvar idx)
    (a', r.isSome)
  | .expApp f x =>
    let (a', r) := tryInsertExport a (.app f x)
    (a', r.isSome)
  | .expLam t b =>
    let (a', r) := tryInsertExport a (.lam t b)
    (a', r.isSome)
  | .expForall t b =>
    let (a', r) := tryInsertExport a (.forallE t b)
    (a', r.isSome)
  | .sesBVar idx =>
    let (a', r) := tryInsertSession a (.bvar idx)
    (a', r.isSome)
  | .sesApp f x =>
    let (a', r) := tryInsertSession a (.app f x)
    (a', r.isSome)
  | .sesLam t b =>
    let (a', r) := tryInsertSession a (.lam t b)
    (a', r.isSome)
  | .sesForall t b =>
    let (a', r) := tryInsertSession a (.forallE t b)
    (a', r.isSome)
  | .rollback mark =>
    match rollbackSession a mark with
    | some a' => (a', true)
    | none => (a, false)
  | .evict => (evictSession a, true)

def evalArenaTrace (a : DualArena) : List ArenaOp → DualArena × List Bool
  | [] => (a, [])
  | op :: ops =>
    let (a1, ok) := stepArenaOp a op
    let (a2, rest) := evalArenaTrace a1 ops
    (a2, ok :: rest)

private theorem stepArenaOp_preserves_wf (a : DualArena) (op : ArenaOp) (hwf : a.WellFormed) :
    (stepArenaOp a op).1.WellFormed ∧
    (stepArenaOp a op).1.exportCap = a.exportCap ∧
    (stepArenaOp a op).1.sessionCap = a.sessionCap ∧
    ∀ id < a.exportNodes.length, (stepArenaOp a op).1.getNode id = a.getNode id := by
  cases op with
  | expBVar idx | expApp _ _ | expLam _ _ | expForall _ _ =>
    simp only [stepArenaOp, tryInsertExport]
    cases h : insertExport a _ with
    | none => exact ⟨hwf, rfl, rfl, fun _ _ => rfl⟩
    | some p =>
      have hp := insertExport_preserves_wf a p.1 _ p.2 hwf h
      exact ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  | sesBVar idx | sesApp _ _ | sesLam _ _ | sesForall _ _ =>
    simp only [stepArenaOp, tryInsertSession]
    cases h : insertSession a _ with
    | none => exact ⟨hwf, rfl, rfl, fun _ _ => rfl⟩
    | some p =>
      have hp := insertSession_preserves_wf a p.1 _ p.2 hwf h
      exact ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2.1,
        fun id hid => hp.2.2.2.2.2 id (Nat.lt_of_lt_of_le hid (Nat.le_add_right _ _))⟩
  | rollback mark =>
    simp only [stepArenaOp]
    cases h : rollbackSession a mark with
    | none => exact ⟨hwf, rfl, rfl, fun _ _ => rfl⟩
    | some a' =>
      have hp := rollbackSession_preserves_export_ids a a' mark h
      exact ⟨rollbackSession_preserves_wf a a' mark hwf h, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  | evict =>
    simp only [stepArenaOp]
    have h := evictSession_eq_rollback a
    have hp := rollbackSession_preserves_export_ids a (evictSession a) a.exportNodes.length h
    exact ⟨rollbackSession_preserves_wf a (evictSession a) a.exportNodes.length hwf h,
      hp.2.1, hp.2.2.1, hp.2.2.2.1⟩

private theorem stepArenaOp_export_len_le (a : DualArena) (op : ArenaOp) :
    a.exportNodes.length ≤ (stepArenaOp a op).1.exportNodes.length := by
  cases op with
  | expBVar _ | expApp _ _ | expLam _ _ | expForall _ _ =>
    simp only [stepArenaOp, tryInsertExport]
    cases h : insertExport a _ with
    | none => exact Nat.le_refl _
    | some p =>
      unfold insertExport at h
      split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · cases h; exact Nat.le_refl _
          · split at h
            · cases h; simp
            · contradiction
  | sesBVar _ | sesApp _ _ | sesLam _ _ | sesForall _ _ =>
    simp only [stepArenaOp, tryInsertSession]
    cases h : insertSession a _ with
    | none => exact Nat.le_refl _
    | some p =>
      unfold insertSession at h
      dsimp only at h
      split at h
      · contradiction
      · split at h
        · cases h; exact Nat.le_refl _
        · split at h
          · cases h; exact Nat.le_refl _
          · split at h
            · cases h; exact Nat.le_refl _
            · contradiction
  | rollback mark =>
    simp only [stepArenaOp]
    cases h : rollbackSession a mark with
    | none => exact Nat.le_refl _
    | some a' =>
      rw [(rollbackSession_preserves_export_ids a a' mark h).1]
      exact Nat.le_refl _
  | evict =>
    simp [stepArenaOp, evictSession]

theorem evalArenaTrace_sound (a : DualArena) (ops : List ArenaOp) (hwf : a.WellFormed) :
    (evalArenaTrace a ops).1.WellFormed ∧
    (evalArenaTrace a ops).1.exportCap = a.exportCap ∧
    (evalArenaTrace a ops).1.sessionCap = a.sessionCap ∧
    ∀ id < a.exportNodes.length, (evalArenaTrace a ops).1.getNode id = a.getNode id := by
  induction ops generalizing a with
  | nil => exact ⟨hwf, rfl, rfl, fun _ _ => rfl⟩
  | cons op ops ih =>
    unfold evalArenaTrace
    have hstep := stepArenaOp_preserves_wf a op hwf
    have hle := stepArenaOp_export_len_le a op
    have ih' := ih (stepArenaOp a op).1 hstep.1
    refine ⟨ih'.1, ih'.2.1.trans hstep.2.1, ih'.2.2.1.trans hstep.2.2.1, fun id hid => ?_⟩
    rw [ih'.2.2.2 id (Nat.lt_of_lt_of_le hid hle), hstep.2.2.2 id hid]

inductive VectorCase where
  | dag (maxIds : Nat) (recs : List ExportRecord)
  | natLimb (raw : List Nat)
  | natCmp (a b : List Nat)
  | natAdd (a b : List Nat)
  | natDec (digits : List Nat)
  | arena (exportCap sessionCap : Nat) (ops : List ArenaOp)
  deriving Repr

def caseVerdict : VectorCase → Bool
  | .dag maxIds recs => (runExport (ExportState.init maxIds) recs).isSome
  | .natLimb raw => isCanonicalLimbs limbBase raw
  | .natCmp a b =>
    decide (cmpLimbs (trimLimbs a) (trimLimbs b) =
      compare (evalLimbs limbBase a) (evalLimbs limbBase b))
  | .natAdd a b =>
    let sum := addLimbs limbBase a b
    isCanonicalLimbs limbBase sum &&
      decide (evalLimbs limbBase sum = evalLimbs limbBase a + evalLimbs limbBase b)
  | .natDec digits => isCanonicalDecimal digits
  | .arena ec sc ops =>
    let (finalArena, _) := evalArenaTrace (DualArena.empty ec sc) ops
    decide (finalArena.exportNodes.length ≤ ec ∧ finalArena.sessionNodes.length ≤ sc)

theorem dag_verdict_iff (maxIds : Nat) (recs : List ExportRecord) :
    caseVerdict (.dag maxIds recs) = true ↔ (runExport (ExportState.init maxIds) recs).isSome :=
  Iff.rfl

theorem dag_verdict_sound (maxIds : Nat) (recs : List ExportRecord)
    (h : caseVerdict (.dag maxIds recs) = true) :
    ∀ r ∈ recs, ∀ c ∈ sameKindChildren r, c < recordId r := by
  simp only [caseVerdict, Option.isSome_iff_exists] at h
  obtain ⟨st', hrun⟩ := h
  exact (runExport_preserves_invariants (ExportState.init maxIds) st' recs
    (Nat.le_refl 1) (Nat.le_refl 1) (Nat.zero_le maxIds) hrun).2.2.2.2

theorem natLimb_verdict_sound (raw : List Nat) (h : caseVerdict (.natLimb raw) = true) :
    trimLimbs raw = raw ∧ encodeLimbs limbBase (evalLimbs limbBase raw) = raw := by
  have hc : isCanonicalLimbs limbBase raw = true := h
  have hno0 : raw.getLast? ≠ some 0 := by
    unfold isCanonicalLimbs at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2
  exact ⟨trimLimbs_of_no_trailing_zero raw hno0, encodeLimbs_evalLimbs limbBase raw limbBase_ge_two hc⟩

theorem natCmp_verdict_true (a b : List Nat)
    (ha : ∀ x ∈ a, x < limbBase) (hb : ∀ x ∈ b, x < limbBase) :
    caseVerdict (.natCmp a b) = true := by
  simp only [caseVerdict, decide_eq_true_eq]
  have hca := trimLimbs_canonical limbBase a ha
  have hcb := trimLimbs_canonical limbBase b hb
  rw [cmpLimbs_canonical_eq_compare limbBase (trimLimbs a) (trimLimbs b) limbBase_ge_two hca hcb]
  rw [evalLimbs_trimLimbs, evalLimbs_trimLimbs]

theorem natAdd_verdict_true (a b : List Nat) :
    caseVerdict (.natAdd a b) = true := by
  simp only [caseVerdict, Bool.and_eq_true, decide_eq_true_eq]
  have hs := addLimbs_sound limbBase a b limbBase_ge_two
  exact ⟨hs.2, hs.1⟩

theorem arena_verdict_true (ec sc : Nat) (ops : List ArenaOp) :
    caseVerdict (.arena ec sc ops) = true := by
  simp only [caseVerdict, decide_eq_true_eq]
  have h := evalArenaTrace_sound (DualArena.empty ec sc) ops (DualArena.empty_wf ec sc)
  have h1 := h.1.1
  have h2 := h.1.2.1
  rw [h.2.1] at h1
  rw [h.2.2.1] at h2
  exact ⟨h1, h2⟩

private def jsonRow (domain : String) (verdict : Bool) (tokens : List String) : String :=
  "[\"" ++ domain ++ "\"," ++ toString verdict ++ ",\"" ++ String.intercalate " " tokens ++ "\"]"

private def exportRecTokens : ExportRecord → List String
  | .nameStr id pre emptyPart =>
    ["ns", toString id, toString pre, if emptyPart then "1" else "0"]
  | .nameNum id pre => ["nn", toString id, toString pre]
  | .levelSucc id inner => ["ls", toString id, toString inner]
  | .levelParam id nameIdx => ["lp", toString id, toString nameIdx]
  | .levelMax id lhs rhs => ["lm", toString id, toString lhs, toString rhs]
  | .levelIMax id lhs rhs => ["li", toString id, toString lhs, toString rhs]
  | .exprBVar id idx => ["eb", toString id, toString idx]
  | .exprSort id lvl => ["es", toString id, toString lvl]
  | .exprConst id nameIdx us =>
    ["ec", toString id, toString nameIdx, toString us.length] ++ us.map toString
  | .exprApp id fnIdx argIdx => ["ea", toString id, toString fnIdx, toString argIdx]
  | .exprLam id nameIdx tyIdx bodyIdx =>
    ["el", toString id, toString nameIdx, toString tyIdx, toString bodyIdx]
  | .exprForall id nameIdx tyIdx bodyIdx =>
    ["ef", toString id, toString nameIdx, toString tyIdx, toString bodyIdx]
  | .exprLet id nameIdx tyIdx valIdx bodyIdx =>
    ["et", toString id, toString nameIdx, toString tyIdx, toString valIdx, toString bodyIdx]
  | .exprProj id typeNameIdx structIdx => ["ep", toString id, toString typeNameIdx, toString structIdx]
  | .exprMData id innerIdx => ["em", toString id, toString innerIdx]

private def orderingToken : Ordering → String
  | .lt => "lt"
  | .eq => "eq"
  | .gt => "gt"

private def natListTokens (xs : List Nat) : List String :=
  toString xs.length :: xs.map toString

private def arenaOpTokens : ArenaOp → List String
  | .expBVar idx => ["eb", toString idx]
  | .expApp f a => ["ea", toString f, toString a]
  | .expLam t b => ["el", toString t, toString b]
  | .expForall t b => ["ef", toString t, toString b]
  | .sesBVar idx => ["sb", toString idx]
  | .sesApp f a => ["sa", toString f, toString a]
  | .sesLam t b => ["sl", toString t, toString b]
  | .sesForall t b => ["sf", toString t, toString b]
  | .rollback mark => ["rb", toString mark]
  | .evict => ["ev"]

def encodeCase (c : VectorCase) : String :=
  match c with
  | .dag maxIds recs =>
    let counts := match runExport (ExportState.init maxIds) recs with
      | some st => [toString (st.namesLen - 1), toString (st.levelsLen - 1), toString st.exprsLen]
      | none => ["0", "0", "0"]
    jsonRow "dag" (caseVerdict c)
      (toString maxIds :: counts ++ (toString recs.length :: recs.flatMap exportRecTokens))
  | .natLimb raw =>
    let trimmed := trimLimbs raw
    jsonRow "nat_limb" (caseVerdict c) (natListTokens raw ++ natListTokens trimmed)
  | .natCmp a b =>
    let ord := cmpLimbs (trimLimbs a) (trimLimbs b)
    jsonRow "nat_cmp" (caseVerdict c) (orderingToken ord :: natListTokens a ++ natListTokens b)
  | .natAdd a b =>
    let sum := addLimbs limbBase a b
    jsonRow "nat_add" (caseVerdict c) (natListTokens a ++ natListTokens b ++ natListTokens sum)
  | .natDec digits =>
    jsonRow "nat_dec" (caseVerdict c) (natListTokens digits)
  | .arena ec sc ops =>
    let (finalArena, outcomes) := evalArenaTrace (DualArena.empty ec sc) ops
    let flags := outcomes.map (fun b => if b then "1" else "0")
    jsonRow "arena" (caseVerdict c)
      ([toString ec, toString sc, toString finalArena.exportNodes.length,
        toString finalArena.sessionNodes.length, toString ops.length] ++
        flags ++ ops.flatMap arenaOpTokens)

private def stepRng (s : Nat) : Nat :=
  (1664525 * s + 1013904223) % 4294967296

private def u64Max : Nat := limbBase - 1

private def dagFixtures : List VectorCase := [
  .dag 16 [
    .nameStr 1 0 false,
    .nameNum 2 1,
    .levelParam 1 1,
    .levelSucc 2 1,
    .levelMax 3 0 2,
    .levelIMax 4 2 3,
    .exprBVar 0 0,
    .exprSort 1 4,
    .exprConst 2 2 [1, 3],
    .exprApp 3 2 1,
    .exprLam 4 0 1 0,
    .exprForall 5 1 1 0,
    .exprLet 6 2 1 3 0,
    .exprProj 7 1 3,
    .exprMData 8 7
  ],
  .dag 10 [.nameStr 1 1 false],
  .dag 10 [.nameStr 1 2 false],
  .dag 10 [.nameStr 2 0 false],
  .dag 10 [.nameStr 1 0 true],
  .dag 10 [.nameStr 1 0 false, .nameStr 1 0 false],
  .dag 10 [.nameNum 1 1],
  .dag 10 [.levelSucc 1 1],
  .dag 10 [.levelSucc 1 2],
  .dag 10 [.levelParam 1 0],
  .dag 10 [.levelParam 1 1],
  .dag 10 [.levelMax 1 0 1],
  .dag 10 [.levelIMax 1 1 0],
  .dag 10 [.levelSucc 2 0],
  .dag 10 [.levelSucc 1 0, .levelSucc 1 0],
  .dag 10 [.exprBVar 1 0],
  .dag 10 [.exprBVar 0 0, .exprBVar 0 1],
  .dag 10 [.exprSort 0 1],
  .dag 10 [.exprConst 0 0 []],
  .dag 10 [.exprConst 0 1 []],
  .dag 10 [.nameStr 1 0 false, .exprConst 0 1 [1]],
  .dag 10 [.exprApp 0 0 0],
  .dag 10 [.exprBVar 0 0, .exprApp 1 0 1],
  .dag 10 [.exprBVar 0 0, .exprApp 1 2 0],
  .dag 10 [.exprBVar 0 0, .exprLam 1 1 0 0],
  .dag 10 [.exprBVar 0 0, .exprLam 1 0 1 0],
  .dag 10 [.exprBVar 0 0, .exprForall 1 0 0 1],
  .dag 10 [.exprBVar 0 0, .exprLet 1 0 0 1 0],
  .dag 10 [.exprBVar 0 0, .exprProj 1 0 0],
  .dag 10 [.nameStr 1 0 false, .exprBVar 0 0, .exprProj 1 1 1],
  .dag 10 [.exprMData 0 0],
  .dag 3 [.nameStr 1 0 false, .levelSucc 1 0, .exprBVar 0 0, .exprBVar 1 1],
  .dag 3 [.nameStr 1 0 false, .levelSucc 1 0, .exprBVar 0 0]
]

private def natFixtures : List VectorCase := [
  .natLimb [],
  .natLimb [0],
  .natLimb [0, 0],
  .natLimb [1],
  .natLimb [1, 0],
  .natLimb [0, 1],
  .natLimb [0, 1, 0],
  .natLimb [u64Max],
  .natLimb [u64Max, 0, 0],
  .natLimb [0, u64Max, 1],
  .natLimb [0, u64Max, 1, 0],
  .natCmp [] [0, 0],
  .natCmp [0] [1],
  .natCmp [u64Max] [0, 1],
  .natCmp [u64Max, 0] [0, 1, 0],
  .natCmp [5, 1, 0] [4, 1],
  .natCmp [0, 0, 1] [u64Max, u64Max],
  .natAdd [] [],
  .natAdd [0, 0] [1, 0],
  .natAdd [u64Max] [1],
  .natAdd [u64Max, u64Max] [1],
  .natAdd [u64Max, 0, 1] [1, u64Max],
  .natDec [],
  .natDec [0],
  .natDec [0, 0],
  .natDec [0, 1],
  .natDec [1, 0],
  .natDec [9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
]

private def arenaFixtures : List VectorCase := [
  .arena 3 2 [
    .expBVar 0,
    .expBVar 1,
    .expApp 0 1,
    .expBVar 0,
    .expBVar 2,
    .sesBVar 2,
    .sesApp 2 3,
    .sesBVar 5,
    .sesBVar 0,
    .sesApp 2 3,
    .rollback 2,
    .rollback 4,
    .evict,
    .sesBVar 9,
    .sesApp 0 3,
    .evict
  ],
  .arena 2 3 [
    .expBVar 0,
    .expApp 0 1,
    .expBVar 1,
    .sesApp 0 1,
    .sesLam 0 2,
    .sesForall 1 3,
    .sesBVar 9,
    .rollback 3,
    .sesForall 1 2,
    .rollback 2,
    .sesLam 0 1,
    .evict
  ],
  .arena 2 0 [
    .expBVar 0,
    .expBVar 1,
    .sesBVar 0,
    .sesBVar 2,
    .evict
  ],
  .arena 1 2 [
    .expBVar 0,
    .sesApp 0 1,
    .sesLam 0 0,
    .sesApp 0 1,
    .sesBVar 4,
    .evict,
    .sesLam 0 0,
    .evict
  ]
]

private def seededDagCases (seed : Nat) : List VectorCase :=
  (List.range 8).flatMap fun n =>
    let s1 := stepRng (seed + n * 17 + 1)
    let s2 := stepRng s1
    let b0 := n * 7 + s1 % 7
    let b1 := n * 11 + s2 % 11
    let valid : VectorCase := .dag 12 [
      .nameStr 1 0 false,
      .nameNum 2 1,
      .levelParam 1 1,
      .levelSucc 2 1,
      .levelMax 3 0 2,
      .exprBVar 0 b0,
      .exprSort 1 3,
      .exprConst 2 2 [1, 2],
      .exprApp 3 2 0,
      .exprLam 4 1 1 3,
      .exprLet 5 0 1 3 0,
      .exprBVar 6 b1
    ]
    let badChild : VectorCase := .dag 12 [
      .nameStr 1 0 false,
      .exprBVar 0 b0,
      .exprApp 1 0 (1 + n + s1 % 3)
    ]
    let badCap : VectorCase := .dag 4 [
      .nameStr 1 0 false,
      .levelParam 1 1,
      .exprBVar 0 b0,
      .exprSort 1 1,
      .exprApp 2 0 1
    ]
    [valid, badChild, badCap]

private def seededNatCases (seed : Nat) : List VectorCase :=
  (List.range 8).flatMap fun n =>
    let s1 := stepRng (seed + n * 31 + 7)
    let s2 := stepRng s1
    let s3 := stepRng s2
    let lo1 := (s1 * 4294967296 + s2) % limbBase
    let hi1 := s3 % 17
    let lo2 := (s2 * 4294967296 + s3) % limbBase
    let hi2 := s1 % 17
    let a := [lo1, hi1, 0]
    let b := [lo2, hi2]
    [.natLimb a, .natCmp a b, .natAdd a b]

private def seededArenaCases (seed : Nat) : List VectorCase :=
  (List.range 4).map fun n =>
    let s := stepRng (seed + n * 53 + 11)
    let k0 := s % 7
    let k1 := (s / 7) % 7 + 8
    let k2 := (s / 49) % 7 + 16
    let k3 := (s / 343) % 7 + 24
    .arena 3 2 [
      .expBVar k0,
      .expBVar k1,
      .expApp 0 1,
      .expBVar k2,
      .sesBVar k2,
      .sesApp 2 3,
      .sesBVar k3,
      .sesApp 2 3,
      .rollback 4,
      .sesLam 0 3,
      .rollback 2,
      .evict,
      .sesBVar k3,
      .sesForall 1 3,
      .evict
    ]

def vectorCases (seed : Nat) : List VectorCase :=
  dagFixtures ++ natFixtures ++ arenaFixtures ++
    seededDagCases seed ++ seededNatCases seed ++ seededArenaCases seed

def emitVectors (seed : Nat) : List String :=
  (vectorCases seed).map encodeCase

def emitText (seed : Nat) : String :=
  String.intercalate "\n" (emitVectors seed)

theorem emitVectors_length (seed : Nat) :
    (emitVectors seed).length = (vectorCases seed).length :=
  List.length_map encodeCase

theorem emitVectors_mem_iff (seed : Nat) (row : String) :
    row ∈ emitVectors seed ↔ ∃ c ∈ vectorCases seed, encodeCase c = row :=
  List.mem_map

theorem emitVectors_deterministic (s1 s2 : Nat) (h : s1 = s2) :
    emitVectors s1 = emitVectors s2 :=
  congrArg emitVectors h

theorem emitText_deterministic (s1 s2 : Nat) (h : s1 = s2) :
    emitText s1 = emitText s2 :=
  congrArg emitText h

end Proofseam.KCheck.Arena
