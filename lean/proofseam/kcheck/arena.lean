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

private theorem evalLimbs_append (base : Nat) (xs ys : List Nat) :
    evalLimbs base (xs ++ ys) = evalLimbs base xs + base ^ xs.length * evalLimbs base ys := by
  induction xs with
  | nil => simp [evalLimbs]
  | cons x xs ih =>
    simp only [List.cons_append, evalLimbs, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]
    have : base * (base ^ xs.length * evalLimbs base ys) = base ^ xs.length * base * evalLimbs base ys := by
      rw [Nat.mul_comm (base ^ xs.length) base, Nat.mul_assoc]
    omega

private theorem evalDecimalAux_eq (acc : Nat) (digits : List Nat) :
    evalDecimalAux acc digits = acc * 10 ^ digits.length + evalDecimalAux 0 digits := by
  induction digits generalizing acc with
  | nil => simp [evalDecimalAux]
  | cons d ds ih =>
    simp only [evalDecimalAux, List.length_cons, Nat.pow_succ]
    rw [ih (acc * 10 + d), ih (0 * 10 + d)]; simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul]
    have : acc * 10 * 10 ^ ds.length = acc * (10 ^ ds.length * 10) := by
      rw [Nat.mul_comm (10 ^ ds.length) 10, Nat.mul_assoc]
    omega

theorem evalDecimal_eq_evalLimbs_reverse (digits : List Nat) :
    evalDecimal digits = evalLimbs 10 digits.reverse := by
  induction digits with
  | nil => rfl
  | cons d ds ih =>
    unfold evalDecimal evalDecimalAux; rw [evalDecimalAux_eq]
    simp only [Nat.zero_mul, Nat.zero_add, List.reverse_cons, evalLimbs_append,
      List.length_reverse, evalLimbs, Nat.mul_zero, Nat.add_zero]
    rw [← ih, evalDecimal, Nat.mul_comm d (10 ^ ds.length), Nat.add_comm]

private theorem isCanonicalDecimal_reverse_canonical (digits : List Nat)
    (h : isCanonicalDecimal digits = true) (hne : digits ≠ [0]) : isCanonicalLimbs 10 digits.reverse = true := by
  have hmem := isCanonicalDecimal_nonempty digits h
  unfold isCanonicalLimbs; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun x hx => hmem.2 x (List.mem_reverse.mp hx), ?_⟩
  cases digits with
  | nil => exact absurd rfl hmem.1
  | cons d ds => cases ds with
    | nil => simp only [List.reverse_singleton, List.getLast?_singleton, ne_eq, Option.some.injEq]; intro hd0; subst hd0; exact hne rfl
    | cons y ys => simp only [isCanonicalDecimal, Bool.and_eq_true, decide_eq_true_eq] at h; simp only [List.reverse_cons, List.getLast?_concat, ne_eq, Option.some.injEq]; omega

theorem canonical_decimal_eq_iff (a b : List Nat)
    (ha : isCanonicalDecimal a = true) (hb : isCanonicalDecimal b = true) :
    a = b ↔ evalDecimal a = evalDecimal b := by
  refine ⟨fun h => by rw [h], fun hev => ?_⟩
  rw [evalDecimal_eq_evalLimbs_reverse, evalDecimal_eq_evalLimbs_reverse] at hev
  by_cases ha0 : a = [0]
  · by_cases hb0 : b = [0]
    · rw [ha0, hb0]
    · subst ha0
      have hbnil := List.reverse_eq_nil_iff.mp ((canonical_eval_zero_iff 10 b.reverse (by decide) (isCanonicalDecimal_reverse_canonical b hb hb0)).mp hev.symm)
      exact absurd hbnil (isCanonicalDecimal_nonempty b hb).1
  · by_cases hb0 : b = [0]
    · subst hb0
      have hanil := List.reverse_eq_nil_iff.mp ((canonical_eval_zero_iff 10 a.reverse (by decide) (isCanonicalDecimal_reverse_canonical a ha ha0)).mp hev)
      exact absurd hanil (isCanonicalDecimal_nonempty a ha).1
    · exact List.reverse_inj.mp ((canonical_limbs_eq_iff 10 a.reverse b.reverse (by decide)
        (isCanonicalDecimal_reverse_canonical a ha ha0) (isCanonicalDecimal_reverse_canonical b hb hb0)).mpr hev)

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

theorem evalArenaTrace_outcomes_length (a : DualArena) (ops : List ArenaOp) : (evalArenaTrace a ops).2.length = ops.length := by
  induction ops generalizing a with
  | nil => rfl
  | cons op ops ih => simp only [evalArenaTrace, List.length_cons]; exact congrArg (· + 1) (ih (stepArenaOp a op).1)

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
  | .natCmp a b => decide (cmpLimbs (trimLimbs a) (trimLimbs b) = compare (evalLimbs limbBase a) (evalLimbs limbBase b))
  | .natAdd a b =>
    let sum := addLimbs limbBase a b
    isCanonicalLimbs limbBase sum && decide (evalLimbs limbBase sum = evalLimbs limbBase a + evalLimbs limbBase b)
  | .natDec digits => isCanonicalDecimal digits
  | .arena ec sc ops =>
    let (finalArena, _) := evalArenaTrace (DualArena.empty ec sc) ops
    decide (finalArena.exportNodes.length ≤ ec ∧ finalArena.sessionNodes.length ≤ sc)

theorem dag_verdict_iff (maxIds : Nat) (recs : List ExportRecord) :
    caseVerdict (.dag maxIds recs) = true ↔ (runExport (ExportState.init maxIds) recs).isSome := Iff.rfl

theorem dag_verdict_sound (maxIds : Nat) (recs : List ExportRecord) (h : caseVerdict (.dag maxIds recs) = true) :
    ∀ r ∈ recs, ∀ c ∈ sameKindChildren r, c < recordId r := by
  simp only [caseVerdict, Option.isSome_iff_exists] at h; obtain ⟨st', hrun⟩ := h
  exact (runExport_preserves_invariants (ExportState.init maxIds) st' recs (Nat.le_refl 1) (Nat.le_refl 1) (Nat.zero_le maxIds) hrun).2.2.2.2

theorem natLimb_verdict_sound (raw : List Nat) (h : caseVerdict (.natLimb raw) = true) :
    trimLimbs raw = raw ∧ encodeLimbs limbBase (evalLimbs limbBase raw) = raw := by
  have hc : isCanonicalLimbs limbBase raw = true := h
  have hno0 : raw.getLast? ≠ some 0 := by unfold isCanonicalLimbs at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
  exact ⟨trimLimbs_of_no_trailing_zero raw hno0, encodeLimbs_evalLimbs limbBase raw limbBase_ge_two hc⟩

theorem natCmp_verdict_true (a b : List Nat) (ha : ∀ x ∈ a, x < limbBase) (hb : ∀ x ∈ b, x < limbBase) :
    caseVerdict (.natCmp a b) = true := by
  simp only [caseVerdict, decide_eq_true_eq]
  rw [cmpLimbs_canonical_eq_compare limbBase (trimLimbs a) (trimLimbs b) limbBase_ge_two
    (trimLimbs_canonical limbBase a ha) (trimLimbs_canonical limbBase b hb), evalLimbs_trimLimbs, evalLimbs_trimLimbs]

theorem natAdd_verdict_true (a b : List Nat) : caseVerdict (.natAdd a b) = true := by
  simp only [caseVerdict, Bool.and_eq_true, decide_eq_true_eq]
  have hs := addLimbs_sound limbBase a b limbBase_ge_two; exact ⟨hs.2, hs.1⟩

theorem arena_verdict_true (ec sc : Nat) (ops : List ArenaOp) : caseVerdict (.arena ec sc ops) = true := by
  simp only [caseVerdict, decide_eq_true_eq]
  have h := evalArenaTrace_sound (DualArena.empty ec sc) ops (DualArena.empty_wf ec sc)
  have h1 := h.1.1; have h2 := h.1.2.1; rw [h.2.1] at h1; rw [h.2.2.1] at h2; exact ⟨h1, h2⟩

private def jsonRow (domain : String) (verdict : Bool) (tokens : List String) : String :=
  "[\"" ++ domain ++ "\"," ++ toString verdict ++ ",\"" ++ String.intercalate " " tokens ++ "\"]"

private def exportRecTokens : ExportRecord → List String
  | .nameStr id pre emptyPart => ["ns", toString id, toString pre, if emptyPart then "1" else "0"]
  | .nameNum id pre => ["nn", toString id, toString pre]
  | .levelSucc id inner => ["ls", toString id, toString inner]
  | .levelParam id nameIdx => ["lp", toString id, toString nameIdx]
  | .levelMax id lhs rhs => ["lm", toString id, toString lhs, toString rhs]
  | .levelIMax id lhs rhs => ["li", toString id, toString lhs, toString rhs]
  | .exprBVar id idx => ["eb", toString id, toString idx]
  | .exprSort id lvl => ["es", toString id, toString lvl]
  | .exprConst id nameIdx us => ["ec", toString id, toString nameIdx, toString us.length] ++ us.map toString
  | .exprApp id fnIdx argIdx => ["ea", toString id, toString fnIdx, toString argIdx]
  | .exprLam id nameIdx tyIdx bodyIdx => ["el", toString id, toString nameIdx, toString tyIdx, toString bodyIdx]
  | .exprForall id nameIdx tyIdx bodyIdx => ["ef", toString id, toString nameIdx, toString tyIdx, toString bodyIdx]
  | .exprLet id nameIdx tyIdx valIdx bodyIdx => ["et", toString id, toString nameIdx, toString tyIdx, toString valIdx, toString bodyIdx]
  | .exprProj id typeNameIdx structIdx => ["ep", toString id, toString typeNameIdx, toString structIdx]
  | .exprMData id innerIdx => ["em", toString id, toString innerIdx]

private def orderingToken : Ordering → String | .lt => "lt" | .eq => "eq" | .gt => "gt"
private def natListTokens (xs : List Nat) : List String := toString xs.length :: xs.map toString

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
    jsonRow "dag" (caseVerdict c) (toString maxIds :: counts ++ (toString recs.length :: recs.flatMap exportRecTokens))
  | .natLimb raw => jsonRow "nat_limb" (caseVerdict c) (natListTokens raw ++ natListTokens (trimLimbs raw))
  | .natCmp a b => jsonRow "nat_cmp" (caseVerdict c) (orderingToken (cmpLimbs (trimLimbs a) (trimLimbs b)) :: natListTokens a ++ natListTokens b)
  | .natAdd a b => jsonRow "nat_add" (caseVerdict c) (natListTokens a ++ natListTokens b ++ natListTokens (addLimbs limbBase a b))
  | .natDec digits => jsonRow "nat_dec" (caseVerdict c) (natListTokens digits)
  | .arena ec sc ops =>
    let (finalArena, outcomes) := evalArenaTrace (DualArena.empty ec sc) ops
    jsonRow "arena" (caseVerdict c)
      ([toString ec, toString sc, toString finalArena.exportNodes.length, toString finalArena.sessionNodes.length,
        toString ops.length] ++ outcomes.map (fun b => if b then "1" else "0") ++ ops.flatMap arenaOpTokens)

inductive DecodedPayload where
  | dag (maxIds names levels exprs : Nat) (recs : List ExportRecord)
  | natLimb (raw trimmed : List Nat)
  | natCmp (ord : Ordering) (a b : List Nat)
  | natAdd (a b sum : List Nat)
  | natDec (digits : List Nat)
  | arena (exportCap sessionCap finalExp finalSes : Nat) (outcomes : List Bool) (ops : List ArenaOp)
  deriving Repr

structure DecodedRow where
  verdict : Bool
  payload : DecodedPayload
  deriving Repr

private def strBytes (s : String) : List UInt8 := s.toByteArray.data.toList
private def bytesToAscii (bs : List UInt8) : String := String.ofList (bs.map fun b => Char.ofNat b.toNat)

private def takeUntilByte (sep : UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: bs => if b == sep then some ([], bs) else match takeUntilByte sep bs with | some (l, r) => some (b :: l, r) | none => none

private def splitOnSpaceNonEmpty : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: bs => if b == 32 then [] :: splitOnSpaceNonEmpty bs else match splitOnSpaceNonEmpty bs with | [] => [[b]] | h :: t => (b :: h) :: t

private def splitOnSpace : List UInt8 → List (List UInt8) | [] => [] | bs => splitOnSpaceNonEmpty bs

private def parseBoolBytes : List UInt8 → Option (Bool × List UInt8)
  | 116 :: 114 :: 117 :: 101 :: rest => some (true, rest)
  | 102 :: 97 :: 108 :: 115 :: 101 :: rest => some (false, rest)
  | _ => none

def parseJsonRow (s : String) : Option (String × Bool × List String) :=
  match strBytes s with
  | 91 :: 34 :: rest => match takeUntilByte 34 rest with
    | some (domBytes, 44 :: rest1) => match parseBoolBytes rest1 with
      | some (verdict, 44 :: 34 :: rest2) => match takeUntilByte 34 rest2 with
        | some (payBytes, [93]) => some (bytesToAscii domBytes, verdict, (splitOnSpace payBytes).map bytesToAscii)
        | _ => none
      | _ => none
    | _ => none
  | _ => none

private def parseDigitByte (b : UInt8) : Option Nat := if 48 ≤ b && b ≤ 57 then some (b.toNat - 48) else none

private def parseNatBytesAux (acc : Nat) : List UInt8 → Option Nat
  | [] => some acc
  | b :: bs => match parseDigitByte b with | some d => parseNatBytesAux (acc * 10 + d) bs | none => none

def parseNatToken (s : String) : Option Nat :=
  match strBytes s with
  | [] => none
  | b :: bs => if b == 48 then if bs.isEmpty then some 0 else none else match parseDigitByte b with | some d => parseNatBytesAux d bs | none => none

def parseBoolToken : String → Option Bool | "0" => some false | "1" => some true | _ => none
def parseOrdToken : String → Option Ordering | "lt" => some .lt | "eq" => some .eq | "gt" => some .gt | _ => none

private def parseExact {α : Type} (p : List String → Option (α × List String)) : Nat → List String → Option (List α × List String)
  | 0, rest => some ([], rest)
  | n + 1, toks => match p toks with
    | some (x, r1) => match parseExact p n r1 with | some (xs, r2) => some (x :: xs, r2) | none => none
    | none => none

private def parseNatHead : List String → Option (Nat × List String) | t :: ts => (parseNatToken t).map (·, ts) | [] => none
private def parseBoolHead : List String → Option (Bool × List String) | t :: ts => (parseBoolToken t).map (·, ts) | [] => none
private def parseNatList : List String → Option (List Nat × List String) | [] => none | t :: ts => match parseNatToken t with | some n => parseExact parseNatHead n ts | none => none

private def parseExportRec : List String → Option (ExportRecord × List String)
  | "ns" :: a :: b :: c :: r => match parseNatToken a, parseNatToken b, parseBoolToken c with | some i, some p, some e => some (.nameStr i p e, r) | _, _, _ => none
  | "nn" :: a :: b :: r => match parseNatToken a, parseNatToken b with | some i, some p => some (.nameNum i p, r) | _, _ => none
  | "ls" :: a :: b :: r => match parseNatToken a, parseNatToken b with | some i, some x => some (.levelSucc i x, r) | _, _ => none
  | "lp" :: a :: b :: r => match parseNatToken a, parseNatToken b with | some i, some n => some (.levelParam i n, r) | _, _ => none
  | "lm" :: a :: b :: c :: r => match parseNatToken a, parseNatToken b, parseNatToken c with | some i, some l, some s => some (.levelMax i l s, r) | _, _, _ => none
  | "li" :: a :: b :: c :: r => match parseNatToken a, parseNatToken b, parseNatToken c with | some i, some l, some s => some (.levelIMax i l s, r) | _, _, _ => none
  | "eb" :: a :: b :: r => match parseNatToken a, parseNatToken b with | some i, some x => some (.exprBVar i x, r) | _, _ => none
  | "es" :: a :: b :: r => match parseNatToken a, parseNatToken b with | some i, some l => some (.exprSort i l, r) | _, _ => none
  | "ec" :: a :: b :: r => match parseNatToken a, parseNatToken b, parseNatList r with | some i, some n, some (us, r') => some (.exprConst i n us, r') | _, _, _ => none
  | "ea" :: a :: b :: c :: r => match parseNatToken a, parseNatToken b, parseNatToken c with | some i, some f, some x => some (.exprApp i f x, r) | _, _, _ => none
  | "el" :: a :: b :: c :: d :: r => match parseNatToken a, parseNatToken b, parseNatToken c, parseNatToken d with | some i, some n, some t, some b' => some (.exprLam i n t b', r) | _, _, _, _ => none
  | "ef" :: a :: b :: c :: d :: r => match parseNatToken a, parseNatToken b, parseNatToken c, parseNatToken d with | some i, some n, some t, some b' => some (.exprForall i n t b', r) | _, _, _, _ => none
  | "et" :: a :: b :: c :: d :: e :: r => match parseNatToken a, parseNatToken b, parseNatToken c, parseNatToken d, parseNatToken e with | some i, some n, some t, some v, some b' => some (.exprLet i n t v b', r) | _, _, _, _, _ => none
  | "ep" :: a :: b :: c :: r => match parseNatToken a, parseNatToken b, parseNatToken c with | some i, some t, some s => some (.exprProj i t s, r) | _, _, _ => none
  | "em" :: a :: b :: r => match parseNatToken a, parseNatToken b with | some i, some x => some (.exprMData i x, r) | _, _ => none
  | _ => none

private def parseArenaOp : List String → Option (ArenaOp × List String)
  | "eb" :: a :: r => match parseNatToken a with | some i => some (.expBVar i, r) | none => none
  | "ea" :: a :: b :: r => match parseNatToken a, parseNatToken b with | some f, some x => some (.expApp f x, r) | _, _ => none
  | "el" :: a :: b :: r => match parseNatToken a, parseNatToken b with | some t, some bd => some (.expLam t bd, r) | _, _ => none
  | "ef" :: a :: b :: r => match parseNatToken a, parseNatToken b with | some t, some bd => some (.expForall t bd, r) | _, _ => none
  | "sb" :: a :: r => match parseNatToken a with | some i => some (.sesBVar i, r) | none => none
  | "sa" :: a :: b :: r => match parseNatToken a, parseNatToken b with | some f, some x => some (.sesApp f x, r) | _, _ => none
  | "sl" :: a :: b :: r => match parseNatToken a, parseNatToken b with | some t, some bd => some (.sesLam t bd, r) | _, _ => none
  | "sf" :: a :: b :: r => match parseNatToken a, parseNatToken b with | some t, some bd => some (.sesForall t bd, r) | _, _ => none
  | "rb" :: a :: r => match parseNatToken a with | some m => some (.rollback m, r) | none => none
  | "ev" :: r => some (.evict, r)
  | _ => none

def decodePayload (domain : String) (tokens : List String) : Option DecodedPayload :=
  match domain with
  | "dag" => match tokens with
    | m :: n :: l :: e :: c :: rest =>
      match parseNatToken m, parseNatToken n, parseNatToken l, parseNatToken e, parseNatToken c with
      | some maxIds, some names, some levels, some exprs, some count =>
        match parseExact parseExportRec count rest with
        | some (recs, []) => some (.dag maxIds names levels exprs recs) | _ => none
      | _, _, _, _, _ => none
    | _ => none
  | "nat_limb" => match parseNatList tokens with
    | some (raw, r1) => match parseNatList r1 with | some (trimmed, []) => some (.natLimb raw trimmed) | _ => none
    | none => none
  | "nat_cmp" => match tokens with
    | ordT :: r0 => match parseOrdToken ordT, parseNatList r0 with
      | some ord, some (a, r1) => match parseNatList r1 with | some (b, []) => some (.natCmp ord a b) | _ => none
      | _, _ => none
    | [] => none
  | "nat_add" => match parseNatList tokens with
    | some (a, r1) => match parseNatList r1 with
      | some (b, r2) => match parseNatList r2 with | some (sum, []) => some (.natAdd a b sum) | _ => none
      | none => none
    | none => none
  | "nat_dec" => match parseNatList tokens with | some (digits, []) => some (.natDec digits) | _ => none
  | "arena" => match tokens with
    | ecT :: scT :: expT :: sesT :: cntT :: rest =>
      match parseNatToken ecT, parseNatToken scT, parseNatToken expT, parseNatToken sesT, parseNatToken cntT with
      | some ec, some sc, some fExp, some fSes, some cnt =>
        match parseExact parseBoolHead cnt rest with
        | some (outs, r1) => match parseExact parseArenaOp cnt r1 with
          | some (ops, []) => some (.arena ec sc fExp fSes outs ops) | _ => none
        | none => none
      | _, _, _, _, _ => none
    | _ => none
  | _ => none

def decodeRow (row : String) : Option DecodedRow :=
  match parseJsonRow row with
  | some (domain, verdict, tokens) => (decodePayload domain tokens).map fun payload => { verdict := verdict, payload := payload }
  | none => none

def expectedRow (c : VectorCase) : DecodedRow :=
  match c with
  | .dag maxIds recs => match runExport (ExportState.init maxIds) recs with
    | some st => { verdict := true, payload := .dag maxIds (st.namesLen - 1) (st.levelsLen - 1) st.exprsLen recs }
    | none => { verdict := false, payload := .dag maxIds 0 0 0 recs }
  | .natLimb raw => { verdict := isCanonicalLimbs limbBase raw, payload := .natLimb raw (trimLimbs raw) }
  | .natCmp a b =>
    let ord := cmpLimbs (trimLimbs a) (trimLimbs b)
    { verdict := decide (ord = compare (evalLimbs limbBase a) (evalLimbs limbBase b)), payload := .natCmp ord a b }
  | .natAdd a b =>
    let sum := addLimbs limbBase a b
    { verdict := isCanonicalLimbs limbBase sum && decide (evalLimbs limbBase sum = evalLimbs limbBase a + evalLimbs limbBase b),
      payload := .natAdd a b sum }
  | .natDec digits => { verdict := isCanonicalDecimal digits, payload := .natDec digits }
  | .arena ec sc ops =>
    let (fa, outs) := evalArenaTrace (DualArena.empty ec sc) ops
    { verdict := decide (fa.exportNodes.length ≤ ec ∧ fa.sessionNodes.length ≤ sc),
      payload := .arena ec sc fa.exportNodes.length fa.sessionNodes.length outs ops }

def DecodedRow.SemanticValid (r : DecodedRow) : Prop :=
  match r.payload with
  | .dag maxIds names levels exprs recs =>
    (r.verdict = true ↔ (runExport (ExportState.init maxIds) recs).isSome) ∧
    (r.verdict = true → ∃ st, runExport (ExportState.init maxIds) recs = some st ∧
      names = st.namesLen - 1 ∧ levels = st.levelsLen - 1 ∧ exprs = st.exprsLen ∧
      ∀ rec ∈ recs, ∀ c ∈ sameKindChildren rec, c < recordId rec) ∧
    (r.verdict = false → runExport (ExportState.init maxIds) recs = none ∧ names = 0 ∧ levels = 0 ∧ exprs = 0)
  | .natLimb raw trimmed =>
    trimmed = trimLimbs raw ∧ evalLimbs limbBase trimmed = evalLimbs limbBase raw ∧ trimmed.getLast? ≠ some 0 ∧
    (r.verdict = true ↔ isCanonicalLimbs limbBase raw = true) ∧
    (r.verdict = true → trimmed = raw ∧ encodeLimbs limbBase (evalLimbs limbBase raw) = raw)
  | .natCmp ord a b =>
    ord = cmpLimbs (trimLimbs a) (trimLimbs b) ∧
    (r.verdict = true ↔ ord = compare (evalLimbs limbBase a) (evalLimbs limbBase b)) ∧
    ((∀ x ∈ a, x < limbBase) → (∀ x ∈ b, x < limbBase) → r.verdict = true ∧ ord = compare (evalLimbs limbBase a) (evalLimbs limbBase b))
  | .natAdd a b sum =>
    r.verdict = true ∧ sum = addLimbs limbBase a b ∧
    evalLimbs limbBase sum = evalLimbs limbBase a + evalLimbs limbBase b ∧ isCanonicalLimbs limbBase sum = true
  | .natDec digits =>
    (r.verdict = true ↔ isCanonicalDecimal digits = true) ∧
    (r.verdict = true → digits ≠ [] ∧ (∀ d ∈ digits, d < 10) ∧ evalDecimal digits = evalLimbs 10 digits.reverse)
  | .arena ec sc finalExp finalSes outcomes ops =>
    let res := evalArenaTrace (DualArena.empty ec sc) ops
    r.verdict = true ∧ res.1.WellFormed ∧ finalExp = res.1.exportNodes.length ∧ finalSes = res.1.sessionNodes.length ∧
    finalExp ≤ ec ∧ finalSes ≤ sc ∧ outcomes = res.2 ∧ outcomes.length = ops.length

theorem expectedRow_verdict (c : VectorCase) : (expectedRow c).verdict = caseVerdict c := by
  cases c with
  | dag maxIds recs => unfold expectedRow caseVerdict; dsimp only; cases runExport (ExportState.init maxIds) recs <;> rfl
  | natLimb _ | natCmp _ _ | natAdd _ _ | natDec _ | arena _ _ _ => rfl

theorem expectedRow_semanticValid (c : VectorCase) : (expectedRow c).SemanticValid := by
  cases c with
  | dag maxIds recs =>
    unfold expectedRow DecodedRow.SemanticValid; dsimp only
    cases hrun : runExport (ExportState.init maxIds) recs with
    | none => simp [hrun]
    | some st =>
      have hdag := (runExport_preserves_invariants (ExportState.init maxIds) st recs
        (Nat.le_refl 1) (Nat.le_refl 1) (Nat.zero_le maxIds) hrun).2.2.2.2
      simp only [hrun]
      exact ⟨by simp, fun _ => ⟨st, rfl, rfl, rfl, rfl, hdag⟩, (fun h => by cases h)⟩
  | natLimb raw =>
    exact ⟨rfl, evalLimbs_trimLimbs limbBase raw, trimLimbs_no_trailing_zero raw,
      Iff.rfl, fun h => natLimb_verdict_sound raw h⟩
  | natCmp a b =>
    unfold expectedRow DecodedRow.SemanticValid
    refine ⟨rfl, by simp, fun ha hb => ?_⟩
    have hv := natCmp_verdict_true a b ha hb
    simp only [caseVerdict, decide_eq_true_eq] at hv
    exact ⟨decide_eq_true hv, hv⟩
  | natAdd a b =>
    have hs := addLimbs_sound limbBase a b limbBase_ge_two
    exact ⟨natAdd_verdict_true a b, rfl, hs.1, hs.2⟩
  | natDec digits =>
    exact ⟨Iff.rfl, fun h => let hne := isCanonicalDecimal_nonempty digits h; ⟨hne.1, hne.2, evalDecimal_eq_evalLimbs_reverse digits⟩⟩
  | arena ec sc ops =>
    unfold expectedRow DecodedRow.SemanticValid
    have hwf := evalArenaTrace_sound (DualArena.empty ec sc) ops (DualArena.empty_wf ec sc)
    have h1 : (evalArenaTrace (DualArena.empty ec sc) ops).1.exportNodes.length ≤ ec := by
      have := hwf.1.1; rw [hwf.2.1] at this; exact this
    have h2 : (evalArenaTrace (DualArena.empty ec sc) ops).1.sessionNodes.length ≤ sc := by
      have := hwf.1.2.1; rw [hwf.2.2.1] at this; exact this
    exact ⟨decide_eq_true ⟨h1, h2⟩, hwf.1, rfl, rfl, h1, h2, rfl, evalArenaTrace_outcomes_length (DualArena.empty ec sc) ops⟩

private def ValidToken (s : String) : Prop :=
  strBytes s ≠ [] ∧ (∀ b ∈ strBytes s, b ≠ 32 ∧ b ≠ 34) ∧ bytesToAscii (strBytes s) = s

private theorem strBytes_append (s t : String) : strBytes (s ++ t) = strBytes s ++ strBytes t := by
  unfold strBytes; rw [String.toByteArray_append, ByteArray.data_append, Array.toList_append]

private theorem strBytes_ofList_cons (c : Char) (cs : List Char) :
    strBytes (String.ofList (c :: cs)) = strBytes (String.ofList [c]) ++ strBytes (String.ofList cs) := by
  unfold strBytes
  rw [String.toByteArray_ofList, List.utf8Encode_cons, ByteArray.data_append, Array.toList_append,
    ← String.toByteArray_ofList, ← String.toByteArray_ofList]

private theorem takeUntilByte_append (sep : UInt8) (xs ys : List UInt8) (h : ∀ b ∈ xs, b ≠ sep) :
    takeUntilByte sep (xs ++ sep :: ys) = some (xs, ys) := by
  induction xs with
  | nil => simp [takeUntilByte]
  | cons x xs ih =>
    have hbeq : (x == sep) = false := beq_false_of_ne (h x List.mem_cons_self)
    simp only [List.cons_append, takeUntilByte, hbeq, Bool.false_eq_true, ↓reduceIte,
      ih (fun b hb => h b (List.mem_cons_of_mem x hb))]

private theorem splitOnSpaceNonEmpty_no_space (xs : List UInt8) (h : ∀ b ∈ xs, b ≠ 32) :
    splitOnSpaceNonEmpty xs = [xs] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hbeq : (x == 32) = false := beq_false_of_ne (h x List.mem_cons_self)
    simp only [splitOnSpaceNonEmpty, hbeq, Bool.false_eq_true, ↓reduceIte, ih (fun b hb => h b (List.mem_cons_of_mem x hb))]

private theorem splitOnSpaceNonEmpty_append_space (xs ys : List UInt8) (h : ∀ b ∈ xs, b ≠ 32) :
    splitOnSpaceNonEmpty (xs ++ 32 :: ys) = xs :: splitOnSpaceNonEmpty ys := by
  induction xs with
  | nil => simp [splitOnSpaceNonEmpty]
  | cons x xs ih =>
    have hbeq : (x == 32) = false := beq_false_of_ne (h x List.mem_cons_self)
    simp only [List.cons_append, splitOnSpaceNonEmpty, hbeq, Bool.false_eq_true, ↓reduceIte,
      ih (fun b hb => h b (List.mem_cons_of_mem x hb))]

private theorem intercalate_space_no_quote (toks : List String) (h : ∀ t ∈ toks, ∀ b ∈ strBytes t, b ≠ 34) :
    ∀ b ∈ strBytes (String.intercalate " " toks), b ≠ 34 := by
  induction toks with
  | nil => simp [String.intercalate_nil, strBytes]
  | cons t ts ih =>
    cases ts with
    | nil => simpa [String.intercalate_singleton] using h t List.mem_cons_self
    | cons u us =>
      rw [String.intercalate_cons_cons, strBytes_append, strBytes_append]; intro b hb
      rcases List.mem_append.mp hb with htu | hrest
      · rcases List.mem_append.mp htu with ht | hsp
        · exact h t List.mem_cons_self b ht
        · have : strBytes " " = [32] := by decide
          rw [this] at hsp; simp only [List.mem_singleton] at hsp; subst hsp; decide
      · exact ih (fun z hz => h z (List.mem_cons_of_mem t hz)) b hrest

private theorem splitOnSpaceNonEmpty_intercalate (t : String) (ts : List String)
    (h : ∀ u ∈ t :: ts, ∀ b ∈ strBytes u, b ≠ 32) :
    splitOnSpaceNonEmpty (strBytes (String.intercalate " " (t :: ts))) = (t :: ts).map strBytes := by
  induction ts generalizing t with
  | nil => rw [String.intercalate_singleton]; exact splitOnSpaceNonEmpty_no_space (strBytes t) (h t List.mem_cons_self)
  | cons u us ih =>
    have hsp : strBytes " " = [32] := by decide
    rw [String.intercalate_cons_cons, strBytes_append, strBytes_append, hsp, List.append_assoc]
    simp only [List.cons_append, List.nil_append]
    rw [splitOnSpaceNonEmpty_append_space (strBytes t) _ (h t List.mem_cons_self), ih u (fun z hz => h z (List.mem_cons_of_mem t hz))]; rfl

private theorem intercalate_strBytes_ne_nil (t : String) (ts : List String) (ht : strBytes t ≠ []) :
    strBytes (String.intercalate " " (t :: ts)) ≠ [] := by
  cases ts with
  | nil => simpa [String.intercalate_singleton] using ht
  | cons u us =>
    rw [String.intercalate_cons_cons, strBytes_append, strBytes_append]
    intro hnil; exact ht (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hnil).1).1

private theorem map_bytesToAscii_strBytes (l : List String) (h : ∀ u ∈ l, bytesToAscii (strBytes u) = u) :
    (l.map strBytes).map bytesToAscii = l := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, h u List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem u hz))]

private theorem parseJsonRow_jsonRow (dom : String) (v : Bool) (toks : List String)
    (hdom : (∀ b ∈ strBytes dom, b ≠ 34) ∧ bytesToAscii (strBytes dom) = dom)
    (htoks : ∀ t ∈ toks, ValidToken t) :
    parseJsonRow (jsonRow dom v toks) = some (dom, v, toks) := by
  have hpay_no_q : ∀ b ∈ strBytes (String.intercalate " " toks), b ≠ 34 :=
    intercalate_space_no_quote toks (fun t ht b hb => (htoks t ht).2.1 b hb |>.2)
  have hsplit : (splitOnSpace (strBytes (String.intercalate " " toks))).map bytesToAscii = toks := by
    cases toks with
    | nil => simp [String.intercalate_nil, strBytes, splitOnSpace]
    | cons t ts =>
      have hne := intercalate_strBytes_ne_nil t ts (htoks t List.mem_cons_self).1
      cases hcs : strBytes (String.intercalate " " (t :: ts)) with
      | nil => exact absurd hcs hne
      | cons b bs =>
        dsimp only [splitOnSpace]; rw [← hcs]
        rw [splitOnSpaceNonEmpty_intercalate t ts (fun u hu c hc => (htoks u hu).2.1 c hc |>.1)]
        exact map_bytesToAscii_strBytes (t :: ts) (fun u hu => (htoks u hu).2.2)
  unfold parseJsonRow jsonRow
  have hopen : strBytes "[\"" = [91, 34] := by decide
  have hmid1 : strBytes "\"," = [34, 44] := by decide
  have hmid2 : strBytes ",\"" = [44, 34] := by decide
  have hclose : strBytes "\"]" = [34, 93] := by decide
  have hbool : parseBoolBytes (strBytes (toString v) ++ 44 :: 34 ::
      (strBytes (String.intercalate " " toks) ++ 34 :: [93])) =
      some (v, 44 :: 34 :: (strBytes (String.intercalate " " toks) ++ 34 :: [93])) := by
    cases v with
    | false => have hb : strBytes (toString false) = [102, 97, 108, 115, 101] := (by decide); rw [hb]; rfl
    | true => have hb : strBytes (toString true) = [116, 114, 117, 101] := (by decide); rw [hb]; rfl
  have hbytes : strBytes ("[\"" ++ dom ++ "\"," ++ toString v ++ ",\"" ++ String.intercalate " " toks ++ "\"]") =
      91 :: 34 :: (strBytes dom ++ 34 :: 44 :: (strBytes (toString v) ++ 44 :: 34 ::
        (strBytes (String.intercalate " " toks) ++ 34 :: [93]))) := by
    simp only [strBytes_append, hopen, hmid1, hmid2, hclose, List.append_assoc, List.cons_append, List.nil_append]
  simp only [hbytes]; rw [takeUntilByte_append 34 (strBytes dom) _ hdom.1]
  simp only [hbool, takeUntilByte_append 34 (strBytes (String.intercalate " " toks)) _ hpay_no_q, hdom.2, hsplit]

private theorem digitChar_spec (d : Nat) (h : d < 10) :
    strBytes (String.ofList [Nat.digitChar d]) = [(48 + d).toUInt8] ∧
    parseDigitByte (48 + d).toUInt8 = some d ∧ (48 + d).toUInt8 ≠ 32 ∧ (48 + d).toUInt8 ≠ 34 ∧
    (0 < d → (48 + d).toUInt8 ≠ 48) ∧ Char.ofNat (48 + d).toUInt8.toNat = Nat.digitChar d := by
  match d with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide | _ + 10 => omega

private theorem toDigitsCore_isDigit :
    ∀ fuel n ds, (∀ c ∈ ds, ∃ d < 10, c = Nat.digitChar d) →
      ∀ c ∈ Nat.toDigitsCore 10 fuel n ds, ∃ d < 10, c = Nat.digitChar d
  | 0, _, _, hds, c, hc => hds c hc
  | k + 1, n, ds, hds, c, hc => by
    unfold Nat.toDigitsCore at hc; dsimp only at hc
    have hds' : ∀ ch ∈ Nat.digitChar (n % 10) :: ds, ∃ d < 10, ch = Nat.digitChar d := by
      intro ch hch; rcases List.mem_cons.mp hch with rfl | htail
      · exact ⟨n % 10, Nat.mod_lt n (by decide), rfl⟩
      · exact hds ch htail
    split at hc
    · exact hds' c hc
    · exact toDigitsCore_isDigit k (n / 10) (Nat.digitChar (n % 10) :: ds) hds' c hc

private theorem digitList_valid (cs : List Char) (h : ∀ c ∈ cs, ∃ d < 10, c = Nat.digitChar d) :
    (∀ b ∈ strBytes (String.ofList cs), b ≠ 32 ∧ b ≠ 34) ∧
    (strBytes (String.ofList cs)).map (fun b => Char.ofNat b.toNat) = cs := by
  induction cs with
  | nil => exact ⟨by decide, by decide⟩
  | cons c cs ih =>
    obtain ⟨d, hd, rfl⟩ := h c List.mem_cons_self
    have hsp := digitChar_spec d hd
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [strBytes_ofList_cons, hsp.1]
    refine ⟨?_, by simp only [List.cons_append, List.nil_append, List.map_cons, hsp.2.2.2.2.2, ih'.2]⟩
    intro b hb; simp only [List.cons_append, List.nil_append, List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact ⟨hsp.2.2.1, hsp.2.2.2.1⟩
    · exact ih'.1 b hrest

private theorem toDigitsCore_ne_nil_of_ds : ∀ fuel n ds, ds ≠ [] → Nat.toDigitsCore 10 fuel n ds ≠ []
  | 0, _, _, hds => hds
  | k + 1, n, ds, _ => by
    unfold Nat.toDigitsCore; dsimp only; split
    · exact List.cons_ne_nil _ _
    · exact toDigitsCore_ne_nil_of_ds k (n / 10) (Nat.digitChar (n % 10) :: ds) (List.cons_ne_nil _ _)

private theorem toDigitsCore_head_ne_zero :
    ∀ fuel n ds, 0 < n → n < fuel → ∃ d ds', d < 10 ∧ 0 < d ∧ Nat.toDigitsCore 10 fuel n ds = Nat.digitChar d :: ds'
  | 0, _, _, _, hlt => by omega
  | k + 1, n, ds, hpos, hlt => by
    unfold Nat.toDigitsCore; dsimp only; split
    · rename_i hdiv0; have hmod_pos : 0 < n % 10 := by have := Nat.div_add_mod n 10; omega
      exact ⟨n % 10, ds, Nat.mod_lt n (by decide), hmod_pos, rfl⟩
    · rename_i hdivne; exact toDigitsCore_head_ne_zero k (n / 10) (Nat.digitChar (n % 10) :: ds) (by omega) (by omega)

private theorem parseNatBytesAux_toDigitsCore :
    ∀ fuel n ds, n < fuel →
      parseNatBytesAux 0 (strBytes (String.ofList (Nat.toDigitsCore 10 fuel n ds))) =
        parseNatBytesAux n (strBytes (String.ofList ds))
  | 0, _, _, hlt => by omega
  | k + 1, n, ds, hlt => by
    unfold Nat.toDigitsCore; dsimp only; have hsp := digitChar_spec (n % 10) (Nat.mod_lt n (by decide))
    split
    · rename_i hdiv0; rw [strBytes_ofList_cons, hsp.1]
      simp only [List.cons_append, List.nil_append, parseNatBytesAux, hsp.2.1, Nat.zero_mul, Nat.zero_add]
      have heq : n % 10 = n := by have := Nat.div_add_mod n 10; omega
      rw [heq]
    · rename_i hdivne
      rw [parseNatBytesAux_toDigitsCore k (n / 10) (Nat.digitChar (n % 10) :: ds) (by omega), strBytes_ofList_cons, hsp.1]
      simp only [List.cons_append, List.nil_append, parseNatBytesAux, hsp.2.1]
      have hdm : n / 10 * 10 + n % 10 = n := by have := Nat.div_add_mod n 10; omega
      rw [hdm]

private theorem validToken_toString_nat (n : Nat) : ValidToken (toString n) := by
  have hdig : ∀ c ∈ Nat.toDigitsCore 10 (n + 1) n [], ∃ d < 10, c = Nat.digitChar d :=
    toDigitsCore_isDigit (n + 1) n [] (fun _ hc => False.elim (List.not_mem_nil hc))
  have hne_chars : Nat.toDigitsCore 10 (n + 1) n [] ≠ [] := by
    unfold Nat.toDigitsCore; dsimp only; split
    · exact List.cons_ne_nil _ _
    · exact toDigitsCore_ne_nil_of_ds n (n / 10) [Nat.digitChar (n % 10)] (List.cons_ne_nil _ _)
  have hdv := digitList_valid (Nat.toDigitsCore 10 (n + 1) n []) hdig
  change strBytes (String.ofList (Nat.toDigitsCore 10 (n + 1) n [])) ≠ [] ∧ _
  refine ⟨?_, hdv.1, congrArg String.ofList hdv.2⟩
  cases hcs : Nat.toDigitsCore 10 (n + 1) n [] with
  | nil => exact absurd hcs hne_chars
  | cons c cs =>
    obtain ⟨d, hd, rfl⟩ := hdig c (by rw [hcs]; exact List.mem_cons_self)
    rw [strBytes_ofList_cons, (digitChar_spec d hd).1]; exact List.cons_ne_nil _ _

private theorem parseNatToken_toString (n : Nat) : parseNatToken (toString n) = some n := by
  cases n with
  | zero => decide
  | succ k =>
    obtain ⟨d, ds', hd, hdpos, hcc⟩ := toDigitsCore_head_ne_zero (k + 2) (k + 1) [] (Nat.succ_pos k) (Nat.lt_succ_self _)
    have hsp := digitChar_spec d hd
    have haux := parseNatBytesAux_toDigitsCore (k + 2) (k + 1) [] (Nat.lt_succ_self _)
    rw [hcc, strBytes_ofList_cons, hsp.1] at haux
    have hbeq : ((48 + d).toUInt8 == 48) = false := beq_false_of_ne (hsp.2.2.2.2.1 hdpos)
    change parseNatToken (String.ofList (Nat.toDigitsCore 10 (k + 2) (k + 1) [])) = some (k + 1)
    rw [hcc]; unfold parseNatToken; rw [strBytes_ofList_cons, hsp.1]
    simp only [List.cons_append, List.nil_append, hbeq, Bool.false_eq_true, ↓reduceIte, hsp.2.1]
    simp only [List.cons_append, List.nil_append, parseNatBytesAux, hsp.2.1, Nat.zero_mul, Nat.zero_add] at haux
    have hempty : strBytes (String.ofList []) = [] := by decide
    rw [hempty] at haux; simpa [parseNatBytesAux] using haux

private theorem parseBoolToken_flag (b : Bool) : parseBoolToken (if b then "1" else "0") = some b := by cases b <;> rfl
private theorem parseOrdToken_orderingToken (o : Ordering) : parseOrdToken (orderingToken o) = some o := by cases o <;> rfl

private theorem parseExact_flatMap {α : Type} (p : List String → Option (α × List String)) (f : α → List String)
    (hp : ∀ x rest, p (f x ++ rest) = some (x, rest)) (xs : List α) (rest : List String) :
    parseExact p xs.length (xs.flatMap f ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.length_cons, List.flatMap_cons, List.append_assoc, parseExact, hp, ih]

private theorem parseExact_map {α : Type} (p : List String → Option (α × List String)) (g : α → String)
    (hp : ∀ x rest, p (g x :: rest) = some (x, rest)) (xs : List α) (rest : List String) :
    parseExact p xs.length (xs.map g ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.length_cons, List.map_cons, List.cons_append, parseExact, hp, ih]

private theorem parseNatHead_toString (x : Nat) (rest : List String) : parseNatHead (toString x :: rest) = some (x, rest) := by
  simp only [parseNatHead, parseNatToken_toString, Option.map_some]

private theorem parseBoolHead_flag (b : Bool) (rest : List String) : parseBoolHead ((if b then "1" else "0") :: rest) = some (b, rest) := by
  simp only [parseBoolHead, parseBoolToken_flag, Option.map_some]

private theorem parseNatList_tokens (xs : List Nat) (rest : List String) :
    parseNatList (natListTokens xs ++ rest) = some (xs, rest) := by
  simp only [natListTokens, List.cons_append, parseNatList, parseNatToken_toString]
  exact parseExact_map parseNatHead toString parseNatHead_toString xs rest

private theorem parseNatList_nil (xs : List Nat) : parseNatList (natListTokens xs) = some (xs, []) := by
  simpa using parseNatList_tokens xs []

private theorem parseExportRec_tokens (r : ExportRecord) (rest : List String) :
    parseExportRec (exportRecTokens r ++ rest) = some (r, rest) := by
  cases r with
  | nameStr _ _ _ => simp only [exportRecTokens, List.cons_append, List.nil_append, parseExportRec, parseNatToken_toString, parseBoolToken_flag]
  | exprConst _ _ us =>
    simp only [exportRecTokens, List.cons_append, List.nil_append, parseExportRec, parseNatToken_toString]
    have hnl := parseNatList_tokens us rest; unfold natListTokens at hnl; simp only [List.cons_append] at hnl; rw [hnl]
  | nameNum _ _ | levelSucc _ _ | levelParam _ _ | levelMax _ _ _ | levelIMax _ _ _
  | exprBVar _ _ | exprSort _ _ | exprApp _ _ _ | exprLam _ _ _ _ | exprForall _ _ _ _
  | exprLet _ _ _ _ _ | exprProj _ _ _ | exprMData _ _ =>
    simp only [exportRecTokens, List.cons_append, List.nil_append, parseExportRec, parseNatToken_toString]

private theorem parseArenaOp_tokens (op : ArenaOp) (rest : List String) :
    parseArenaOp (arenaOpTokens op ++ rest) = some (op, rest) := by
  cases op <;> simp only [arenaOpTokens, List.cons_append, List.nil_append, parseArenaOp, parseNatToken_toString]

private theorem validToken_natListTokens (xs : List Nat) : ∀ t ∈ natListTokens xs, ValidToken t := by
  intro t ht; simp only [natListTokens, List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | ⟨x, _, rfl⟩
  · exact validToken_toString_nat xs.length
  · exact validToken_toString_nat x

private theorem validToken_flag (b : Bool) : ValidToken (if b then "1" else "0") := by cases b <;> exact ⟨by decide, by decide, by decide⟩

private theorem validToken_exportRecTokens (r : ExportRecord) : ∀ t ∈ exportRecTokens r, ValidToken t := by
  cases r with
  | nameStr _ _ _ =>
    intro t ht; simp only [exportRecTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, by decide⟩
    · exact validToken_toString_nat _
    · exact validToken_toString_nat _
    · exact validToken_flag _
  | exprConst _ _ _ =>
    intro t ht; simp only [exportRecTokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ht
    rcases ht with (rfl | hrest) | ⟨_, _, rfl⟩
    · exact ⟨by decide, by decide, by decide⟩
    · rcases hrest with rfl | rfl | rfl <;> exact validToken_toString_nat _
    · exact validToken_toString_nat _
  | nameNum _ _ | levelSucc _ _ | levelParam _ _ | levelMax _ _ _ | levelIMax _ _ _
  | exprBVar _ _ | exprSort _ _ | exprApp _ _ _ | exprLam _ _ _ _ | exprForall _ _ _ _
  | exprLet _ _ _ _ _ | exprProj _ _ _ | exprMData _ _ =>
    intro t ht; simp only [exportRecTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | hrest; exact ⟨by decide, by decide, by decide⟩; rcases hrest with rfl | rfl | rfl | rfl | rfl <;> exact validToken_toString_nat _

private theorem validToken_arenaOpTokens (op : ArenaOp) : ∀ t ∈ arenaOpTokens op, ValidToken t := by
  cases op with
  | evict => intro t ht; simp only [arenaOpTokens, List.mem_singleton] at ht; subst ht; exact ⟨by decide, by decide, by decide⟩
  | expBVar _ | sesBVar _ | rollback _ =>
    intro t ht; simp only [arenaOpTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl; exact ⟨by decide, by decide, by decide⟩; exact validToken_toString_nat _
  | expApp _ _ | expLam _ _ | expForall _ _ | sesApp _ _ | sesLam _ _ | sesForall _ _ =>
    intro t ht; simp only [arenaOpTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | hrest; exact ⟨by decide, by decide, by decide⟩; rcases hrest with rfl | rfl <;> exact validToken_toString_nat _

theorem decodeRow_encodeCase (c : VectorCase) : decodeRow (encodeCase c) = some (expectedRow c) := by
  cases c with
  | dag maxIds recs =>
    unfold decodeRow encodeCase expectedRow; dsimp only
    have hrecs : parseExact parseExportRec recs.length (recs.flatMap exportRecTokens) = some (recs, []) := by
      simpa using parseExact_flatMap parseExportRec exportRecTokens parseExportRec_tokens recs []
    cases hrun : runExport (ExportState.init maxIds) recs with
    | none =>
      have htoks : ∀ t ∈ toString maxIds :: ["0", "0", "0"] ++ (toString recs.length :: recs.flatMap exportRecTokens), ValidToken t := by
        intro t ht; simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_flatMap] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | ⟨r, _, hr⟩
        · exact validToken_toString_nat _
        · exact ⟨by decide, by decide, by decide⟩
        · exact ⟨by decide, by decide, by decide⟩
        · exact ⟨by decide, by decide, by decide⟩
        · exact validToken_toString_nat _
        · exact validToken_exportRecTokens r t hr
      rw [parseJsonRow_jsonRow "dag" _ _ ⟨by decide, by decide⟩ htoks]
      have hzero : parseNatToken "0" = some 0 := by decide
      simp only [caseVerdict, hrun, Option.isSome_none, decodePayload, List.cons_append, List.nil_append, parseNatToken_toString, hzero, hrecs, Option.map_some]
    | some st =>
      have htoks : ∀ t ∈ toString maxIds :: [toString (st.namesLen - 1), toString (st.levelsLen - 1), toString st.exprsLen] ++
          (toString recs.length :: recs.flatMap exportRecTokens), ValidToken t := by
        intro t ht; simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_flatMap] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | ⟨r, _, hr⟩
        · exact validToken_toString_nat _
        · exact validToken_toString_nat _
        · exact validToken_toString_nat _
        · exact validToken_toString_nat _
        · exact validToken_toString_nat _
        · exact validToken_exportRecTokens r t hr
      rw [parseJsonRow_jsonRow "dag" _ _ ⟨by decide, by decide⟩ htoks]
      simp only [caseVerdict, hrun, Option.isSome_some, decodePayload, List.cons_append, List.nil_append, parseNatToken_toString, hrecs, Option.map_some]
  | natLimb raw =>
    unfold decodeRow encodeCase expectedRow
    have htoks : ∀ t ∈ natListTokens raw ++ natListTokens (trimLimbs raw), ValidToken t := by
      intro t ht; rcases List.mem_append.mp ht with h1 | h2
      · exact validToken_natListTokens raw t h1
      · exact validToken_natListTokens (trimLimbs raw) t h2
    rw [parseJsonRow_jsonRow "nat_limb" _ _ ⟨by decide, by decide⟩ htoks]
    simp [caseVerdict, decodePayload, parseNatList_tokens, parseNatList_nil]
  | natCmp a b =>
    unfold decodeRow encodeCase expectedRow
    have hord : ValidToken (orderingToken (cmpLimbs (trimLimbs a) (trimLimbs b))) := by
      cases cmpLimbs (trimLimbs a) (trimLimbs b) <;> exact ⟨by decide, by decide, by decide⟩
    have htoks : ∀ t ∈ orderingToken (cmpLimbs (trimLimbs a) (trimLimbs b)) :: natListTokens a ++ natListTokens b, ValidToken t := by
      intro t ht; simp only [List.cons_append, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | h1 | h2
      · exact hord
      · exact validToken_natListTokens a t h1
      · exact validToken_natListTokens b t h2
    rw [parseJsonRow_jsonRow "nat_cmp" _ _ ⟨by decide, by decide⟩ htoks]
    simp [caseVerdict, decodePayload, parseOrdToken_orderingToken, parseNatList_tokens, parseNatList_nil]
  | natAdd a b =>
    unfold decodeRow encodeCase expectedRow
    have htoks : ∀ t ∈ natListTokens a ++ natListTokens b ++ natListTokens (addLimbs limbBase a b), ValidToken t := by
      intro t ht; simp only [List.mem_append] at ht
      rcases ht with (h1 | h2) | h3
      · exact validToken_natListTokens a t h1
      · exact validToken_natListTokens b t h2
      · exact validToken_natListTokens (addLimbs limbBase a b) t h3
    rw [parseJsonRow_jsonRow "nat_add" _ _ ⟨by decide, by decide⟩ htoks]
    simp [caseVerdict, decodePayload, List.append_assoc, parseNatList_tokens, parseNatList_nil]
  | natDec digits =>
    unfold decodeRow encodeCase expectedRow
    rw [parseJsonRow_jsonRow "nat_dec" _ _ ⟨by decide, by decide⟩ (validToken_natListTokens digits)]
    simp [caseVerdict, decodePayload, parseNatList_nil]
  | arena ec sc ops =>
    unfold decodeRow encodeCase expectedRow
    let res := evalArenaTrace (DualArena.empty ec sc) ops
    have hlen : res.2.length = ops.length := evalArenaTrace_outcomes_length (DualArena.empty ec sc) ops
    have htoks : ∀ t ∈ [toString ec, toString sc, toString res.1.exportNodes.length,
        toString res.1.sessionNodes.length, toString ops.length] ++
        res.2.map (fun b => if b then "1" else "0") ++ ops.flatMap arenaOpTokens, ValidToken t := by
      intro t ht
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_flatMap] at ht
      rcases ht with (hnats | ⟨b, _, rfl⟩) | ⟨op, _, hop⟩
      · rcases hnats with rfl | rfl | rfl | rfl | rfl <;> exact validToken_toString_nat _
      · exact validToken_flag b
      · exact validToken_arenaOpTokens op t hop
    change decodeRow (jsonRow "arena" (caseVerdict (.arena ec sc ops))
      ([toString ec, toString sc, toString res.1.exportNodes.length,
        toString res.1.sessionNodes.length, toString ops.length] ++
        res.2.map (fun b => if b then "1" else "0") ++ ops.flatMap arenaOpTokens)) = _
    unfold decodeRow; rw [parseJsonRow_jsonRow "arena" _ _ ⟨by decide, by decide⟩ htoks]
    simp only [decodePayload, List.cons_append, List.nil_append, parseNatToken_toString]
    have hbools := parseExact_map parseBoolHead (fun b => if b then "1" else "0") parseBoolHead_flag res.2 (ops.flatMap arenaOpTokens)
    rw [hlen] at hbools; rw [hbools]
    have hops : parseExact parseArenaOp ops.length (ops.flatMap arenaOpTokens) = some (ops, []) := by
      simpa using parseExact_flatMap parseArenaOp arenaOpTokens parseArenaOp_tokens ops []
    simp [hops, caseVerdict, res]

private def stepRng (s : Nat) : Nat := (1664525 * s + 1013904223) % 4294967296
private def u64Max : Nat := limbBase - 1

private def dagFixtures : List VectorCase := [
  .dag 16 [.nameStr 1 0 false, .nameNum 2 1, .levelParam 1 1, .levelSucc 2 1, .levelMax 3 0 2,
    .levelIMax 4 2 3, .exprBVar 0 0, .exprSort 1 4, .exprConst 2 2 [1, 3], .exprApp 3 2 1,
    .exprLam 4 0 1 0, .exprForall 5 1 1 0, .exprLet 6 2 1 3 0, .exprProj 7 1 3, .exprMData 8 7],
  .dag 10 [.nameStr 1 1 false], .dag 10 [.nameStr 1 2 false], .dag 10 [.nameStr 2 0 false],
  .dag 10 [.nameStr 1 0 true], .dag 10 [.nameStr 1 0 false, .nameStr 1 0 false],
  .dag 10 [.nameNum 1 1], .dag 10 [.levelSucc 1 1], .dag 10 [.levelSucc 1 2],
  .dag 10 [.levelParam 1 0], .dag 10 [.levelParam 1 1], .dag 10 [.levelMax 1 0 1],
  .dag 10 [.levelIMax 1 1 0], .dag 10 [.levelSucc 2 0], .dag 10 [.levelSucc 1 0, .levelSucc 1 0],
  .dag 10 [.exprBVar 1 0], .dag 10 [.exprBVar 0 0, .exprBVar 0 1], .dag 10 [.exprSort 0 1],
  .dag 10 [.exprConst 0 0 []], .dag 10 [.exprConst 0 1 []],
  .dag 10 [.nameStr 1 0 false, .exprConst 0 1 [1]], .dag 10 [.exprApp 0 0 0],
  .dag 10 [.exprBVar 0 0, .exprApp 1 0 1], .dag 10 [.exprBVar 0 0, .exprApp 1 2 0],
  .dag 10 [.exprBVar 0 0, .exprLam 1 1 0 0], .dag 10 [.exprBVar 0 0, .exprLam 1 0 1 0],
  .dag 10 [.exprBVar 0 0, .exprForall 1 0 0 1], .dag 10 [.exprBVar 0 0, .exprLet 1 0 0 1 0],
  .dag 10 [.exprBVar 0 0, .exprProj 1 0 0], .dag 10 [.nameStr 1 0 false, .exprBVar 0 0, .exprProj 1 1 1],
  .dag 10 [.exprMData 0 0], .dag 3 [.nameStr 1 0 false, .levelSucc 1 0, .exprBVar 0 0, .exprBVar 1 1],
  .dag 3 [.nameStr 1 0 false, .levelSucc 1 0, .exprBVar 0 0]
]

private def natFixtures : List VectorCase := [
  .natLimb [], .natLimb [0], .natLimb [0, 0], .natLimb [1], .natLimb [1, 0],
  .natLimb [0, 1], .natLimb [0, 1, 0], .natLimb [u64Max], .natLimb [u64Max, 0, 0],
  .natLimb [0, u64Max, 1], .natLimb [0, u64Max, 1, 0],
  .natCmp [] [0, 0], .natCmp [0] [1], .natCmp [u64Max] [0, 1], .natCmp [u64Max, 0] [0, 1, 0],
  .natCmp [5, 1, 0] [4, 1], .natCmp [0, 0, 1] [u64Max, u64Max],
  .natAdd [] [], .natAdd [0, 0] [1, 0], .natAdd [u64Max] [1],
  .natAdd [u64Max, u64Max] [1], .natAdd [u64Max, 0, 1] [1, u64Max],
  .natDec [], .natDec [0], .natDec [0, 0], .natDec [0, 1], .natDec [1, 0],
  .natDec [9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
]

private def arenaFixtures : List VectorCase := [
  .arena 3 2 [.expBVar 0, .expBVar 1, .expApp 0 1, .expBVar 0, .expBVar 2, .sesBVar 2,
    .sesApp 2 3, .sesBVar 5, .sesBVar 0, .sesApp 2 3, .rollback 2, .rollback 4, .evict,
    .sesBVar 9, .sesApp 0 3, .evict],
  .arena 2 3 [.expBVar 0, .expApp 0 1, .expBVar 1, .sesApp 0 1, .sesLam 0 2, .sesForall 1 3,
    .sesBVar 9, .rollback 3, .sesForall 1 2, .rollback 2, .sesLam 0 1, .evict],
  .arena 2 0 [.expBVar 0, .expBVar 1, .sesBVar 0, .sesBVar 2, .evict],
  .arena 1 2 [.expBVar 0, .sesApp 0 1, .sesLam 0 0, .sesApp 0 1, .sesBVar 4, .evict, .sesLam 0 0, .evict]
]

private def seededDagCases (seed : Nat) : List VectorCase :=
  (List.range 8).flatMap fun n =>
    let s1 := stepRng (seed + n * 17 + 1); let s2 := stepRng s1
    let b0 := n * 7 + s1 % 7; let b1 := n * 11 + s2 % 11
    [ .dag 12 [.nameStr 1 0 false, .nameNum 2 1, .levelParam 1 1, .levelSucc 2 1, .levelMax 3 0 2,
        .exprBVar 0 b0, .exprSort 1 3, .exprConst 2 2 [1, 2], .exprApp 3 2 0,
        .exprLam 4 1 1 3, .exprLet 5 0 1 3 0, .exprBVar 6 b1],
      .dag 12 [.nameStr 1 0 false, .exprBVar 0 b0, .exprApp 1 0 (1 + n + s1 % 3)],
      .dag 4 [.nameStr 1 0 false, .levelParam 1 1, .exprBVar 0 b0, .exprSort 1 1, .exprApp 2 0 1] ]

private def seededNatCases (seed : Nat) : List VectorCase :=
  (List.range 8).flatMap fun n =>
    let s1 := stepRng (seed + n * 31 + 7); let s2 := stepRng s1; let s3 := stepRng s2
    let a := [(s1 * 4294967296 + s2) % limbBase, s3 % 17, 0]
    let b := [(s2 * 4294967296 + s3) % limbBase, s1 % 17]
    [.natLimb a, .natCmp a b, .natAdd a b]

private def seededArenaCases (seed : Nat) : List VectorCase :=
  (List.range 4).map fun n =>
    let s := stepRng (seed + n * 53 + 11)
    let k0 := s % 7; let k1 := (s / 7) % 7 + 8
    let k2 := (s / 49) % 7 + 16; let k3 := (s / 343) % 7 + 24
    .arena 3 2 [.expBVar k0, .expBVar k1, .expApp 0 1, .expBVar k2, .sesBVar k2, .sesApp 2 3,
      .sesBVar k3, .sesApp 2 3, .rollback 4, .sesLam 0 3, .rollback 2, .evict, .sesBVar k3, .sesForall 1 3, .evict]

def vectorCases (seed : Nat) : List VectorCase :=
  dagFixtures ++ natFixtures ++ arenaFixtures ++ seededDagCases seed ++ seededNatCases seed ++ seededArenaCases seed

def emitVectors (seed : Nat) : List String := (vectorCases seed).map encodeCase
def emitText (seed : Nat) : String := String.intercalate "\n" (emitVectors seed)

theorem emitVectors_length (seed : Nat) : (emitVectors seed).length = (vectorCases seed).length := List.length_map encodeCase
theorem emitVectors_mem_iff (seed : Nat) (row : String) : row ∈ emitVectors seed ↔ ∃ c ∈ vectorCases seed, encodeCase c = row := List.mem_map

theorem emitVectors_sound (seed : Nat) (row : String) (h : row ∈ emitVectors seed) :
    ∃ c ∈ vectorCases seed, decodeRow row = some (expectedRow c) ∧ (expectedRow c).verdict = caseVerdict c ∧ (expectedRow c).SemanticValid := by
  obtain ⟨c, hc, rfl⟩ := (emitVectors_mem_iff seed row).mp h
  exact ⟨c, hc, decodeRow_encodeCase c, expectedRow_verdict c, expectedRow_semanticValid c⟩

theorem emitVectors_all_decode (seed : Nat) : (emitVectors seed).all (fun row => (decodeRow row).isSome) = true := by
  rw [List.all_eq_true]; intro row hrow; obtain ⟨c, _, hdec, _, _⟩ := emitVectors_sound seed row hrow; rw [hdec]; rfl

theorem emitVectors_deterministic (s1 s2 : Nat) (h : s1 = s2) : emitVectors s1 = emitVectors s2 := congrArg emitVectors h
theorem emitText_deterministic (s1 s2 : Nat) (h : s1 = s2) : emitText s1 = emitText s2 := congrArg emitText h

end Proofseam.KCheck.Arena
