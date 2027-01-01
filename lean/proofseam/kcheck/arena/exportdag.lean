import proofseam.kcheck.jsoncodec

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
  have pick {c : Bool} {x : Option ExportState} (h : (if c then x else none) = some st') :
      c = true ∧ x = some st' := by cases c with | false => cases h | true => exact ⟨rfl, h⟩
  have cons {a n i : Nat} {l : List Nat} (e : i = n) (ha : a < n) (hl : ∀ c ∈ l, c < i) :
      ∀ c ∈ a :: l, c < i := List.forall_mem_cons.mpr ⟨e ▸ ha, hl⟩
  have nil {i : Nat} : ∀ c ∈ ([] : List Nat), c < i := fun _ hc => False.elim (List.not_mem_nil hc)
  obtain ⟨hcond, h⟩ := pick h
  have hid := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).2
  cases rec with
  | nameStr => exact cons hid (of_decide_eq_true (Bool.and_eq_true_iff.mp (pick h).1).1) nil
  | nameNum | levelSucc | exprMData => exact cons hid (of_decide_eq_true (pick h).1) nil
  | levelMax | levelIMax | exprApp => have k := of_decide_eq_true (pick h).1; exact cons hid k.1 (cons hid k.2 nil)
  | exprLam | exprForall => have k := of_decide_eq_true (pick h).1; exact cons hid k.2.1 (cons hid k.2.2 nil)
  | exprLet => have k := of_decide_eq_true (pick h).1; exact cons hid k.2.1 (cons hid k.2.2.1 (cons hid k.2.2.2 nil))
  | exprProj => exact cons hid (of_decide_eq_true (pick h).1).2.2 nil
  | _ => exact nil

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
  have pick {c : Bool} {x : Option ExportState} (h : (if c then x else none) = some st') :
      c = true ∧ x = some st' := by cases c with | false => cases h | true => exact ⟨rfl, h⟩
  have nil {P : Nat → Prop} : ∀ c ∈ ([] : List Nat), P c := fun _ hc => False.elim (List.not_mem_nil hc)
  have cons {P : Nat → Prop} {a : Nat} {l : List Nat} (ha : P a) (hl : ∀ c ∈ l, P c) :
      ∀ c ∈ a :: l, P c := List.forall_mem_cons.mpr ⟨ha, hl⟩
  obtain ⟨hcond, h⟩ := pick h
  have hm := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
  cases rec with
  | exprBVar => cases h; exact ⟨nil, nil, nil, nil, hm, rfl⟩
  | nameStr =>
    obtain ⟨k, h⟩ := pick h; cases h
    exact ⟨nil, cons (of_decide_eq_true (Bool.and_eq_true_iff.mp k).1) nil, nil, nil, hm, rfl⟩
  | exprConst =>
    obtain ⟨k, h⟩ := pick h; cases h; have k := Bool.and_eq_true_iff.mp k
    exact ⟨cons (of_decide_eq_true k.1) nil, nil, fun x hx => of_decide_eq_true (List.all_eq_true.mp k.2 x hx), nil, hm, rfl⟩
  | _ =>
    obtain ⟨k, h⟩ := pick h; cases h; have k := of_decide_eq_true k
    first
    | exact ⟨nil, cons k nil, nil, nil, hm, rfl⟩ | exact ⟨nil, nil, cons k nil, nil, hm, rfl⟩
    | exact ⟨cons k nil, nil, nil, nil, hm, rfl⟩ | exact ⟨nil, nil, nil, cons k nil, hm, rfl⟩
    | exact ⟨nil, nil, cons k.1 (cons k.2 nil), nil, hm, rfl⟩ | exact ⟨nil, nil, nil, cons k.1 (cons k.2 nil), hm, rfl⟩
    | exact ⟨nil, cons k.1 nil, nil, cons k.2.1 (cons k.2.2 nil), hm, rfl⟩
    | exact ⟨nil, cons k.1 nil, nil, cons k.2.1 (cons k.2.2.1 (cons k.2.2.2 nil)), hm, rfl⟩
    | exact ⟨cons ⟨k.1, k.2.1⟩ nil, nil, nil, cons k.2.2 nil, hm, rfl⟩

theorem stepExport_monotonic (st st' : ExportState) (rec : ExportRecord)
    (h : stepExport st rec = some st') :
    st.namesLen ≤ st'.namesLen ∧
    st.levelsLen ≤ st'.levelsLen ∧
    st.exprsLen ≤ st'.exprsLen ∧
    st'.usedIds = st.usedIds + 1 ∧
    st'.maxIds = st.maxIds := by
  have pick {c : Bool} {x : Option ExportState} (h : (if c then x else none) = some st') :
      c = true ∧ x = some st' := by cases c with | false => cases h | true => exact ⟨rfl, h⟩
  have h := (pick h).2
  cases rec <;> first | cases h | cases (pick h).2
  all_goals first
    | exact ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
    | exact ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_refl _, rfl, rfl⟩
    | exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_succ _, rfl, rfl⟩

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

end Proofseam.KCheck.Arena
