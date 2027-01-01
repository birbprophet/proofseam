import proofseam.kcheck.arena.limbarith

namespace Proofseam.KCheck.Arena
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
    tryInsertExport a node = (a, none) := by simp [tryInsertExport, h]

theorem insertSession_failed_unchanged (a : DualArena) (node : ArenaNode)
    (h : insertSession a node = none) :
    tryInsertSession a node = (a, none) := by simp [tryInsertSession, h]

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
        have hget := findIndex?_spec a.exportNodes node found hfind; simp only [hfind] at h; cases h
        exact ⟨hwf, by simp [DualArena.getNode, DualArena.allNodes, hsnil, hget], hsnil, rfl, rfl, fun _ _ => rfl⟩
      | none =>
        simp only [hfind] at h; split at h
        · rename_i hcap; cases h
          have hch_prop : ∀ c ∈ nodeChildren node, c < a.exportNodes.length := by
            unfold childrenLt at hch; simpa only [List.all_eq_true, decide_eq_true_eq] using hch
          refine ⟨⟨by simp only [List.length_append, List.length_singleton]; omega, hwf.2.1, ?_, fun j nd hj => by rw [hsnil] at hj; simp at hj⟩,
            by simp [DualArena.getNode, DualArena.allNodes, hsnil], hsnil, rfl, rfl,
            fun k hk => by simp only [DualArena.getNode, DualArena.allNodes, hsnil, List.append_nil]; exact List.getElem?_append_left hk⟩
          intro i nd hi
          by_cases hlt : i < a.exportNodes.length
          · rw [List.getElem?_append_left hlt] at hi; exact hwf.2.2.1 i nd hi
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
            have hi_eq : i = a.exportNodes.length := by
              cases hdiff : i - a.exportNodes.length with | zero => omega | succ _ => rw [hdiff] at hi; simp at hi
            subst hi_eq; simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact hch_prop
        · contradiction

theorem insertSession_preserves_wf (a a' : DualArena) (node : ArenaNode) (id : Nat)
    (hwf : a.WellFormed) (h : insertSession a node = some (a', id)) :
    a'.WellFormed ∧
    a'.getNode id = some node ∧
    a'.exportNodes = a.exportNodes ∧
    a'.exportCap = a.exportCap ∧
    a'.sessionCap = a.sessionCap ∧
    ∀ k < a.exportNodes.length + a.sessionNodes.length, a'.getNode k = a.getNode k := by
  unfold insertSession at h; dsimp only at h
  cases hch : childrenLt (a.exportNodes.length + a.sessionNodes.length) node with
  | false => simp [hch] at h
  | true =>
    simp only [hch, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hf1 : findIndex? a.exportNodes node with
    | some found =>
      have hget := findIndex?_spec a.exportNodes node found hf1
      have hlt : found < a.exportNodes.length := by
        cases Nat.lt_or_ge found a.exportNodes.length with
        | inl hlt => exact hlt | inr hge => rw [List.getElem?_eq_none hge] at hget; contradiction
      simp only [hf1] at h; cases h
      exact ⟨hwf, by rw [DualArena.getNode, DualArena.allNodes, List.getElem?_append_left hlt, hget], rfl, rfl, rfl, fun _ _ => rfl⟩
    | none =>
      simp only [hf1] at h
      cases hf2 : findIndex? a.sessionNodes node with
      | some j =>
        have hget := findIndex?_spec a.sessionNodes node j hf2; simp only [hf2] at h; cases h
        exact ⟨hwf, by rw [DualArena.getNode, DualArena.allNodes, List.getElem?_append_right (Nat.le_add_right a.exportNodes.length j), Nat.add_sub_cancel_left, hget], rfl, rfl, rfl, fun _ _ => rfl⟩
      | none =>
        simp only [hf2] at h; split at h
        · rename_i hcap; cases h
          have hch_prop : ∀ c ∈ nodeChildren node, c < a.exportNodes.length + a.sessionNodes.length := by
            unfold childrenLt at hch; simpa only [List.all_eq_true, decide_eq_true_eq] using hch
          refine ⟨⟨hwf.1, by simp only [List.length_append, List.length_singleton]; omega, hwf.2.2.1, ?_⟩, ?_, rfl, rfl, rfl, ?_⟩
          · intro j nd hj
            by_cases hlt : j < a.sessionNodes.length
            · rw [List.getElem?_append_left hlt] at hj; exact hwf.2.2.2 j nd hj
            · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hj
              have hj_eq : j = a.sessionNodes.length := by
                cases hdiff : j - a.sessionNodes.length with | zero => omega | succ _ => rw [hdiff] at hj; simp at hj
              subst hj_eq; simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; exact hch_prop
          · rw [DualArena.getNode, DualArena.allNodes, List.getElem?_append_right (Nat.le_add_right a.exportNodes.length a.sessionNodes.length),
              Nat.add_sub_cancel_left, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          · intro k hk; simp only [DualArena.getNode, DualArena.allNodes]
            by_cases hke : k < a.exportNodes.length
            · rw [List.getElem?_append_left hke, List.getElem?_append_left hke]
            · have hge := Nat.le_of_not_lt hke; rw [List.getElem?_append_right hge, List.getElem?_append_right hge]; exact List.getElem?_append_left (by omega)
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
  have _ := hexp; simp [insertSession, hch, hf1, hf2, hses]

theorem insertSession_cap_enforced (a : DualArena) (node : ArenaNode)
    (hcap : a.sessionCap ≤ a.sessionNodes.length)
    (hf1 : findIndex? a.exportNodes node = none)
    (hf2 : findIndex? a.sessionNodes node = none) :
    insertSession a node = none := by
  unfold insertSession; dsimp only
  cases childrenLt (a.exportNodes.length + a.sessionNodes.length) node with
  | false => simp | true => simp [hf1, hf2, Nat.not_lt_of_ge hcap]

theorem rollbackSession_preserves_export_ids (a a' : DualArena) (mark : Nat)
    (h : rollbackSession a mark = some a') :
    a'.exportNodes = a.exportNodes ∧
    a'.exportCap = a.exportCap ∧
    a'.sessionCap = a.sessionCap ∧
    (∀ id < a.exportNodes.length, a'.getNode id = a.getNode id) ∧
    (∀ id, mark ≤ id → a'.getNode id = none) := by
  unfold rollbackSession at h; split at h
  · rename_i hcond; cases h; simp only [decide_eq_true_eq] at hcond
    refine ⟨rfl, rfl, rfl, fun id hid => by simp only [DualArena.getNode, DualArena.allNodes, List.getElem?_append_left hid], fun id hid => ?_⟩
    simp only [DualArena.getNode, DualArena.allNodes]; apply List.getElem?_eq_none; simp only [List.length_append, List.length_take]; omega
  · contradiction

theorem rollbackSession_preserves_wf (a a' : DualArena) (mark : Nat)
    (hwf : a.WellFormed) (h : rollbackSession a mark = some a') :
    a'.WellFormed := by
  unfold rollbackSession at h; split at h
  · rename_i hcond; cases h; simp only [decide_eq_true_eq] at hcond
    refine ⟨hwf.1, by simp only [List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) hwf.2.1, hwf.2.2.1, fun j node hj => ?_⟩
    by_cases hlt : j < mark - a.exportNodes.length
    · rw [List.getElem?_take_of_lt hlt] at hj; exact hwf.2.2.2 j node hj
    · have hnone : (a.sessionNodes.take (mark - a.exportNodes.length))[j]? = none := by
        apply List.getElem?_eq_none; simp only [List.length_take]; omega
      rw [hnone] at hj; contradiction
  · contradiction

theorem rollbackSession_below_export_rejected (a : DualArena) (mark : Nat)
    (h : mark < a.exportNodes.length) :
    rollbackSession a mark = none := by
  unfold rollbackSession
  simp [decide_eq_false (show ¬ (a.exportNodes.length ≤ mark ∧ mark ≤ a.exportNodes.length + a.sessionNodes.length) by omega)]

theorem evictSession_eq_rollback (a : DualArena) :
    rollbackSession a a.exportNodes.length = some (evictSession a) := by
  unfold rollbackSession evictSession; simp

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
        (tryInsertSession a n).1.exportCap = a.exportCap ∧ (tryInsertSession a n).1.sessionCap = a.sessionCap := by
      unfold tryInsertSession
      cases h : insertSession a n with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some p =>
        unfold insertSession at h; dsimp only at h
        split at h; contradiction; split at h; cases h; exact ⟨rfl, rfl, rfl⟩
        split at h; cases h; exact ⟨rfl, rfl, rfl⟩; split at h; cases h; exact ⟨rfl, rfl, rfl⟩; contradiction
    have ih' := ih (tryInsertSession a n).1
    exact ⟨ih'.1.trans hstep.1, ih'.2.1.trans hstep.2.1, ih'.2.2.trans hstep.2.2⟩

theorem evictSession_exact_restore (a : DualArena) (ns : List ArenaNode)
    (hclean : a.sessionNodes = []) :
    rollbackSession (runSessionInserts a ns) a.exportNodes.length = some a := by
  have hp := runSessionInserts_preserves_export a ns
  have hrb := evictSession_eq_rollback (runSessionInserts a ns)
  rw [hp.1] at hrb; rw [hrb]; congr 1
  cases a with
  | mk en sn ec sc =>
    simp only at hclean; subst hclean; simp only [evictSession]
    have h1 := hp.1; have h2 := hp.2.1; have h3 := hp.2.2; simp only at h1 h2 h3; rw [h1, h2, h3]

theorem evictCacheAbove_no_dangling (limit : Nat) (cache : List (Option Nat)) :
    ∀ entry ∈ evictCacheAbove limit cache, ∀ target, entry = some target → target < limit := by
  intro entry hmem target heq; unfold evictCacheAbove at hmem
  obtain ⟨orig, _, horig⟩ := List.mem_map.mp hmem
  cases orig with
  | none => simp only at horig; rw [← horig] at heq; contradiction
  | some t =>
    simp only at horig; split at horig
    · rename_i hlt; rw [← horig] at heq; cases heq; exact hlt
    · rw [← horig] at heq; contradiction

end Proofseam.KCheck.Arena
