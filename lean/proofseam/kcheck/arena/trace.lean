import proofseam.kcheck.arena.dualarena

namespace Proofseam.KCheck.Arena
inductive ArenaOp where
  | expBVar (idx : Nat) | expApp (fnIdx argIdx : Nat) | expLam (tyIdx bodyIdx : Nat) | expForall (tyIdx bodyIdx : Nat)
  | sesBVar (idx : Nat) | sesApp (fnIdx argIdx : Nat) | sesLam (tyIdx bodyIdx : Nat) | sesForall (tyIdx bodyIdx : Nat)
  | rollback (mark : Nat) | evict
  deriving Repr

def stepArenaOp (a : DualArena) : ArenaOp → DualArena × Bool
  | .expBVar idx => let (a', r) := tryInsertExport a (.bvar idx); (a', r.isSome)
  | .expApp f x => let (a', r) := tryInsertExport a (.app f x); (a', r.isSome)
  | .expLam t b => let (a', r) := tryInsertExport a (.lam t b); (a', r.isSome)
  | .expForall t b => let (a', r) := tryInsertExport a (.forallE t b); (a', r.isSome)
  | .sesBVar idx => let (a', r) := tryInsertSession a (.bvar idx); (a', r.isSome)
  | .sesApp f x => let (a', r) := tryInsertSession a (.app f x); (a', r.isSome)
  | .sesLam t b => let (a', r) := tryInsertSession a (.lam t b); (a', r.isSome)
  | .sesForall t b => let (a', r) := tryInsertSession a (.forallE t b); (a', r.isSome)
  | .rollback mark => match rollbackSession a mark with | some a' => (a', true) | none => (a, false)
  | .evict => (evictSession a, true)

def evalArenaTrace (a : DualArena) : List ArenaOp → DualArena × List Bool
  | [] => (a, [])
  | op :: ops => let (a1, ok) := stepArenaOp a op; let (a2, rest) := evalArenaTrace a1 ops; (a2, ok :: rest)

theorem evalArenaTrace_outcomes_length (a : DualArena) (ops : List ArenaOp) :
    (evalArenaTrace a ops).2.length = ops.length := by
  induction ops generalizing a with | nil => rfl | cons op ops ih => unfold evalArenaTrace; simp only [List.length_cons, ih]

private theorem stepArenaOp_preserves_wf (a : DualArena) (op : ArenaOp) (hwf : a.WellFormed) :
    (stepArenaOp a op).1.WellFormed ∧
    (stepArenaOp a op).1.exportCap = a.exportCap ∧
    (stepArenaOp a op).1.sessionCap = a.sessionCap ∧
    ∀ id < a.exportNodes.length, (stepArenaOp a op).1.getNode id = a.getNode id := by
  cases op with
  | expBVar _ | expApp _ _ | expLam _ _ | expForall _ _ =>
    simp only [stepArenaOp, tryInsertExport]
    cases h : insertExport a _ with
    | none => exact ⟨hwf, rfl, rfl, fun _ _ => rfl⟩
    | some p => have hp := insertExport_preserves_wf a p.1 _ p.2 hwf h; exact ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  | sesBVar _ | sesApp _ _ | sesLam _ _ | sesForall _ _ =>
    simp only [stepArenaOp, tryInsertSession]
    cases h : insertSession a _ with
    | none => exact ⟨hwf, rfl, rfl, fun _ _ => rfl⟩
    | some p =>
      have hp := insertSession_preserves_wf a p.1 _ p.2 hwf h
      exact ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2.1, fun id hid => hp.2.2.2.2.2 id (Nat.lt_of_lt_of_le hid (Nat.le_add_right _ _))⟩
  | rollback mark =>
    simp only [stepArenaOp]
    cases h : rollbackSession a mark with
    | none => exact ⟨hwf, rfl, rfl, fun _ _ => rfl⟩
    | some a' => have hp := rollbackSession_preserves_export_ids a a' mark h; exact ⟨rollbackSession_preserves_wf a a' mark hwf h, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  | evict =>
    simp only [stepArenaOp]; have h := evictSession_eq_rollback a
    have hp := rollbackSession_preserves_export_ids a (evictSession a) a.exportNodes.length h
    exact ⟨rollbackSession_preserves_wf a (evictSession a) a.exportNodes.length hwf h, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩

private theorem stepArenaOp_export_len_le (a : DualArena) (op : ArenaOp) :
    a.exportNodes.length ≤ (stepArenaOp a op).1.exportNodes.length := by
  cases op with
  | expBVar _ | expApp _ _ | expLam _ _ | expForall _ _ =>
    simp only [stepArenaOp, tryInsertExport]
    cases h : insertExport a _ with
    | none => exact Nat.le_refl _
    | some p =>
      unfold insertExport at h; split at h; contradiction; split at h; contradiction
      split at h; cases h; exact Nat.le_refl _; split at h; cases h; simp; contradiction
  | sesBVar _ | sesApp _ _ | sesLam _ _ | sesForall _ _ =>
    simp only [stepArenaOp, tryInsertSession]
    cases h : insertSession a _ with
    | none => exact Nat.le_refl _
    | some p =>
      unfold insertSession at h; dsimp only at h
      split at h; contradiction; split at h; cases h; exact Nat.le_refl _
      split at h; cases h; exact Nat.le_refl _; split at h; cases h; exact Nat.le_refl _; contradiction
  | rollback mark =>
    simp only [stepArenaOp]
    cases h : rollbackSession a mark with
    | none => exact Nat.le_refl _ | some a' => rw [(rollbackSession_preserves_export_ids a a' mark h).1]; exact Nat.le_refl _
  | evict => simp [stepArenaOp, evictSession]

theorem evalArenaTrace_sound (a : DualArena) (ops : List ArenaOp) (hwf : a.WellFormed) :
    (evalArenaTrace a ops).1.WellFormed ∧
    (evalArenaTrace a ops).1.exportCap = a.exportCap ∧
    (evalArenaTrace a ops).1.sessionCap = a.sessionCap ∧
    ∀ id < a.exportNodes.length, (evalArenaTrace a ops).1.getNode id = a.getNode id := by
  induction ops generalizing a with
  | nil => exact ⟨hwf, rfl, rfl, fun _ _ => rfl⟩
  | cons op ops ih =>
    unfold evalArenaTrace; have hstep := stepArenaOp_preserves_wf a op hwf
    have hle := stepArenaOp_export_len_le a op; have ih' := ih (stepArenaOp a op).1 hstep.1
    refine ⟨ih'.1, ih'.2.1.trans hstep.2.1, ih'.2.2.1.trans hstep.2.2.1, fun id hid => ?_⟩
    rw [ih'.2.2.2 id (Nat.lt_of_lt_of_le hid hle), hstep.2.2.2 id hid]

inductive VectorCase where
  | dag (maxIds : Nat) (recs : List ExportRecord)
  | natLimb (raw : List Nat)
  | natCmp (a b : List Nat)
  | natAdd (a b : List Nat)
  | natDec (digits : List Nat)
  | arena (exportCap sessionCap : Nat) (ops : List ArenaOp)
  deriving Repr, Inhabited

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

end Proofseam.KCheck.Arena
