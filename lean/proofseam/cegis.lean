namespace Proofseam.Cegis

structure SeamState where
  candidates : Nat
  rounds : Nat
  maxRounds : Nat
  sealed : Bool
  receiptDigest : Option Nat
  counterexamples : Nat

inductive Action where
  | narrow (remaining : Nat)
  | seal (digest : Nat)
  | reject

inductive Step (s : SeamState) : Action → SeamState → Prop where
  | narrow (n : Nat) (active : s.sealed = false) (budget : s.rounds < s.maxRounds)
      (positive : 0 < n) (smaller : n < s.candidates) :
      Step s (.narrow n) { s with candidates := n, rounds := s.rounds + 1 }
  | seal (d : Nat) (active : s.sealed = false) (unique : s.candidates = 1)
      (clear : s.counterexamples = 0) :
      Step s (.seal d) { s with sealed := true, receiptDigest := some d }
  | reject (active : s.sealed = false) (pending : 0 < s.candidates) :
      Step s .reject { s with candidates := 0, counterexamples := s.counterexamples + 1 }

inductive Reach (s : SeamState) : SeamState → Prop where
  | refl : Reach s s
  | tail {t u : SeamState} {a : Action} : Reach s t → Step t a u → Reach s u

variable {s t u : SeamState} {a : Action} {n d : Nat}

theorem Reach.trans (h : Reach s t) (g : Reach t u) : Reach s u := by
  induction g with
  | refl => exact h
  | tail _ step ih => exact ih.tail step

theorem sealed_no_step (hs : s.sealed = true) : ¬ Step s a t := by
  intro h
  cases h <;> simp_all

theorem permanent_seal (h : Reach s t) (hs : s.sealed = true) : t = s := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact False.elim (sealed_no_step (ih.symm ▸ hs) step)

theorem receipt_permanent (h : Reach s t) (hs : s.sealed = true) :
    t.sealed = true ∧ t.receiptDigest = s.receiptDigest := by
  rw [permanent_seal h hs]
  exact ⟨hs, rfl⟩

theorem candidates_nonincreasing (h : Reach s t) : t.candidates ≤ s.candidates := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ step ih =>
    cases step with
    | narrow _ _ _ _ lt => exact Nat.le_trans (Nat.le_of_lt lt) ih
    | «seal» => exact ih
    | reject => exact Nat.zero_le _

theorem rounds_nondecreasing (h : Reach s t) : s.rounds ≤ t.rounds := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ step ih =>
    cases step with
    | narrow => exact Nat.le_succ_of_le ih
    | «seal» | reject => exact ih

theorem maxRounds_preserved (h : Reach s t) : t.maxRounds = s.maxRounds := by
  induction h with
  | refl => rfl
  | tail _ step ih => cases step <;> exact ih

theorem rounds_bounded (h : Reach s t) (bound : s.rounds ≤ s.maxRounds) :
    t.rounds ≤ t.maxRounds := by
  induction h with
  | refl => exact bound
  | tail _ step ih =>
    cases step with
    | narrow _ _ budget => exact budget
    | «seal» | reject => exact ih

theorem counterexamples_nondecreasing (h : Reach s t) :
    s.counterexamples ≤ t.counterexamples := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ step ih =>
    cases step with
    | reject => exact Nat.le_succ_of_le ih
    | narrow | «seal» => exact ih

theorem rounds_cost_candidates (h : Reach s t) :
    t.candidates + t.rounds ≤ s.candidates + s.rounds := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ step ih => cases step <;> dsimp <;> omega

def rank (s : SeamState) : Nat × Nat := (if s.sealed then 0 else 1, s.candidates)

theorem step_decreases (h : Step s a t) : Prod.Lex Nat.lt Nat.lt (rank t) (rank s) := by
  cases h with
  | narrow _ _ _ _ lt => exact Prod.Lex.right _ lt
  | reject _ pos => exact Prod.Lex.right _ pos
  | «seal» _ active =>
    unfold rank
    rw [active]
    exact Prod.Lex.left _ _ (Nat.zero_lt_succ 0)

theorem step_wellFounded : WellFounded (fun t s => ∃ a, Step s a t) := by
  apply Subrelation.wf _ (InvImage.wf rank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  rintro _ _ ⟨_, h⟩
  exact step_decreases h

theorem seal_sound (h : Reach s t) (active : s.sealed = false) (done : t.sealed = true) :
    t.candidates = 1 ∧ t.counterexamples = 0 ∧ t.receiptDigest.isSome = true := by
  cases h with
  | refl => simp [active] at done
  | tail _ step =>
    cases step with
    | «seal» _ _ unique clear => exact ⟨unique, clear, rfl⟩
    | narrow _ openState | reject openState => simp [openState] at done

theorem counterexamples_prevent_sealing (h : Reach s t) (active : s.sealed = false)
    (bad : 0 < s.counterexamples) : t.sealed = false := by
  cases done : t.sealed with
  | false => rfl
  | true =>
    have clear := (seal_sound h active done).2.1
    have mono := counterexamples_nondecreasing h
    omega

theorem no_seal_with_counterexamples (bad : 0 < s.counterexamples) :
    ¬ Step s (.seal d) t := by
  intro h
  cases h
  omega

theorem seal_enabled_iff : (∃ t, Step s (.seal d) t) ↔
    s.sealed = false ∧ s.candidates = 1 ∧ s.counterexamples = 0 := by
  constructor
  · rintro ⟨_, h⟩
    cases h with
    | «seal» _ active unique clear => exact ⟨active, unique, clear⟩
  · rintro ⟨active, unique, clear⟩
    exact ⟨_, .seal d active unique clear⟩

theorem no_ambiguous_seal (many : 1 < s.candidates) : ¬ Step s (.seal d) t := by
  intro h
  cases h
  omega

inductive ReachN : Nat → SeamState → SeamState → Prop where
  | refl (s : SeamState) : ReachN 0 s s
  | tail {k : Nat} {s t u : SeamState} {a : Action} : ReachN k s t → Step t a u →
      ReachN (k + 1) s u

theorem reach_iff_reachN : Reach s t ↔ ∃ k, ReachN k s t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .refl _⟩
    | tail _ step ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, hk.tail step⟩
  · rintro ⟨k, h⟩
    induction h with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail step

theorem step_rounds (h : Step s a t) : t.rounds ≤ s.rounds + 1 := by
  cases h <;> dsimp <;> omega

theorem sealing_keeps_rounds (h : Step s a t) (active : s.sealed = false)
    (done : t.sealed = true) : t.rounds = s.rounds := by
  cases h with
  | «seal» => rfl
  | narrow | reject => exact absurd (active.symm.trans done) Bool.false_ne_true

theorem reachN_rounds {k : Nat} (h : ReachN k s t) : t.rounds ≤ s.rounds + k := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ step ih => have := step_rounds step; omega

def stage (k i : Nat) : SeamState := ⟨k - i + 1, i, k, false, none, 0⟩

theorem reach_stage (k i : Nat) (bound : i ≤ k) : Reach (stage k 0) (stage k i) := by
  induction i with
  | zero => exact .refl
  | succ i ih =>
    exact (ih (by omega)).tail (.narrow (k - (i + 1) + 1) rfl bound
      (Nat.zero_lt_succ _) (by simp only [stage]; omega))

def completed (k d : Nat) : SeamState := ⟨1, k, k, true, some d, 0⟩

theorem reach_completed (k d : Nat) : Reach (stage k 0) (completed k d) := by
  have h := reach_stage k k (Nat.le_refl _)
  simp only [stage, Nat.sub_self] at h
  exact h.tail (.seal d rfl rfl rfl)

theorem five_rounds :
    Reach ⟨6, 0, 5, false, none, 0⟩ (completed 5 42) ∧
    (∀ k, ReachN k ⟨6, 0, 5, false, none, 0⟩ (completed 5 42) → 5 < k) ∧
    ∀ t, Reach (completed 5 42) t → t = completed 5 42 := by
  refine ⟨reach_completed 5 42, fun k h => ?_, fun _ h => permanent_seal h rfl⟩
  cases h with
  | @tail j _ mid _ _ prev step =>
    have active : mid.sealed = false := by
      cases hs : mid.sealed with
      | false => rfl
      | true => exact absurd step (sealed_no_step hs)
    have last := sealing_keeps_rounds step active rfl
    have bound := reachN_rounds prev
    dsimp [completed] at last bound
    omega

theorem blocked_seals (d : Nat) (t : SeamState) :
    ¬ Step ⟨1, 0, 5, false, none, 1⟩ (.seal d) t ∧
    ¬ Step ⟨2, 0, 5, false, none, 0⟩ (.seal d) t :=
  ⟨no_seal_with_counterexamples (by decide), no_ambiguous_seal (by decide)⟩

end Proofseam.Cegis
