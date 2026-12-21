namespace Proofseam.Replay

abbrev ExecSemantics (Input Output : Type) := Input → Output

inductive SolverVerdict (Input : Type) where
  | proven
  | refuted (x : Input)
  | undecided

inductive ReplayOutcome where
  | confirmed_refutation
  | translation_mismatch
  | replay_unavailable

variable {Input Output : Type}

def reconcileRefutation (specSatisfied : Output → Bool)
    (exec : Option (ExecSemantics Input Output)) (verdict : SolverVerdict Input) :
    ReplayOutcome :=
  match verdict with
  | .proven | .undecided => .replay_unavailable
  | .refuted x =>
    match exec with
    | none => .replay_unavailable
    | some run =>
      match specSatisfied (run x) with
      | true => .translation_mismatch
      | false => .confirmed_refutation

def applyReplay (verdict : SolverVerdict Input) (outcome : ReplayOutcome) :
    SolverVerdict Input :=
  match outcome with
  | .translation_mismatch => .undecided
  | .confirmed_refutation =>
    match verdict with
    | .refuted x => .refuted x
    | .proven | .undecided => .undecided
  | .replay_unavailable =>
    match verdict with
    | .proven => .proven
    | .refuted _ | .undecided => .undecided

variable {specSatisfied : Output → Bool} {x : Input}
  {solverSemantics execSemantics : ExecSemantics Input Output}

theorem contradicted_refutation_is_mismatch (satisfied : specSatisfied (execSemantics x) = true) :
    reconcileRefutation specSatisfied (some execSemantics) (.refuted x) =
      .translation_mismatch := by
  dsimp only [reconcileRefutation]
  rw [satisfied]

theorem contradicted_refutation_never_confirmed
    (satisfied : specSatisfied (execSemantics x) = true) :
    reconcileRefutation specSatisfied (some execSemantics) (.refuted x) ≠
      .confirmed_refutation := by
  rw [contradicted_refutation_is_mismatch satisfied]
  intro h
  cases h

theorem contradicted_refutation_separates_semantics
    (violation : specSatisfied (solverSemantics x) = false)
    (satisfied : specSatisfied (execSemantics x) = true) :
    solverSemantics ≠ execSemantics := by
  intro same
  rw [same, satisfied] at violation
  cases violation

theorem concrete_violation_confirms (violation : specSatisfied (execSemantics x) = false) :
    reconcileRefutation specSatisfied (some execSemantics) (.refuted x) =
      .confirmed_refutation := by
  dsimp only [reconcileRefutation]
  rw [violation]

theorem unavailable_withdraws_refutation (spec : Output → Bool) (input : Input) :
    applyReplay (.refuted input) (reconcileRefutation spec none (.refuted input)) =
      .undecided := rfl

theorem refutation_never_proven (input : Input) (outcome : ReplayOutcome) :
    applyReplay (.refuted input) outcome ≠ .proven := by
  cases outcome <;> intro h <;> cases h

theorem mismatch_withdraws_refutation (verdict : SolverVerdict Input) :
    applyReplay verdict .translation_mismatch = .undecided := rfl

theorem mismatch_never_proven (verdict : SolverVerdict Input) :
    applyReplay verdict .translation_mismatch ≠ .proven := by
  rw [mismatch_withdraws_refutation]
  intro h
  cases h

theorem withdrawal_sound
    (violation : specSatisfied (solverSemantics x) = false)
    (satisfied : specSatisfied (execSemantics x) = true) :
    applyReplay (.refuted x)
      (reconcileRefutation specSatisfied (some execSemantics) (.refuted x)) = .undecided ∧
    solverSemantics ≠ execSemantics := by
  rw [contradicted_refutation_is_mismatch satisfied]
  exact ⟨mismatch_withdraws_refutation _,
    contradicted_refutation_separates_semantics violation satisfied⟩

end Proofseam.Replay
