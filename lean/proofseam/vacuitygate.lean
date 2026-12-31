namespace Proofseam.VacuityGate

universe u

inductive MutationOutcome where
  | killed | survived | timeout | error
deriving DecidableEq, Repr

inductive MutationClass where
  | negateConclusion | dropHypothesis | flipComparison | swapConstant
deriving DecidableEq, Repr

structure MutationSpec where
  target : String
  kind : MutationClass
  sourceHash : String
  mutantHash : String
deriving DecidableEq, Repr

structure MutationResult where
  spec : MutationSpec
  outcome : MutationOutcome
deriving DecidableEq, Repr

inductive VacuityVerdict where
  | sound | vacuous | inconclusive
deriving DecidableEq, Repr

abbrev AllKilled (required : List MutationSpec) (results : List MutationResult) :=
  (∃ m ∈ required, m.kind ≠ .negateConclusion) ∧
    (∀ m ∈ required, MutationResult.mk m .killed ∈ results) ∧
    ∀ r ∈ results, r.outcome = .killed

def evalVacuityGate (required : List MutationSpec) (results : List MutationResult) :
    VacuityVerdict :=
  if ∃ r ∈ results, r.outcome = .survived then .vacuous
  else if AllKilled required results then .sound else .inconclusive

variable {req : List MutationSpec} {res : List MutationResult} {m : MutationSpec}

theorem sound_iff_all_killed :
    evalVacuityGate req res = .sound ↔ AllKilled req res := by
  unfold evalVacuityGate
  split
  next h =>
    obtain ⟨r, hr, hs⟩ := h
    simp only [reduceCtorEq, false_iff]
    exact fun all => MutationOutcome.noConfusion (hs.symm.trans (all.2.2 r hr))
  next => split <;> simp_all <;> assumption

theorem negation_only_never_sound
    (only : ∀ m ∈ req, m.kind = .negateConclusion) :
    evalVacuityGate req res ≠ .sound := fun h =>
  let ⟨m, hm, hk⟩ := (sound_iff_all_killed.mp h).1
  hk (only m hm)

theorem empty_mutants_never_sound (results : List MutationResult) :
    evalVacuityGate [] results ≠ .sound :=
  negation_only_never_sound (fun _ hm => nomatch hm)

theorem survived_mutant_is_vacuous (required : List MutationSpec)
    (survived : MutationResult.mk m .survived ∈ res) :
    evalVacuityGate required res = .vacuous := by
  unfold evalVacuityGate
  exact ite_eq_left ⟨_, survived, rfl⟩

theorem timeout_or_error_never_sound {r : MutationResult} (hr : r ∈ res)
    (bad : r.outcome = .timeout ∨ r.outcome = .error) :
    evalVacuityGate req res ≠ .sound := by
  intro h
  rw [(sound_iff_all_killed.mp h).2.2 r hr] at bad
  rcases bad with h | h <;> contradiction

theorem missing_mutant_never_sound (hm : m ∈ req)
    (missing : ∀ r ∈ res, r.spec ≠ m) : evalVacuityGate req res ≠ .sound :=
  fun h => missing _ ((sound_iff_all_killed.mp h).2.1 m hm) rfl

theorem vacuity_gate_detects_trivial_proof {target original mutated : String}
    (typechecks : MutationResult.mk ⟨target, .negateConclusion, original, mutated⟩
      .survived ∈ res) :
    evalVacuityGate req res = .vacuous ∧ evalVacuityGate req res ≠ .sound := by
  simp [survived_mutant_is_vacuous req typechecks]

theorem refuted_conjunction_curries {premise claim : Prop} :
    ¬ (premise ∧ claim) ↔ (premise → ¬ claim) :=
  not_and

theorem refuted_conjunction_symmetric {left right : Prop} :
    ¬ (left ∧ right) ↔ ¬ (right ∧ left) :=
  ⟨fun h k => h ⟨k.2, k.1⟩, fun h k => h ⟨k.2, k.1⟩⟩

theorem unsatisfiable_conjunct_refutes_any_partner {premise : Prop} :
    ¬ premise ↔ ∀ claim : Prop, ¬ (premise ∧ claim) ∧ ¬ (claim ∧ premise) :=
  ⟨fun h _ => ⟨fun k => h k.1, fun k => h k.2⟩, fun h hp => (h True).1 ⟨hp, trivial⟩⟩

theorem refuted_exists_curries {α : Sort u} {premise claim : α → Prop} :
    (¬ ∃ x, premise x ∧ claim x) ↔ ∀ x, premise x → ¬ claim x :=
  ⟨fun h x hp hc => h ⟨x, hp, hc⟩, fun h ⟨x, hp, hc⟩ => h x hp hc⟩

def acceptsPremises (premises hypotheses : Nat) (unconditioned : Bool) : Bool :=
  premises == 0 || (hypotheses > 0 && !unconditioned)

theorem listed_premises_are_conditioned {premises hypotheses : Nat} {unconditioned : Bool}
    (listed : 0 < premises) (accepted : acceptsPremises premises hypotheses unconditioned) :
    0 < hypotheses ∧ unconditioned = false := by
  simpa [acceptsPremises, Nat.ne_of_gt listed] using accepted

end Proofseam.VacuityGate
