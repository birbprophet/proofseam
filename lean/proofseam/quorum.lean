import proofseam.binding

namespace Proofseam.Quorum

abbrev CheckerId := String

inductive CheckerVerdict where
  | accept | reject | timeout | error
deriving DecidableEq, Repr

structure CheckerSpec where
  id : CheckerId
  kernelFamily : String

structure CheckerResult where
  id : CheckerId
  verdict : CheckerVerdict
deriving DecidableEq

inductive LayerVerdict where
  | passed | failed | missing
deriving DecidableEq

inductive QuorumVerdict where
  | proven | rejected | disagreement | inconclusive
deriving DecidableEq, Repr

def SoundChecker {Artifact : Type} (Valid : Artifact → Prop)
    (reports : Artifact → List CheckerResult) (checker : CheckerSpec) : Prop :=
  ∀ artifact, ⟨checker.id, .accept⟩ ∈ reports artifact → Valid artifact

abbrev HasVote (req : List CheckerId) (res : List CheckerResult) (v : CheckerVerdict) :=
  ∃ c ∈ req, CheckerResult.mk c v ∈ res

abbrev Unanimous (req : List CheckerId) (res : List CheckerResult) :=
  req ≠ [] ∧ ∀ c ∈ req, CheckerResult.mk c .accept ∈ res ∧
    CheckerResult.mk c .reject ∉ res ∧ CheckerResult.mk c .timeout ∉ res ∧
    CheckerResult.mk c .error ∉ res

def evalQuorum (required : List CheckerId) (results : List CheckerResult) : QuorumVerdict :=
  if HasVote required results .reject then
    if HasVote required results .accept then .disagreement else .rejected
  else if Unanimous required results then .proven else .inconclusive

variable {req : List CheckerId} {res : List CheckerResult}

theorem proven_iff_unanimous : evalQuorum req res = .proven ↔ Unanimous req res := by
  unfold evalQuorum
  split
  · rename_i h
    obtain ⟨c, hc, hr⟩ := h
    have hn : ¬ Unanimous req res := fun u => (u.2 c hc).2.1 hr
    split <;> simp [hn]
  · simp

theorem quorum_sound_if_any_checker_sound {Artifact : Type} {Valid : Artifact → Prop}
    {reports : Artifact → List CheckerResult} {artifact : Artifact}
    (proven : evalQuorum req (reports artifact) = .proven)
    (sound : ∃ c : CheckerSpec, c.id ∈ req ∧ SoundChecker Valid reports c) :
    Valid artifact := by
  obtain ⟨c, hc, hs⟩ := sound
  exact hs artifact (((proven_iff_unanimous.mp proven).2 c.id hc).1)

theorem disagreement_never_proven {a b : CheckerId} (ha : a ∈ req) (hb : b ∈ req)
    (accept : CheckerResult.mk a .accept ∈ res) (reject : CheckerResult.mk b .reject ∈ res) :
    evalQuorum req res = .disagreement ∧ evalQuorum req res ≠ .proven := by
  rw [evalQuorum, ite_eq_left (show HasVote req res .reject from ⟨b, hb, reject⟩),
    ite_eq_left (show HasVote req res .accept from ⟨a, ha, accept⟩)]
  exact ⟨rfl, by decide⟩

theorem missing_or_timeout_never_proven {c : CheckerId} (hc : c ∈ req)
    (bad : (∀ r ∈ res, r.id ≠ c) ∨ CheckerResult.mk c .timeout ∈ res ∨
      CheckerResult.mk c .error ∈ res) : evalQuorum req res ≠ .proven := by
  intro h
  obtain ⟨ha, _, ht, he⟩ := (proven_iff_unanimous.mp h).2 c hc
  rcases bad with absent | timeout | err
  · exact absent _ ha rfl
  · exact ht timeout
  · exact he err

theorem empty_quorum_refused (results : List CheckerResult) :
    evalQuorum [] results ≠ .proven :=
  fun h => (proven_iff_unanimous.mp h).1 rfl

structure LayerChecks where
  primary : LayerVerdict
  vacuity : LayerVerdict
  mutantScore : Option Nat
  mutantFloor : Nat

abbrev LayerBPassed (checks : LayerChecks) :=
  checks.vacuity = .passed ∧ ∃ score ∈ checks.mutantScore.toList, checks.mutantFloor ≤ score

abbrev Independent (specs : List CheckerSpec) :=
  (specs.map CheckerSpec.id).Nodup ∧
    ∃ a ∈ specs, ∃ b ∈ specs, a.id ≠ b.id ∧ a.kernelFamily ≠ b.kernelFamily

def threeLayerVerdict (checks : LayerChecks) (specs : List CheckerSpec)
    (results : List CheckerResult) : QuorumVerdict :=
  if checks.primary = .passed ∧ LayerBPassed checks ∧ Independent specs then
    evalQuorum (specs.map CheckerSpec.id) results
  else .inconclusive

theorem threeLayerVerdict_sound {checks : LayerChecks} {specs : List CheckerSpec}
    (h : threeLayerVerdict checks specs res = .proven) :
    checks.primary = .passed ∧ LayerBPassed checks ∧
    evalQuorum (specs.map CheckerSpec.id) res = .proven ∧
    Unanimous (specs.map CheckerSpec.id) res ∧
    ∃ a ∈ specs, ∃ b ∈ specs, a.id ≠ b.id ∧ a.kernelFamily ≠ b.kernelFamily ∧
      CheckerResult.mk a.id .accept ∈ res ∧ CheckerResult.mk b.id .accept ∈ res := by
  unfold threeLayerVerdict at h
  split at h
  · rename_i gates
    obtain ⟨primary, gate, _, a, ha, b, hb, ids, families⟩ := gates
    have u := proven_iff_unanimous.mp h
    exact ⟨primary, gate, h, u, a, ha, b, hb, ids, families,
      (u.2 _ (List.mem_map_of_mem ha)).1, (u.2 _ (List.mem_map_of_mem hb)).1⟩
  · contradiction

def majorityVote (required : List CheckerId) (results : List CheckerResult) : Bool :=
  let voters := required.eraseDups
  2 * (voters.filter fun c => decide (CheckerResult.mk c .accept ∈ results)).length >
    voters.length

def exampleReports (valid : Bool) : List CheckerResult :=
  [⟨"a", .accept⟩, ⟨"b", .accept⟩, ⟨"c", if valid then .accept else .reject⟩]

theorem majority_vote_vs_unanimous_separation :
    let Valid := fun artifact : Bool => artifact = true
    let voters := ["a", "b", "c"]
    let results := exampleReports false
    ¬ Valid false ∧
    ¬ SoundChecker Valid exampleReports ⟨"a", "first"⟩ ∧
    ¬ SoundChecker Valid exampleReports ⟨"b", "second"⟩ ∧
    SoundChecker Valid exampleReports ⟨"c", "third"⟩ ∧
    CheckerResult.mk "c" .reject ∈ results ∧
    majorityVote voters results = true ∧ evalQuorum voters results = .disagreement := by
  refine ⟨by decide, fun h => ?_, fun h => ?_, ?_, by decide, by decide, by decide⟩
  · exact Bool.false_ne_true (h false (by decide))
  · exact Bool.false_ne_true (h false (by decide))
  · intro artifact
    cases artifact <;> decide

structure QuorumReceipt where
  moduleHash : String
  axiomSet : List String
  sortedCheckerDigests : List String
  verdict : QuorumVerdict
  sorted : sortedCheckerDigests.Pairwise (· ≤ ·)

private def verdictTag : QuorumVerdict → String
  | .proven => "proven"
  | .rejected => "rejected"
  | .disagreement => "disagreement"
  | .inconclusive => "inconclusive"

private theorem verdictTag_injective : Function.Injective verdictTag := by
  intro a b
  cases a <;> cases b <;> decide

def encodeQuorumReceipt (r : QuorumReceipt) : String :=
  Binding.pack [r.moduleHash, Binding.pack r.axiomSet, Binding.pack r.sortedCheckerDigests,
    verdictTag r.verdict]

theorem encodeQuorumReceipt_injective : Function.Injective encodeQuorumReceipt := by
  intro a b
  cases a
  cases b
  simp [encodeQuorumReceipt, Binding.pack_injective.eq_iff, verdictTag_injective.eq_iff]

end Proofseam.Quorum

namespace Proofseam.Quorum

def DEFAULT_NANODA_AXIOMS : List String := ["propext", "Classical.choice", "Quot.sound"]

structure AxiomPolicy where
  permittedAxioms : List String := DEFAULT_NANODA_AXIOMS
  unpermittedAxiomHardError : Bool := true

def evalAxiomQuorum (policy : AxiomPolicy) (reported : List String)
    (required : List CheckerId) (results : List CheckerResult) : QuorumVerdict :=
  if policy.unpermittedAxiomHardError = true ∧
      ∃ a ∈ reported, a ∉ policy.permittedAxioms then .rejected
  else evalQuorum required results

variable {policy : AxiomPolicy} {reported req : List String} {res : List CheckerResult}

theorem unpermitted_axiom_never_proven {a : String}
    (strict : policy.unpermittedAxiomHardError = true)
    (used : a ∈ reported) (denied : a ∉ policy.permittedAxioms) :
    evalAxiomQuorum policy reported req res = .rejected ∧
    evalAxiomQuorum policy reported req res ≠ .proven := by
  unfold evalAxiomQuorum
  rw [ite_eq_left ⟨strict, a, used, denied⟩]
  exact ⟨rfl, by decide⟩

theorem axiomQuorum_sound {Artifact : Type} {Valid : Artifact → Prop}
    {reports : Artifact → List CheckerResult} {artifact : Artifact}
    (proven : evalAxiomQuorum policy reported req (reports artifact) = .proven)
    (sound : ∃ c : CheckerSpec, c.id ∈ req ∧ SoundChecker Valid reports c) :
    Valid artifact ∧ (policy.unpermittedAxiomHardError = true →
      ∀ a ∈ reported, a ∈ policy.permittedAxioms) := by
  unfold evalAxiomQuorum at proven
  split at proven
  · contradiction
  · rename_i clean
    refine ⟨quorum_sound_if_any_checker_sound proven sound, ?_⟩
    intro strict a used
    by_cases allowed : a ∈ policy.permittedAxioms
    · exact allowed
    · exact False.elim (clean ⟨strict, a, used, allowed⟩)

end Proofseam.Quorum
