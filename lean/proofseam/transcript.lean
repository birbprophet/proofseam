import proofseam.morphism
import proofseam.binding

namespace Proofseam.Transcript

open Proofseam.Morphism

inductive EventSource where
  | untrustedAi | kernelVerified | humanAcknowledged
  deriving DecidableEq, Repr

inductive HumanVerdict where
  | intended | regression
  deriving DecidableEq, Repr

inductive ClaimStatus where
  | unverified | inconclusive | proven | refuted
  deriving DecidableEq, Repr

structure WitnessRecord where
  claimHash : String
  input : String
  beforeOutcome : String
  afterOutcome : String
  verdict : HumanVerdict
  deriving DecidableEq, Repr

structure TranscriptEvent extends WitnessRecord where
  source : EventSource
  status : ClaimStatus
  deriving DecidableEq, Repr

abbrev Transcript := List TranscriptEvent

def stripUntrusted (t : Transcript) : Transcript :=
  t.filter (fun e => e.source != .untrustedAi)

def projectStatus (t : Transcript) (c : String) : ClaimStatus :=
  (stripUntrusted t).foldl (fun status e =>
    if e.source = .kernelVerified ∧ e.claimHash = c then e.status else status) .unverified

def acknowledgedWitnesses (t : Transcript) : List WitnessRecord :=
  (stripUntrusted t).filterMap fun e =>
    if e.source = .humanAcknowledged then some e.toWitnessRecord else none

theorem untrustedAi_noninterference (t : Transcript) (c : String) :
    projectStatus (stripUntrusted t) c = projectStatus t c ∧
    acknowledgedWitnesses (stripUntrusted t) = acknowledgedWitnesses t := by
  simp [projectStatus, acknowledgedWitnesses, stripUntrusted, List.filter_filter]

theorem untrustedAi_insert (t₁ t₂ : Transcript) (e : TranscriptEvent) (c : String)
    (h : e.source = .untrustedAi) :
    projectStatus (t₁ ++ [e] ++ t₂) c = projectStatus (t₁ ++ t₂) c ∧
    acknowledgedWitnesses (t₁ ++ [e] ++ t₂) = acknowledgedWitnesses (t₁ ++ t₂) := by
  simp [projectStatus, acknowledgedWitnesses, stripUntrusted, h]

theorem untrustedAi_replace (t₁ t₂ : Transcript) (e e' : TranscriptEvent) (c : String)
    (h : e.source = .untrustedAi) (h' : e'.source = .untrustedAi) :
    projectStatus (t₁ ++ [e] ++ t₂) c = projectStatus (t₁ ++ [e'] ++ t₂) c ∧
    acknowledgedWitnesses (t₁ ++ [e] ++ t₂) = acknowledgedWitnesses (t₁ ++ [e'] ++ t₂) := by
  have a := untrustedAi_insert t₁ t₂ e c h
  have b := untrustedAi_insert t₁ t₂ e' c h'
  exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

theorem untrustedAi_cannot_mint_proven (t : Transcript) (c : String)
    (h : ∀ e ∈ t, e.source = .untrustedAi) : projectStatus t c ≠ .proven := by
  have empty : stripUntrusted t = [] :=
    List.filter_eq_nil_iff.mpr fun e he => by simp [h e he]
  simp [projectStatus, empty]

theorem untrustedAi_list_noninterference (pre mid suf : Transcript) (c : String)
    (h : ∀ e ∈ mid, e.source = .untrustedAi) :
    projectStatus (pre ++ mid ++ suf) c = projectStatus (pre ++ suf) c ∧
    acknowledgedWitnesses (pre ++ mid ++ suf) = acknowledgedWitnesses (pre ++ suf) := by
  have empty : stripUntrusted mid = [] :=
    List.filter_eq_nil_iff.mpr fun e he => by simp [h e he]
  have strip : stripUntrusted (pre ++ mid ++ suf) = stripUntrusted (pre ++ suf) := by
    simp only [stripUntrusted, List.filter_append] at empty ⊢
    rw [empty, List.append_nil]
  exact ⟨by simp only [projectStatus, strip], by simp only [acknowledgedWitnesses, strip]⟩

theorem untrustedAi_list_replace (pre mid mid' suf : Transcript) (c : String)
    (h : ∀ e ∈ mid, e.source = .untrustedAi) (h' : ∀ e ∈ mid', e.source = .untrustedAi) :
    projectStatus (pre ++ mid ++ suf) c = projectStatus (pre ++ mid' ++ suf) c ∧
    acknowledgedWitnesses (pre ++ mid ++ suf) = acknowledgedWitnesses (pre ++ mid' ++ suf) := by
  have a := untrustedAi_list_noninterference pre mid suf c h
  have b := untrustedAi_list_noninterference pre mid' suf c h'
  exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

def kernelProvenEvent : TranscriptEvent where
  claimHash := "c"
  input := "x"
  beforeOutcome := "0"
  afterOutcome := "1"
  verdict := .intended
  source := .kernelVerified
  status := .proven

theorem kernelVerified_mints_proven :
    projectStatus [kernelProvenEvent] "c" = .proven ∧
    projectStatus [{ kernelProvenEvent with source := .untrustedAi }] "c" = .unverified ∧
    projectStatus [kernelProvenEvent] "d" = .unverified ∧
    acknowledgedWitnesses [{ kernelProvenEvent with source := .humanAcknowledged }] =
      [kernelProvenEvent.toWitnessRecord] := by
  decide

theorem acknowledged_witness_monotone (t suffix : Transcript) (w : WitnessRecord)
    (h : w ∈ acknowledgedWitnesses t) : w ∈ acknowledgedWitnesses (t ++ suffix) := by
  have append : acknowledgedWitnesses (t ++ suffix) =
      acknowledgedWitnesses t ++ acknowledgedWitnesses suffix := by
    simp only [acknowledgedWitnesses, stripUntrusted, List.filter_append, List.filterMap_append]
  rw [append]
  exact List.mem_append_left _ h

private def sourceTag : EventSource → String
  | .untrustedAi => "untrusted-ai"
  | .kernelVerified => "kernel-verified"
  | .humanAcknowledged => "human-acknowledged"

private def statusTag : ClaimStatus → String
  | .unverified => "unverified"
  | .inconclusive => "inconclusive"
  | .proven => "proven"
  | .refuted => "refuted"

private def verdictTag : HumanVerdict → String
  | .intended => "intended"
  | .regression => "regression"

def encodeEvent (e : TranscriptEvent) : String :=
  [sourceTag e.source, e.claimHash, statusTag e.status, e.input, e.beforeOutcome,
    e.afterOutcome, verdictTag e.verdict].foldr Binding.frame ""

theorem encodeEvent_injective : Function.Injective encodeEvent := by
  have src : Function.Injective sourceTag := by
    intro a b; cases a <;> cases b <;> simp [sourceTag]
  have st : Function.Injective statusTag := by
    intro a b; cases a <;> cases b <;> simp [statusTag]
  have v : Function.Injective verdictTag := by
    intro a b; cases a <;> cases b <;> simp [verdictTag]
  rintro ⟨⟨_, _, _, _, _⟩, _, _⟩ ⟨⟨_, _, _, _, _⟩, _, _⟩
  simp only [encodeEvent, List.foldr, Binding.frame_eq, src.eq_iff, st.eq_iff, v.eq_iff]
  rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
  rfl

private def chain (previous : String) : Transcript → List String
  | [] => []
  | e :: es =>
    let link := Binding.frame previous (encodeEvent e)
    link :: chain link es

def encodeTranscript : Transcript → List String := chain ""

theorem encodeTranscript_injective : Function.Injective encodeTranscript := by
  suffices ∀ prev, Function.Injective (chain prev) from this ""
  intro prev xs
  induction xs generalizing prev with
  | nil => intro ys; cases ys <;> simp [chain]
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => simp [chain]
    | cons y ys =>
      simp only [chain, List.cons.injEq]
      rintro ⟨head, tail⟩
      have eq := encodeEvent_injective (Binding.frame_eq.mp head).2
      subst y
      exact ⟨rfl, ih _ tail⟩

theorem transcript_tamper_evidence (t : Transcript) (i : Nat) (e : TranscriptEvent)
    (hi : i < t.length) (changed : e ≠ t[i]) :
    encodeTranscript (t.set i e) ≠ encodeTranscript t := by
  intro h
  have same := congrArg (fun xs : Transcript => xs[i]?) (encodeTranscript_injective h)
  rw [List.getElem?_set_self hi, List.getElem?_eq_getElem hi] at same
  exact changed (Option.some.inj same)

def chainHashes (H : String → String → String) : String → Transcript → List String
  | _, [] => []
  | prev, e :: es => H prev (encodeEvent e) :: chainHashes H (H prev (encodeEvent e)) es

private theorem chainHashes_diverge (H : String → String → String)
    (hH : Function.Injective fun p : String × String => H p.1 p.2) (t : Transcript) :
    ∀ prev prev', prev ≠ prev' → ∀ j < t.length,
      (chainHashes H prev t)[j]? ≠ (chainHashes H prev' t)[j]? := by
  induction t with
  | nil => intro _ _ _ j hj; simp at hj
  | cons x xs ih =>
    intro prev prev' ne j hj
    have link : H prev (encodeEvent x) ≠ H prev' (encodeEvent x) := fun h =>
      ne (congrArg Prod.fst (@hH (prev, encodeEvent x) (prev', encodeEvent x) h))
    cases j with
    | zero => simpa [chainHashes] using link
    | succ k =>
      simp only [chainHashes, List.getElem?_cons_succ]
      exact ih _ _ link k (by simpa using hj)

theorem chainHashes_tamper_propagates (H : String → String → String)
    (hH : Function.Injective fun p : String × String => H p.1 p.2) (init : String)
    (t : Transcript) (i : Nat) (e : TranscriptEvent) (hi : i < t.length) (changed : e ≠ t[i]) :
    ∀ j, i ≤ j → j < t.length →
      (chainHashes H init (t.set i e))[j]? ≠ (chainHashes H init t)[j]? := by
  induction t generalizing init i with
  | nil => simp at hi
  | cons x xs ih =>
    intro j hij hj
    cases i with
    | zero =>
      have ne : e ≠ x := changed
      have link : H init (encodeEvent e) ≠ H init (encodeEvent x) := fun h =>
        ne (encodeEvent_injective
          (congrArg Prod.snd (@hH (init, encodeEvent e) (init, encodeEvent x) h)))
      cases j with
      | zero => simpa [chainHashes] using link
      | succ k =>
        simp only [List.set_cons_zero, chainHashes, List.getElem?_cons_succ]
        exact chainHashes_diverge H hH xs _ _ link k (by simpa using hj)
    | succ k =>
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [List.set_cons_succ, chainHashes, List.getElem?_cons_succ]
      exact ih _ k (by simpa using hi) changed j (by omega) (by simpa using hj)

private theorem chain_eq_chainHashes (prev : String) (t : Transcript) :
    chain prev t = chainHashes Binding.frame prev t := by
  induction t generalizing prev with
  | nil => rfl
  | cons x xs ih => simp only [chain, chainHashes, ih]

theorem encodeTranscript_tamper_propagates (t : Transcript) (i : Nat) (e : TranscriptEvent)
    (hi : i < t.length) (changed : e ≠ t[i]) :
    ∀ j, i ≤ j → j < t.length →
      (encodeTranscript (t.set i e))[j]? ≠ (encodeTranscript t)[j]? := by
  have hH : Function.Injective fun p : String × String => Binding.frame p.1 p.2 := by
    intro p q h
    exact Prod.ext_iff.mpr (Binding.frame_eq.mp h)
  simp only [encodeTranscript, chain_eq_chainHashes]
  exact chainHashes_tamper_propagates Binding.frame hH "" t i e hi changed

universe u v w

variable {S : Type u} {A : Type v} {B : Type w}
variable {outer : InvariantBundle S} {inner : InvariantBundle A} {dst : InvariantBundle B}

structure InvertibleMorphism (f : TransitionMorphism outer inner)
    (g : TransitionMorphism inner outer) : Prop where
  forward_backward : f.comp g = TransitionMorphism.id outer
  backward_forward : g.comp f = TransitionMorphism.id inner

theorem invertible_comp {f : TransitionMorphism outer inner} {g : TransitionMorphism inner outer}
    {p : TransitionMorphism inner dst} {q : TransitionMorphism dst inner}
    (h : InvertibleMorphism f g) (k : InvertibleMorphism p q) :
    InvertibleMorphism (f.comp p) (q.comp g) := by
  constructor
  · rw [TransitionMorphism.comp_assoc, ← TransitionMorphism.comp_assoc p,
      k.forward_backward, TransitionMorphism.id_comp, h.forward_backward]
  · rw [TransitionMorphism.comp_assoc, ← TransitionMorphism.comp_assoc g,
      h.backward_forward, TransitionMorphism.id_comp, k.backward_forward]

theorem invertible_unique {f : TransitionMorphism outer inner} {g g' : TransitionMorphism inner outer}
    (h : InvertibleMorphism f g) (k : InvertibleMorphism f g') : g = g' := by
  rw [← TransitionMorphism.comp_id g, ← k.forward_backward,
    ← TransitionMorphism.comp_assoc, h.backward_forward, TransitionMorphism.id_comp]

def run (m : TransitionMorphism outer outer) (s : S) : S :=
  (m.step s).getD s

variable (l : Lens S A)
variable (hproj : ∀ s, outer.inv s → inner.inv (l.get s))
variable (hset : ∀ s a, outer.inv s → inner.inv a → outer.inv (l.set s a))
variable {F : Type w} (frame : S → F)

theorem lens_frame_step (orthogonal : ∀ s a, frame (l.set s a) = frame s)
    (m : TransitionMorphism inner inner) (s s' : S)
    (h : (m.liftLens l hproj hset).step s = some s') : frame s' = frame s := by
  change (m.step (l.get s)).map (l.set s) = some s' at h
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact orthogonal s a

theorem lens_frame_noninterference (orthogonal : ∀ s a, frame (l.set s a) = frame s)
    (m : TransitionMorphism inner inner) (s : S) :
    frame (run (m.liftLens l hproj hset) s) = frame s := by
  unfold run
  cases h : (m.liftLens l hproj hset).step s with
  | none => rfl
  | some s' => exact lens_frame_step l hproj hset frame orthogonal m s s' h

def runMany (ms : List (TransitionMorphism inner inner)) (s : S) : S :=
  ms.foldl (fun acc m => run (m.liftLens l hproj hset) acc) s

theorem lens_frame_noninterference_many (orthogonal : ∀ s a, frame (l.set s a) = frame s)
    (ms : List (TransitionMorphism inner inner)) (s : S) :
    frame (runMany l hproj hset ms s) = frame s := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [runMany, List.foldl_cons] at ih ⊢
    rw [ih, lens_frame_noninterference l hproj hset frame orthogonal m s]

def anyBundle (α : Type) : InvariantBundle α := ⟨fun _ => True⟩

def fstLens : Lens (Nat × Nat) Nat :=
  ⟨Prod.fst, fun s a => (a, s.2), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

def incrementStep : TransitionMorphism (anyBundle Nat) (anyBundle Nat) :=
  ⟨fun a => some (a + 1), fun _ _ _ _ => trivial⟩

def haltStep : TransitionMorphism (anyBundle Nat) (anyBundle Nat) :=
  ⟨fun _ => none, fun _ _ _ h => nomatch h⟩

theorem lens_frame_witness :
    let go := runMany (outer := anyBundle (Nat × Nat)) fstLens (fun _ _ => trivial)
      (fun _ _ _ _ => trivial)
    (∃ s₁ s₂ : Nat × Nat, s₁.2 ≠ s₂.2) ∧
    go [incrementStep, haltStep, incrementStep] (0, 7) = (2, 7) ∧
    (∀ ms s, (go ms s).2 = s.2) := by
  refine ⟨⟨(0, 0), (0, 1), by decide⟩, rfl, fun ms s => ?_⟩
  exact lens_frame_noninterference_many fstLens _ _ Prod.snd (fun _ _ => rfl) ms s

end Proofseam.Transcript
