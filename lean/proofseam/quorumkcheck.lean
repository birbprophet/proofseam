namespace Proofseam.QuorumKcheck

inductive KernelKind where
  | lean4 | proofseamKcheck | conLeche | nanoda
deriving DecidableEq

inductive KernelVerdict where
  | accepted | rejected | infraError
deriving DecidableEq

inductive Policy where
  | unanimous | twoOfThree

variable {Artifact : Type} (Valid : Artifact → Prop)
  (run : KernelKind → Artifact → KernelVerdict)

def Sound (k : KernelKind) : Prop :=
  ∀ x, ¬ Valid x → run k x = .rejected

def AtMostOneFault (ks : List KernelKind) : Prop :=
  ∀ a ∈ ks, ∀ b ∈ ks, a ≠ b → Sound Valid run a ∨ Sound Valid run b

def quorumAccepts (policy : Policy) (ks : List KernelKind)
    (vote : KernelKind → KernelVerdict) : Bool :=
  decide ks.Nodup && match policy with
  | .unanimous => decide (2 ≤ ks.length) && ks.all (fun k => decide (vote k = .accepted))
  | .twoOfThree => decide (ks.length = 3) &&
      decide (2 ≤ (ks.filter (fun k => decide (vote k = .accepted))).length)

theorem duplicatesRejected (policy : Policy) (ks : List KernelKind)
    (vote : KernelKind → KernelVerdict) (dup : ¬ ks.Nodup) :
    quorumAccepts policy ks vote = false := by
  simp [quorumAccepts, dup]

theorem singletonRejected (policy : Policy) (k : KernelKind)
    (vote : KernelKind → KernelVerdict) :
    quorumAccepts policy [k] vote = false := by
  cases policy <;> simp [quorumAccepts]

theorem unanimousSound (ks : List KernelKind) (x : Artifact) (invalid : ¬ Valid x)
    (honest : ∃ k ∈ ks, Sound Valid run k) :
    quorumAccepts .unanimous ks (fun k => run k x) = false := by
  obtain ⟨k, mem, sound⟩ := honest
  apply Bool.eq_false_iff.mpr
  intro accepted
  simp only [quorumAccepts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
  exact KernelVerdict.noConfusion ((sound x invalid).symm.trans (accepted.2.2 k mem))

theorem twoSoundRejections (a b c : KernelKind) (distinct : [a, b, c].Nodup)
    (fault : AtMostOneFault Valid run [a, b, c]) (x : Artifact) (invalid : ¬ Valid x) :
    (run a x = .rejected ∧ run b x = .rejected) ∨
    (run a x = .rejected ∧ run c x = .rejected) ∨
    (run b x = .rejected ∧ run c x = .rejected) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
  have ab := fault a (by simp) b (by simp) distinct.1.1
  have ac := fault a (by simp) c (by simp) distinct.1.2
  have bc := fault b (by simp) c (by simp) distinct.2.1
  rcases ab with ha | hb
  · rcases bc with hb | hc
    · exact .inl ⟨ha x invalid, hb x invalid⟩
    · exact .inr (.inl ⟨ha x invalid, hc x invalid⟩)
  · rcases ac with ha | hc
    · exact .inl ⟨ha x invalid, hb x invalid⟩
    · exact .inr (.inr ⟨hb x invalid, hc x invalid⟩)

theorem twoOfThreeSound (a b c : KernelKind) (distinct : [a, b, c].Nodup)
    (fault : AtMostOneFault Valid run [a, b, c]) (x : Artifact) (invalid : ¬ Valid x) :
    quorumAccepts .twoOfThree [a, b, c] (fun k => run k x) = false := by
  rcases twoSoundRejections Valid run a b c distinct fault x invalid with
    ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · cases h : run c x <;> simp [quorumAccepts, ha, hb, h]
  · cases h : run b x <;> simp [quorumAccepts, ha, hc, h]
  · cases h : run a x <;> simp [quorumAccepts, hb, hc, h]

end Proofseam.QuorumKcheck
