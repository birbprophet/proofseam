namespace Proofseam.Anchor

universe u v

structure Guarantee (statement : Prop) where
  evidence : statement

structure ContractAnchor (pinned : Prop) (candidate : Prop) where
  statementEq : candidate = pinned
  witness : candidate

theorem ContractAnchor.pin {pinned : Prop} (witness : pinned) :
    ContractAnchor pinned pinned :=
  ⟨rfl, witness⟩

theorem ContractAnchor.ofRefl {pinned candidate : Prop}
    (statementEq : candidate = pinned) (witness : candidate) :
    ContractAnchor pinned candidate :=
  ⟨statementEq, witness⟩

theorem ContractAnchor.toGuarantee {pinned candidate : Prop}
    (anchor : ContractAnchor pinned candidate) : Guarantee pinned :=
  ⟨anchor.statementEq ▸ anchor.witness⟩

def AnchorEquiv {α : Sort u} (pinned candidate : α) : Prop :=
  candidate = pinned

theorem AnchorEquiv.refl {α : Sort u} (value : α) : AnchorEquiv value value :=
  rfl

theorem anchor_preserves_guarantee {pinned candidate : Prop}
    (anchor : ContractAnchor pinned candidate) : pinned :=
  anchor.toGuarantee.evidence

theorem anchor_impossible_on_drift {pinned candidate : Prop}
    (drift : candidate ≠ pinned) : ContractAnchor pinned candidate → False :=
  fun anchor => drift anchor.statementEq

theorem anchor_equiv_impossible_on_witness {α : Sort u} {β : α → Sort v}
    {pinned candidate : ∀ a : α, β a} (x : α) (drift : candidate x ≠ pinned x) :
    ¬ AnchorEquiv pinned candidate :=
  fun eq => drift (congrFun eq x)

def samplePinnedSpec : Prop := ∀ a b : Nat, a + b = b + a

def sampleRefactoredSpec : Prop := ∀ x y : Nat, Nat.add x y = Nat.add y x

theorem sample_impl_v1 : samplePinnedSpec := fun a b => Nat.add_comm a b

theorem sample_impl_v2 : sampleRefactoredSpec := by
  intro x y
  exact Eq.symm (Nat.add_comm y x)

theorem sample_spec_equiv (f : Nat → Nat → Nat) :
    AnchorEquiv (∀ a b : Nat, f a b = f b a) (∀ x y : Nat, f x y = f y x) :=
  rfl

theorem sample_anchored_v1 : Guarantee samplePinnedSpec :=
  (ContractAnchor.pin sample_impl_v1).toGuarantee

theorem sample_anchored_v2 : Guarantee samplePinnedSpec :=
  (ContractAnchor.ofRefl (sample_spec_equiv Nat.add) sample_impl_v2).toGuarantee

theorem sample_anchored_v2_holds : samplePinnedSpec :=
  sample_anchored_v2.evidence

def samplePinnedFn (a b : Nat) : Nat := a + b

def sampleRefactoredFn (x y : Nat) : Nat := Nat.add x y

theorem sample_fn_equiv (a b : Nat) :
    AnchorEquiv (samplePinnedFn a b) (sampleRefactoredFn a b) :=
  rfl

def samplePinnedAll (P : Nat → Prop) : Prop := ∀ n : Nat, P n

def sampleWeakenedGuarded (P : Nat → Prop) : Prop := ∀ n : Nat, 0 < n → P n

theorem sample_weakened_precondition_drifts :
    sampleWeakenedGuarded (fun n => 0 < n) ≠ samplePinnedAll (fun n => 0 < n) := by
  intro heq
  have hweak : sampleWeakenedGuarded (fun n => 0 < n) := fun _ h => h
  have hall : samplePinnedAll (fun n => 0 < n) := heq ▸ hweak
  exact Nat.lt_irrefl 0 (hall 0)

theorem sample_weakened_anchor_rejected :
    ContractAnchor
      (samplePinnedAll (fun n => 0 < n))
      (sampleWeakenedGuarded (fun n => 0 < n)) → False :=
  anchor_impossible_on_drift sample_weakened_precondition_drifts

def samplePinnedPost (x : Nat) : Prop := x = 0

def sampleWeakenedPost (x : Nat) : Prop := x ≤ 1

theorem sample_weakened_postcondition_drifts :
    sampleWeakenedPost ≠ samplePinnedPost := by
  intro heq
  have h : sampleWeakenedPost 1 = samplePinnedPost 1 := congrFun heq 1
  have hweak : sampleWeakenedPost 1 := Nat.le_refl 1
  have hpin : samplePinnedPost 1 := h ▸ hweak
  exact Nat.succ_ne_zero 0 hpin

def sampleDriftedFn (a b : Nat) : Nat := a + b + 1

theorem sample_drifted_fn_rejected :
    ¬ AnchorEquiv samplePinnedFn sampleDriftedFn :=
  anchor_equiv_impossible_on_witness 0 fun h =>
    Nat.succ_ne_zero 0 (congrFun h 0)

end Proofseam.Anchor
