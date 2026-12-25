set_option autoImplicit false

namespace Fixture

inductive Phase where
  | idle
  | queued (ticket : Nat) (urgent : Bool)
  | leased
  | started (worker : Nat) (retry : Bool)
  | paused
  | resumed (worker : Nat) (retry : Bool)
  | flushed
  | sealed (count : Nat) (clean : Bool)
  | archived
  | failed (code : Nat) (fatal : Bool)
  | cancelled
  | expired (age : Nat) (notified : Bool)
deriving DecidableEq

def rank : Phase → Nat
  | .idle => 0
  | .queued ticket _ => ticket + 1
  | _ => 1

@[simp] theorem rank_idle : rank .idle = 0 := rfl

@[simp] theorem rank_queued (ticket : Nat) (urgent : Bool) :
    rank (.queued ticket urgent) = ticket + 1 := rfl

theorem rank_queued_pos (ticket : Nat) (urgent : Bool) :
    rank .idle < rank (.queued ticket urgent) := by
  simp

def Ready (phase : Phase) : Prop := rank phase = 0

set_option maxHeartbeats 400000 in
instance (phase : Phase) : Decidable (Ready phase) := by
  unfold Ready
  infer_instance

theorem idle_ready : Ready .idle := by decide

set_option maxRecDepth 2000 in
theorem phases_differ : Phase.queued 1 true ≠ Phase.expired 1 true := by decide

theorem ready_bound (phase : Phase) (limit : Nat) :
    Ready phase → rank phase ≤ limit := by
  intro
  rename_i ready
  unfold Ready at ready
  omega

noncomputable def chosen (limit : Nat) : { n : Nat // n ≤ limit } :=
  Classical.choice ⟨⟨0, Nat.zero_le limit⟩⟩

theorem chosen_le (limit : Nat) : (chosen limit).val ≤ limit :=
  (chosen limit).property

end Fixture
