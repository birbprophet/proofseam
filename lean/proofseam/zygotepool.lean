namespace Proofseam.ZygotePool

inductive WorkerState where
  | booting | warm | busy | poisoned | dead
deriving DecidableEq

structure SnapshotKey where
  toolchainHash : String
  importDigest : String
  envEpoch : Nat
deriving DecidableEq

structure Worker where
  state : WorkerState
  key : SnapshotKey
  generation : Nat

inductive JobResult where
  | ok | reject | timeout | memCap | crashed | escapeDetected
deriving DecidableEq

def respawn (w : Worker) (k : SnapshotKey) : Worker :=
  ⟨.booting, k, w.generation + 1⟩

def ready (w : Worker) : Worker :=
  if w.state = .booting then { w with state := .warm } else w

def dispatch (w : Worker) (k : SnapshotKey) (generation : Nat) : Option Worker :=
  if w.state = .warm ∧ w.key = k ∧ w.generation = generation then
    some { w with state := .busy }
  else none

def finish (w : Worker) (r : JobResult) : Worker :=
  if w.state = .busy then
    { w with state := match r with
      | .ok | .reject => .warm
      | .crashed => .dead
      | .timeout | .memCap | .escapeDetected => .poisoned }
  else w

variable (w : Worker) (k : SnapshotKey) (g : Nat)

theorem poisoned_or_dead_never_dispatched
    (h : w.state = .poisoned ∨ w.state = .dead) :
    dispatch w k g = none := by
  rcases h with h | h <;> simp [dispatch, h]

theorem stale_snapshot_never_reused
    (h : w.key.toolchainHash ≠ k.toolchainHash ∨ w.key.importDigest ≠ k.importDigest ∨
      w.key.envEpoch ≠ k.envEpoch ∨ w.generation ≠ g) :
    dispatch w k g = none := by
  unfold dispatch
  split
  · rename_i valid
    rw [valid.2.1, valid.2.2] at h
    simp at h
  · rfl

theorem respawn_advances_generation :
    w.generation < (ready (respawn w k)).generation :=
  Nat.lt_succ_self _

theorem escape_or_timeout_or_memcap_poisons_worker (r : JobResult)
    (busy : w.state = .busy)
    (bad : r = .timeout ∨ r = .memCap ∨ r = .crashed ∨ r = .escapeDetected) :
    (finish w r).state = .poisoned ∨ (finish w r).state = .dead := by
  rcases bad with h | h | h | h <;> simp [finish, busy, h]

variable {Environment Context Candidate : Type}

structure Evaluator (Environment Context Candidate : Type) where
  fresh : Environment → Context
  elaborate : Candidate → Context → JobResult × Context
  rollback : Environment → Context → Context

def cold (ev : Evaluator Environment Context Candidate) (base : Environment)
    (c : Candidate) : JobResult :=
  (ev.elaborate c (ev.fresh base)).1

def sequential (ev : Evaluator Environment Context Candidate) (base : Environment)
    (a b : Candidate) : Option (JobResult × JobResult) := do
  let first ← dispatch w w.key w.generation
  let (r, dirty) := ev.elaborate a (ev.fresh base)
  let _ ← dispatch (finish first r) w.key w.generation
  return (r, (ev.elaborate b (ev.rollback base dirty)).1)

theorem candidate_isolation_preservation
    (ev : Evaluator Environment Context Candidate) (base : Environment) (a b : Candidate)
    (warm : w.state = .warm)
    (clean : ∀ dirty, ev.rollback base dirty = ev.fresh base)
    (reusable : cold ev base a = .ok ∨ cold ev base a = .reject) :
    sequential w ev base a b = some (cold ev base a, cold ev base b) := by
  unfold cold at *
  rcases reusable with h | h <;> simp [sequential, dispatch, finish, warm, clean, h]

end Proofseam.ZygotePool
