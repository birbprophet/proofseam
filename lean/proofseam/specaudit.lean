namespace Proofseam.SpecAudit

inductive Boundary where
  | proved | postulate | hidden | foreign
  deriving DecidableEq

structure Graph (α : Type) where
  deps : α → List α
  kind : α → Boundary
  rank : α → Nat
  decreases : ∀ d e, e ∈ deps d → rank e < rank d

variable {α : Type} (g : Graph α)

inductive TransitiveClosure : α → α → Prop where
  | refl (d) : TransitiveClosure d d
  | step {d e a} : e ∈ g.deps d → TransitiveClosure e a → TransitiveClosure d a

def direct (d : α) : List α :=
  if g.kind d = .proved then [] else [d]

def collect : Nat → α → List α
  | 0, d => direct g d
  | n + 1, d => direct g d ++ (g.deps d).flatMap (collect n)

def tcbClosure (d : α) := collect g (g.rank d) d

variable {d e a : α}

theorem collect_sound {n : Nat} (h : a ∈ collect g n d) :
    TransitiveClosure g d a ∧ g.kind a ≠ .proved := by
  have localSound (x : α) (hx : a ∈ direct g x) :
      TransitiveClosure g x a ∧ g.kind a ≠ .proved := by
    unfold direct at hx
    split at hx
    · contradiction
    · rename_i hk
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨.refl _, hk⟩
  induction n generalizing d with
  | zero => exact localSound d h
  | succ n ih =>
    rcases List.mem_append.mp h with hd | hs
    · exact localSound d hd
    obtain ⟨x, edge, hx⟩ := List.mem_flatMap.mp hs
    exact ⟨.step edge (ih hx).1, (ih hx).2⟩

theorem collect_complete (path : TransitiveClosure g d a) (ha : g.kind a ≠ .proved)
    {n : Nat} (bound : g.rank d ≤ n) : a ∈ collect g n d := by
  induction path generalizing n with
  | refl x => cases n <;> simp [collect, direct, ha]
  | @step x y z edge _ ih =>
    have lt := g.decreases x y edge
    cases n with
    | zero => omega
    | succ n =>
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨y, edge, ih ha (by omega)⟩))

theorem tcbClosure_complete (path : TransitiveClosure g d a) (ha : g.kind a ≠ .proved) :
    a ∈ tcbClosure g d :=
  collect_complete g path ha (Nat.le_refl _)

theorem tcbClosure_sound (h : a ∈ tcbClosure g d) :
    TransitiveClosure g d a ∧ g.kind a ≠ .proved :=
  collect_sound g h

theorem tcbClosure_monotone (path : TransitiveClosure g d e) :
    tcbClosure g e ⊆ tcbClosure g d := by
  induction path with
  | refl => exact List.Subset.refl _
  | step edge _ ih =>
    intro x hx
    obtain ⟨p, hk⟩ := tcbClosure_sound g (ih hx)
    exact tcbClosure_complete g (.step edge p) hk

theorem tcbClosure_idempotent :
    a ∈ (tcbClosure g d).flatMap (tcbClosure g) ↔ a ∈ tcbClosure g d := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, h⟩
    exact tcbClosure_monotone g (tcbClosure_sound g hx).1 h
  · intro h
    exact ⟨a, h, tcbClosure_complete g (.refl _) (tcbClosure_sound g h).2⟩

inductive Formula where
  | truth | falsity | atom (index : Nat) | implies (premise conclusion : Formula)

def hollow : Formula → Bool
  | .truth => true
  | .implies .falsity _ => true
  | .implies _ q => hollow q
  | _ => false

structure Spec where
  statement : Formula
  hypotheses : List Nat
  references : List Nat

def flagged (s : Spec) : Bool :=
  hollow s.statement || s.hypotheses.any (fun h => !s.references.contains h)

theorem true_flagged (s : Spec) (h : s.statement = .truth) : flagged s = true := by
  simp [flagged, h, hollow]

theorem implication_flagged (s : Spec) (p q : Formula)
    (h : s.statement = .implies p q) (weak : hollow q = true) : flagged s = true := by
  cases p <;> simp [flagged, h, hollow, weak]

theorem impossible_flagged (s : Spec) (p : Formula)
    (h : s.statement = .implies .falsity p) : flagged s = true := by
  simp [flagged, h, hollow]

theorem unused_flagged (s : Spec) (x : Nat) (h : x ∈ s.hypotheses)
    (missing : x ∉ s.references) : flagged s = true := by
  apply Bool.or_eq_true_iff.mpr
  exact .inr (List.any_eq_true.mpr ⟨x, h, by simp [missing]⟩)

end Proofseam.SpecAudit
