import proofseam.kcheck.defeq
import proofseam.kcheck.subst

namespace Proofseam.KCheck

def standardAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

inductive AxiomPolicy where
  | standard
  | strict
  | custom (allowed : List String)
deriving DecidableEq, Repr

namespace AxiomPolicy

def isAllowed (p : AxiomPolicy) (name : String) : Bool :=
  match p with
  | .standard => standardAxioms.contains name
  | .strict => false
  | .custom allowed => allowed.contains name

def withAllowed (p : AxiomPolicy) (name : String) : AxiomPolicy :=
  match p with
  | .standard => .custom (name :: standardAxioms)
  | .strict => .custom [name]
  | .custom allowed => .custom (name :: allowed)

def AllowsSubsetOf (narrow broad : AxiomPolicy) : Prop :=
  ∀ name, narrow.isAllowed name = true → broad.isAllowed name = true

def allAllowed (p : AxiomPolicy) (used : List String) : Bool :=
  used.all p.isAllowed

theorem strict_denies_all (name : String) : strict.isAllowed name = false :=
  rfl

theorem allowsSubsetOf_refl (p : AxiomPolicy) : AllowsSubsetOf p p :=
  fun _ h => h

theorem strict_subset_of_any (q : AxiomPolicy) :
    AllowsSubsetOf q strict ↔ ∀ p, AllowsSubsetOf q p :=
  ⟨fun h _ name allowed => Bool.noConfusion (h name allowed), fun h => h strict⟩

theorem allowsSubsetOf_trans {a b c : AxiomPolicy}
    (hab : AllowsSubsetOf a b) (hbc : AllowsSubsetOf b c) : AllowsSubsetOf a c :=
  fun name h => hbc name (hab name h)

theorem withAllowed_permits (p : AxiomPolicy) (name : String) :
    (p.withAllowed name).isAllowed name = true := by
  cases p <;> simp [withAllowed, isAllowed]

theorem withAllowed_monotone (p : AxiomPolicy) (name : String) :
    AllowsSubsetOf p (p.withAllowed name) := by
  intro x hx
  cases p with
  | standard =>
    simp only [isAllowed, List.contains_iff_mem] at hx
    simp [withAllowed, isAllowed, hx]
  | strict =>
    exact Bool.noConfusion hx
  | custom allowed =>
    simp only [isAllowed, List.contains_iff_mem] at hx
    simp [withAllowed, isAllowed, hx]

theorem withAllowed_preserves_subset {p q : AxiomPolicy} (name : String)
    (h : AllowsSubsetOf p q) : AllowsSubsetOf (p.withAllowed name) (q.withAllowed name) := by
  intro x hx
  by_cases hxeq : x = name
  · rw [hxeq]
    exact withAllowed_permits q name
  · have hbeq : (x == name) = false := by
      simp only [beq_eq_false_iff_ne]
      exact hxeq
    cases p with
    | standard =>
      simp only [withAllowed, isAllowed, List.contains_cons, hbeq, Bool.false_or] at hx
      exact withAllowed_monotone q name x (h x hx)
    | strict =>
      simp only [withAllowed, isAllowed, List.contains_cons, hbeq, Bool.false_or,
        List.contains_nil] at hx
      exact Bool.noConfusion hx
    | custom allowed =>
      simp only [withAllowed, isAllowed, List.contains_cons, hbeq, Bool.false_or] at hx
      exact withAllowed_monotone q name x (h x hx)

theorem standard_allows_propext : standard.isAllowed "propext" = true := by
  decide

theorem standard_allows_classical_choice : standard.isAllowed "Classical.choice" = true := by
  decide

theorem standard_allows_quot_sound : standard.isAllowed "Quot.sound" = true := by
  decide

theorem standard_denies_sorryAx : standard.isAllowed "sorryAx" = false := by
  decide

theorem allAllowed_monotone {p q : AxiomPolicy} {used : List String}
    (hsub : AllowsSubsetOf p q) (hp : allAllowed p used = true) :
    allAllowed q used = true := by
  simp only [allAllowed, List.all_eq_true] at hp ⊢
  intro name hmem
  exact hsub name (hp name hmem)

end AxiomPolicy

end Proofseam.KCheck
