import Std

namespace Proofseam.VerdictLattice

inductive ObligationVerdict where
  | proven_certified
  | proven_modulo (assumptions : List String)
  | refuted
  | undecided (reason : String)
  | outside_profile (construct loc : String)

inductive SolverProvenance where
  | kernel_certified
  | z3_only
  | mbt_only

inductive LedgerBucket where
  | proven
  | tested
  | trusted_tcb
  | not_applicable

open ObligationVerdict

def gatePasses (strict : Bool) : ObligationVerdict → Bool
  | proven_certified | proven_modulo _ => true
  | refuted => false
  | undecided _ | outside_profile .. => !strict

def bucket (p : SolverProvenance) (v : ObligationVerdict) : LedgerBucket :=
  match p with
  | .z3_only | .mbt_only => .tested
  | .kernel_certified =>
    match v with
    | outside_profile .. => .not_applicable
    | _ => if gatePasses true v then .proven else .tested

theorem z3Only_tested (v : ObligationVerdict) : bucket .z3_only v = .tested := rfl

theorem z3Only_never_proven (v : ObligationVerdict) : bucket .z3_only v ≠ .proven := by
  rw [z3Only_tested]
  intro h
  cases h

theorem strict_fail_closed (reason construct loc : String) :
    gatePasses true (undecided reason) = false ∧
    gatePasses true (outside_profile construct loc) = false ∧
    gatePasses true refuted = false := ⟨rfl, rfl, rfl⟩

def key : ObligationVerdict → List String
  | proven_certified => ["0"]
  | proven_modulo xs => "1" :: xs
  | undecided r => ["2", r]
  | outside_profile c l => ["3", c, l]
  | refuted => ["4"]

theorem key_injective {a b : ObligationVerdict} (h : key a = key b) : a = b := by
  cases a <;> cases b <;> simp_all [key]

def join (a b : ObligationVerdict) : ObligationVerdict :=
  if key a ≤ key b then b else a

theorem join_comm (a b : ObligationVerdict) : join a b = join b a := by
  unfold join
  split <;> split
  · exact key_injective (Std.le_antisymm (by assumption) (by assumption))
  · rfl
  · rfl
  · exact absurd (Std.le_total (a := key a) (b := key b)) (by simp_all)

theorem le_join (a b : ObligationVerdict) : key a ≤ key (join a b) := by
  unfold join
  split
  · assumption
  · exact Std.le_refl _

theorem join_le {a b c : ObligationVerdict} (ha : key a ≤ key c) (hb : key b ≤ key c) :
    key (join a b) ≤ key c := by
  unfold join
  split <;> assumption

theorem right_le_join (a b : ObligationVerdict) : key b ≤ key (join a b) := by
  rw [join_comm]
  exact le_join b a

theorem join_monotone {a b c d : ObligationVerdict} (h : key a ≤ key c) (k : key b ≤ key d) :
    key (join a b) ≤ key (join c d) :=
  join_le (Std.le_trans h (le_join c d)) (Std.le_trans k (right_le_join c d))

theorem join_assoc (a b c : ObligationVerdict) : join (join a b) c = join a (join b c) := by
  apply key_injective
  apply Std.le_antisymm
  · exact join_le (join_le (le_join _ _) (Std.le_trans (le_join b c) (right_le_join _ _)))
      (Std.le_trans (right_le_join b c) (right_le_join _ _))
  · exact join_le (Std.le_trans (le_join a b) (le_join _ _))
      (join_le (Std.le_trans (right_le_join a b) (le_join _ _)) (right_le_join _ _))

theorem join_idem (a : ObligationVerdict) : join a a = a := by simp [join]

theorem strict_join (a b : ObligationVerdict) :
    gatePasses true (join a b) = (gatePasses true a && gatePasses true b) := by
  unfold join
  cases a <;> cases b <;> split <;> try rfl
  all_goals
    rename_i h
    simp only [key, List.cons_le_cons_iff] at h
    simp +decide at h

def render : ObligationVerdict → String
  | proven_certified => "PROVED"
  | proven_modulo [] => "PROVED"
  | proven_modulo xs => "PROVED modulo " ++ String.intercalate ", " xs
  | refuted => "REFUTED"
  | undecided r => "UNDECIDED (" ++ r ++ ")"
  | outside_profile c l => "OUTSIDE_PROFILE (" ++ c ++ " at " ++ l ++ ")"

theorem modulo_transparency (xs : List String) (h : xs ≠ []) :
    render (proven_modulo xs) = "PROVED modulo " ++ String.intercalate ", " xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons => rfl

end Proofseam.VerdictLattice
