namespace Proofseam.Compare
structure TheoremSignature where
  name : String
  statementHash : String
  statement : String
  axioms : List String
deriving DecidableEq, Repr
structure StatementChallenge where
  challengeId : String
  moduleName : String
  requiredTheorems : List TheoremSignature
deriving DecidableEq, Repr
inductive MismatchReason where | missing | drift | axiomViolation | sorryPresent
deriving DecidableEq, Repr
inductive CompareVerdict where
  | matched (challengeId : String) (matchedCount : Nat)
  | mismatch (challengeId : String) (theoremName : String) (reason : MismatchReason)
deriving DecidableEq, Repr
def checkTheorem (req : TheoremSignature) (sol : List TheoremSignature) : Option MismatchReason :=
  match sol.find? (·.name == req.name) with
  | none => some .missing
  | some f => if f.statementHash != req.statementHash || f.statement != req.statement then some .drift
    else if f.axioms.contains "sorryAx" then some .sorryPresent
    else if !f.axioms.all (req.axioms.contains ·) then some .axiomViolation else none
def firstMismatch : List TheoremSignature → List TheoremSignature → Option (String × MismatchReason)
  | [], _ => none | r :: rs, sol => match checkTheorem r sol with | some m => some (r.name, m) | none => firstMismatch rs sol
def compareChallenge (c : StatementChallenge) (sol : List TheoremSignature) : CompareVerdict :=
  match c.requiredTheorems with
  | [] => .mismatch c.challengeId "" .missing
  | _ :: _ => match firstMismatch c.requiredTheorems sol with
    | none => .matched c.challengeId c.requiredTheorems.length
    | some (n, m) => .mismatch c.challengeId n m
theorem firstMismatch_none_iff (reqs sol : List TheoremSignature) :
    firstMismatch reqs sol = none ↔ ∀ r ∈ reqs, checkTheorem r sol = none := by
  induction reqs with
  | nil => simp [firstMismatch]
  | cons r rs ih =>
    unfold firstMismatch; cases h : checkTheorem r sol with
    | some _ => exact ⟨(by intro hc; cases hc), (by intro hall; have := hall r (by simp); rw [h] at this; cases this)⟩
    | none => simp [ih, h]
theorem compareChallenge_matched_iff (c : StatementChallenge) (sol : List TheoremSignature) :
    compareChallenge c sol = .matched c.challengeId c.requiredTheorems.length ↔
      c.requiredTheorems ≠ [] ∧ ∀ r ∈ c.requiredTheorems, checkTheorem r sol = none := by
  unfold compareChallenge; cases hreq : c.requiredTheorems with
  | nil => simp
  | cons r rs =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]; cases h : firstMismatch (r :: rs) sol with
    | none => exact ⟨fun _ => (firstMismatch_none_iff _ _).mp h, fun _ => rfl⟩
    | some _ => exact ⟨(by intro hc; cases hc), (by intro hall; rw [(firstMismatch_none_iff _ _).mpr hall] at h; cases h)⟩
end Proofseam.Compare
