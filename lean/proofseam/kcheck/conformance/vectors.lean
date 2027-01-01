import proofseam.kcheck.conformance.rules

namespace Proofseam.KCheck.Conformance

open Proofseam.Kcheck.Inductive
def defeqHintFixtures : Bool :=
  let hints : List ReducibilityHint :=
    [.irreducible, .regular 0, .regular 1, .regular 4, .abbrevHint]
  hints.all fun a => hints.all fun b => hints.all fun c => hintOrderCheck a b c

theorem defeqHintFixtures_true : defeqHintFixtures = true := by decide

def defeqArithmeticFixtures : Bool :=
  let pairs : List (Nat × Nat) :=
    [(0, 0), (7, 0), (0, 5), (3, 5), (17, 5), (25, 5), (1024, 37)]
  pairs.all fun (a, b) => natDivModCheck a b

theorem defeqArithmeticFixtures_true : defeqArithmeticFixtures = true := by decide

def substFixtures : Bool :=
  let ty := Expr.sort .zero
  let val := Expr.app (.bvar 0) (.fvar 9)
  let terms : List Expr := [
    .mdata (.mdata (.bvar 0)),
    .lam ty (.app (.bvar 0) (.bvar 1)),
    .forallE ty (.mdata (.app (.bvar 0) (.fvar 2))),
    .letE ty (.fvar 2) (.lam ty (.mdata (.app (.bvar 0) (.bvar 2))))]
  terms.all fun e => substCheck e val 0 2 3 0 2

theorem substFixtures_true : substFixtures = true := by decide

private def identityLam : Expr := .lam (.sort .zero) (.bvar 0)

private def deltaAt (height : Nat) : DeltaEnv where
  lookup id := if id = 7 then some (.regular 3, identityLam) else none
  threshold := .regular height

example : whnfFuel {} 0 identityLam = none := by decide
example : whnfFuel {} 1 (.mdata (.mdata identityLam)) = some identityLam := by decide
example : whnfFuel {} 2 (.letE (.sort .zero) (.fvar 1) (.bvar 0)) = some (.fvar 1) := by decide
example : whnfFuel {} 2 (.app (.lam (.sort .zero) (.lam (.sort .zero) (.bvar 1))) (.bvar 0)) =
    some (.lam (.sort .zero) (.bvar 1)) := by decide
example : whnfFuel {} 2 (.app (.mdata (.fvar 1)) (.mdata (.fvar 2))) =
    some (.app (.fvar 1) (.mdata (.fvar 2))) := by decide
example : whnfFuel (deltaAt 3) 2 (.fvar 7) = some (.fvar 7) := by decide
example : whnfFuel (deltaAt 2) 2 (.app (.fvar 7) (.fvar 1)) = none := by decide
example : whnfFuel (deltaAt 2) 3 (.app (.fvar 7) (.fvar 1)) = some (.fvar 1) := by decide
example : isDefEqFuel {} 0 identityLam identityLam = false := by decide
example : isDefEqFuel {} 1 identityLam (.mdata identityLam) = true := by decide
example : isDefEqFuel {} 1 (.app identityLam (.fvar 1)) (.app identityLam (.fvar 2)) = false := by
  decide
example : isDefEqFuel {} 2 (.app identityLam (.fvar 1)) (.fvar 1) = true := by decide
example : isDefEqFuel {} 2 (.fvar 1) (.app identityLam (.fvar 1)) = true := by decide

end Proofseam.KCheck.Conformance
