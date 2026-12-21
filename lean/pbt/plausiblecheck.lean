import Plausible
import proofseam.kcheck.level

namespace Proofseam.Pbt

open Plausible
open Plausible.Decorations

private def env2 (a b : Nat) (id : Nat) : Nat :=
  if id = 0 then a else b

private def pbtConfig : Configuration :=
  { numInst := 100, maxSize := 20, randomSeed := some 42 }

private def expectPass (label : String) (p : Prop)
    (p' : DecorationsOf p := by mk_decorations) [Testable p'] : IO Unit := do
  let t0 ← IO.monoMsNow
  let result ← Testable.checkIO p' pbtConfig
  let elapsed := (← IO.monoMsNow) - t0
  match result with
  | .success _ =>
    IO.println s!"[pass] {label} ({elapsed}ms)"
  | .gaveUp n =>
    throw (IO.userError s!"[fail] {label}: gave up after {n} attempts ({elapsed}ms)")
  | .failure _ xs shrinks =>
    throw (IO.userError s!"[fail] {label}: unexpected counterexample ({shrinks} shrinks, {elapsed}ms): {xs}")

private def expectFalsified (label : String) (p : Prop)
    (p' : DecorationsOf p := by mk_decorations) [Testable p'] : IO Unit := do
  let t0 ← IO.monoMsNow
  let result ← Testable.checkIO p' pbtConfig
  let elapsed := (← IO.monoMsNow) - t0
  match result with
  | .failure _ xs shrinks =>
    IO.println s!"[falsified] {label} ({shrinks} shrinks, {elapsed}ms): {xs}"
  | .success _ =>
    throw (IO.userError s!"[fail] {label}: expected counterexample but none found ({elapsed}ms)")
  | .gaveUp n =>
    throw (IO.userError s!"[fail] {label}: gave up after {n} attempts ({elapsed}ms)")

end Proofseam.Pbt

def main : IO Unit := do
  Proofseam.Pbt.expectPass "kcheck.level.normalize_imax_sound"
    (∀ a b : Nat,
      (Proofseam.KCheck.Level.imax (.param 0) (.param 1)).normalize.eval (Proofseam.Pbt.env2 a b) =
      (Proofseam.KCheck.Level.imax (.param 0) (.param 1)).eval (Proofseam.Pbt.env2 a b))
  Proofseam.Pbt.expectFalsified "kcheck.level.imax_ne_max"
    (∀ a b : Nat,
      (Proofseam.KCheck.Level.imax (.param 0) (.param 1)).eval (Proofseam.Pbt.env2 a b) =
      (Proofseam.KCheck.Level.max (.param 0) (.param 1)).eval (Proofseam.Pbt.env2 a b))
  Proofseam.Pbt.expectFalsified "nat.sub_add_cancel_false"
    (∀ x y : Nat, x - y + y = x)
