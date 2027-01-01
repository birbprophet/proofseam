import proofseam.kcheck.conformance.rules
import proofseam.kcheck.conformance.vectors

namespace Proofseam.KCheck.Conformance

open Proofseam.Kcheck.Inductive

private def row (domain : String) (verdict : Bool) (tokens : List String) : String :=
  "[" ++ domain.quote ++ "," ++ toString verdict ++ "," ++ (String.intercalate " " tokens).quote ++ "]"

private def levelTokens : Level → List String
  | .zero => ["zero"]
  | .param i => ["param", toString i]
  | .succ a => "succ" :: levelTokens a
  | .max a b => "max" :: levelTokens a ++ levelTokens b
  | .imax a b => "imax" :: levelTokens a ++ levelTokens b

private def levelRows (i j : Nat) : List String :=
  let u := Level.param i
  let a := (List.range (i % 5)).foldl (fun l _ => l.succ) u
  let b := Level.param j
  let one := Level.succ .zero
  let guard := Level.max u b
  let c := Level.imax a b
  let pairs : List (Level × Level) := [
    (.max a b, .max b a), (.max (.succ a) (.succ b), .succ (.max a b)),
    (.max (.succ a) b, .succ (.max a b)), (.max a (.succ a), .succ a),
    (.imax a .zero, .zero), (.imax a (.succ b), .max a (.succ b)),
    (.imax one b, b), (.imax (.succ one) b, b), (.imax a b, .max a b),
    (.imax u b, .imax b u), (.imax a b, .imax (.max a b) b),
    (.succ (.imax a b), .imax (.succ a) b), (.max .zero a, b),
    (.imax one guard, guard), (.imax (.succ a) guard, .max (.succ a) guard),
    (.imax c (.succ a), .max c (.succ a)), (.imax c b, .succ c)]
  pairs.map fun (x, y) => row "level" (isEquiv x y) (levelTokens x ++ levelTokens y)

private def policyRow (p : AxiomPolicy) (used : List String) : String :=
  let tokens := match p with
    | .strict => ["strict"]
    | .standard => ["standard"]
    | .custom names => "custom" :: toString names.length :: names
  row "policy" (permits p used) (tokens ++ used)

private def exprTokens : Expr → List String
  | .bvar i => ["b", toString i]
  | .fvar i => ["f", toString i]
  | .sort l => "sort" :: levelTokens l
  | .app a b => "app" :: exprTokens a ++ exprTokens b
  | .lam a b => "lam" :: exprTokens a ++ exprTokens b
  | .forallE a b => "pi" :: exprTokens a ++ exprTokens b
  | .letE a b c => "let" :: exprTokens a ++ exprTokens b ++ exprTokens c
  | .mdata a => "meta" :: exprTokens a

private def substRows (i j : Nat) : List String :=
  let ty := Expr.sort .zero
  let v := Expr.app (.bvar (j % 4)) (.fvar j)
  let body := fun n => Expr.app (.bvar n) (.app (.fvar i) (.fvar j))
  let count := 3 + i % 9
  let nest := fun e => (List.range count).foldl (fun t n =>
    match (n + j) % 3 with
    | 0 => Expr.lam ty t
    | 1 => Expr.forallE ty t
    | _ => Expr.letE ty (.fvar j) t) e
  let terms : List Expr := [
    .lam ty (.forallE ty (.app (.bvar 0) (.bvar 1))),
    .lam ty (.forallE ty (body 1)), .lam ty (.forallE ty (body 2)),
    .lam (body 0) (.letE ty (body 1) (.mdata (body 3))),
    .letE ty (.fvar i) (.lam ty (.letE ty (body 0) (body 2))),
    .app (body 0) (.lam ty (body 0)), .lam ty (body 32), .lam ty (body 33),
    nest (body (count - 1)), nest (body count), nest (body (count + 1))]
  terms.map fun e => row "subst" (fastPath e 0) (toString i :: exprTokens e ++ exprTokens v ++
    exprTokens (Expr.instantiateAt 0 v e) ++ exprTokens (e.abstractAt 0 i))

private def arithmeticTokens : Arithmetic → List String
  | .div a b => ["div", toString a, toString b]
  | .mod a b => ["mod", toString a, toString b]
  | .lit n => ["lit", toString n]

private def defEqRows (a b : Nat) : List String :=
  let pairs : List (Arithmetic × Arithmetic) := [
    (.div a 0, .mod a 1), (.mod a 0, .div a 1), (.div a b, .mod a b),
    (.mod a b, .div (2 * (a % b)) 2), (.div a b, .mod (a / b + 1) (a + 2))]
  pairs.map fun (x, y) => row "defeq" (defEq x y)
    (arithmeticTokens x ++ arithmeticTokens (.lit (value x)) ++ arithmeticTokens y)

private def shapeTokens : Shape → List String
  | .atom => ["atom"]
  | .family i args => "family" :: toString i :: shapeTokens args
  | .pi a b => "pi" :: shapeTokens a ++ shapeTokens b
  | .nested a b => "nested" :: shapeTokens a ++ shapeTokens b

private def positiveRow (fields : List Shape) : String :=
  row "positive" (positive 1 fields) (toString fields.length :: fields.flatMap shapeTokens)

private def fieldTokens : Field → List String
  | .proof _ => ["proof"]
  | .indexed i => ["index", toString i]
  | .hidden => ["hidden"]

private def eliminationRow (ctors : List (List Field)) : String :=
  row "elim" (canEliminate ctors) (toString ctors.length :: ctors.flatMap fun fs =>
    toString fs.length :: fs.flatMap fieldTokens)

private def gates : List String :=
  let r := Shape.family 0 .atom
  let shapes : List (List Shape) := [
    [r], [.pi .atom r], [.pi .atom (.pi .atom r)], [r, .pi .atom r],
    [.pi (.pi .atom .atom) r, r], [.pi r .atom], [.pi r r],
    [.pi (.pi r .atom) r], [.pi .atom (.pi r r)], [r, .pi r .atom]]
  let p := Field.proof (∀ q : Prop, q → q)
  let ctors : List (List (List Field)) := [
    [], [[]], [[p]], [[p, p]], [[.indexed 0]], [[p, .indexed 0]], [[.hidden]],
    [[p, .hidden]], [[.indexed 0, .hidden]], [[], []], [[p], [p]]]
  shapes.map positiveRow ++ ctors.map eliminationRow

private def step (s : Nat) : Nat := (1664525 * s + 1013904223) % 4294967296

def vectors (seed : Nat) : List String :=
  let fixed := [policyRow .standard standardAxioms, policyRow .standard ["sorryAx"],
    policyRow .strict ["propext"], policyRow .standard ["Classical.Choice"]]
  gates ++ fixed ++ (List.range 16).flatMap fun n =>
    let s := step (step (seed + n))
    let i := s % 100000 + 1
    let j := i + 1 + step s % 100
    let name := "Extra." ++ toString i
    let p := AxiomPolicy.standard.withAllowed name
    levelRows i j ++ substRows i j ++ defEqRows s (step s % 97 + 1) ++
      [policyRow p [name, "Quot.sound"], policyRow p [name, name ++ "x"],
       policyRow .standard ["propext", name], policyRow (.custom [name, name]) [name]]

end Proofseam.KCheck.Conformance
