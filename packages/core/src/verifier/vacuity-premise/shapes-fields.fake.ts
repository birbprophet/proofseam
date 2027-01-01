import * as Arr from "effect/Array";

import { CORE_SHAPES, type Shape, shapeOps } from "./shapes-core.fake.ts";

const { open, projections, satisfiable, vacuous } = shapeOps;

const FIELD_SHAPES = {
  smuggledField: vacuous(
    1,
    (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : x < 0\n  b : x = ${c}\ntheorem ${id} (x y : Nat) : ¬ ${id}_claim x y := fun h => absurd h.a (Nat.not_lt_zero x)`,
    projections("a", "b")
  ),
  smuggledFieldReversed: vacuous(
    1,
    (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : x = ${c}\n  b : x < 0\ntheorem ${id} (x y : Nat) : ¬ ${id}_claim x y := fun h => absurd h.b (Nat.not_lt_zero x)`,
    projections("a", "b")
  ),
  idleField: vacuous(
    2,
    (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : x = 1\n  b : y = ${c}\n  c : x = 2\ntheorem ${id} (x y : Nat) : ¬ ${id}_claim x y := fun ⟨a, _, b⟩ => by omega`,
    projections("a", "b", "c")
  ),
  falseField: vacuous(
    1,
    (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : x = ${c}\n  b : False\ntheorem ${id} (x y : Nat) : ¬ ${id}_claim x y := fun h => h.b`,
    projections("a", "b")
  ),
  ambientFalse: vacuous(
    1,
    (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : y = ${c}\n  b : y < x\ntheorem ${id} (x y : Nat) (k : x < 0) : ¬ ${id}_claim x y := fun _ => absurd k (Nat.not_lt_zero x)`
  ),
  ambientField: satisfiable(
    1,
    (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : y = ${c}\n  b : ${c} < x\ntheorem ${id} (x y : Nat) (k : x < ${c}) : ¬ ${id}_claim x y := fun ⟨_, b⟩ => by omega`
  ),
  nestedField: vacuous(
    3,
    (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : x = 1 ∧ y = ${c}\n  b : ∃ z : Nat, z = x ∧ z = 2\ntheorem ${id} (x y : Nat) : ¬ ${id}_claim x y := fun ⟨a, z, b⟩ => by omega`,
    projections("a", "b")
  ),
  extendedField: vacuous(
    2,
    (id, c) =>
      `structure ${id}_base (x : Nat) : Prop where\n  a : x = 1\n  b : x = 2\nstructure ${id}_claim (x y : Nat) : Prop extends ${id}_base x where\n  c : y = ${c}\ntheorem ${id} (x y : Nat) : ¬ ${id}_claim x y := fun ⟨⟨a, b⟩, _⟩ => by omega`,
    (id) => [
      `${id}_base.a`,
      `${id}_base.b`,
      `${id}_claim.c`,
      `${id}_claim.to${id}_base`,
    ]
  ),
  conjoinedStructure: vacuous(
    2,
    (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : x = 1\n  b : x = 2\ntheorem ${id} (x y : Nat) : ¬ (y = ${c} ∧ ${id}_claim x y) := fun ⟨_, a, b⟩ => by omega`,
    projections("a", "b")
  ),
  dependentField: vacuous(
    2,
    (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : x < 0 ∧ x = ${c}\n  b : a = a\ntheorem ${id} (x y : Nat) : ¬ ${id}_claim x y := fun h => absurd h.a.1 (Nat.not_lt_zero x)`,
    projections("a", "b")
  ),
  dependentFalse: vacuous(
    1,
    (id, c) =>
      `def ${id}_no {p : Prop} (_ : p) : Prop := False\nstructure ${id}_claim (x y : Nat) : Prop where\n  a : x = ${c}\n  b : ${id}_no a\ntheorem ${id} (x y : Nat) : ¬ ${id}_claim x y := fun h => h.b`,
    projections("a", "b")
  ),
  proofDomain: vacuous(
    2,
    (id, c) =>
      `theorem ${id} (x : Nat) : ¬ ∃ h : x < 0 ∧ x = ${c}, h = h := fun ⟨h, _⟩ => absurd h.1 (Nat.not_lt_zero x)`
  ),
  packedField: vacuous(
    1,
    (id, c) =>
      `inductive ${id}_claim : Prop\n  | mk (x : Nat) (a : x = ${c}) (b : x < 0) : ${id}_claim\ntheorem ${id} : ¬ ${id}_claim := fun ⟨x, _, b⟩ => absurd b (Nat.not_lt_zero x)`
  ),
  nonemptySubtype: vacuous(
    1,
    (id, c) =>
      `theorem ${id} : ¬ Nonempty { x : Nat // x < 0 ∧ x = ${c} } := fun ⟨x, h, _⟩ => absurd h (Nat.not_lt_zero x)`
  ),
  nonemptySigma: vacuous(
    1,
    (id, c) =>
      `theorem ${id} : ¬ Nonempty (Σ x : Nat, PLift (x = ${c} ∧ x < 0)) := fun ⟨x, ⟨_, h⟩⟩ => absurd h (Nat.not_lt_zero x)`
  ),
  exclusiveFields: satisfiable(
    1,
    (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : x = ${c}\n  b : x = ${c + 1}\ntheorem ${id} (x y : Nat) : ¬ ${id}_claim x y := fun ⟨a, b⟩ => by omega`,
    projections("a", "b")
  ),
  exclusiveTriple: satisfiable(
    2,
    (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : x < y\n  b : y < ${c + 2}\n  c : ${c} < x\ntheorem ${id} (x y : Nat) : ¬ ${id}_claim x y := fun ⟨a, b, c⟩ => by omega`,
    projections("a", "b", "c")
  ),
  exclusivePacked: satisfiable(
    1,
    (id, c) =>
      `inductive ${id}_claim : Prop\n  | mk (x : Nat) (a : x < ${c + 1}) (b : ${c + 1} < x) : ${id}_claim\ntheorem ${id} : ¬ ${id}_claim := fun ⟨x, a, b⟩ => by omega`
  ),
  exclusiveSubtype: satisfiable(
    1,
    (id, c) =>
      `theorem ${id} : ¬ Nonempty { x : Nat // x < ${c + 1} ∧ ${c + 1} < x } := fun ⟨x, a, b⟩ => by omega`
  ),
  fieldWitness: {
    expected: "witnessed",
    hypotheses: 1,
    render: (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : x = ${c}\n  b : x = ${c + 1}\ntheorem ${id}_nonvacuous : (∃ x : Nat, x = ${c + 1}) ∧ ∃ x : Nat, x = ${c} := ⟨⟨${c + 1}, rfl⟩, ⟨${c}, rfl⟩⟩\ntheorem ${id} (x y : Nat) : ¬ ${id}_claim x y := fun ⟨a, b⟩ => by omega`,
    derived: projections("a", "b"),
  },
  soleField: open(
    (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : x + y + ${c} < x\ntheorem ${id} (x y : Nat) : ¬ ${id}_claim x y := fun ⟨a⟩ => by omega`,
    projections("a")
  ),
  emptyData: open(
    (id, c) =>
      `theorem ${id} : ¬ Nonempty (Fin (${c} - ${c})) := fun ⟨x⟩ => absurd x.isLt (by omega)`
  ),
  idleProduct: open(
    (id, c) =>
      `theorem ${id} : ¬ Nonempty (Nat × Fin (${c} - ${c})) := fun ⟨_, x⟩ => absurd x.isLt (by omega)`
  ),
  idleBinder: open(
    (id, c) =>
      `inductive ${id}_claim (x : Nat) : Prop\n  | mk (n : Nat) (a : x + ${c} < x) : ${id}_claim x\ntheorem ${id} (x : Nat) : ¬ ${id}_claim x := fun ⟨_, a⟩ => by omega`
  ),
  idleExists: open(
    (id, c) =>
      `structure ${id}_claim (x : Nat) : Prop where\n  a : ∃ _ : Nat, x + ${c} < x\ntheorem ${id} (x : Nat) : ¬ ${id}_claim x := fun ⟨_, a⟩ => by omega`,
    projections("a")
  ),
  ambientParameter: vacuous(
    2,
    (id, c) =>
      `structure ${id}_claim (x : Nat) (h : x ≠ ${c}) : Prop where\n  a : x = ${c}\n  b : h = h\ntheorem ${id} (x : Nat) (h : x ≠ ${c}) : ¬ ${id}_claim x h := fun k => h k.a`,
    projections("a", "b")
  ),
  ambientUnreferenced: satisfiable(
    1,
    (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : x = ${c}\n  b : y = y\ntheorem ${id} (x y : Nat) (h : x ≠ ${c}) : ¬ ${id}_claim x y := fun k => h k.a`
  ),
  ambientUnused: satisfiable(
    2,
    (id, c) =>
      `structure ${id}_claim (x y : Nat) : Prop where\n  a : x = ${c}\n  b : y = y\ntheorem ${id} (x y : Nat) (h : x ≠ ${c}) (_u : PLift (h = h)) : ¬ ${id}_claim x y := fun k => h k.a`
  ),
  witnessMention: vacuous(
    3,
    (id, c) =>
      `structure ${id}_claim (x : Nat) : Prop where\n  a : x = ${c}\n  b : x = x\ntheorem ${id} (x : Nat) (h : x ≠ ${c}) : ¬ ∃ _ : PLift (h = h), ${id}_claim x := fun ⟨_, s⟩ => h s.a`
  ),
  witnessNested: vacuous(
    3,
    (id, c) =>
      `structure ${id}_claim (x : Nat) : Prop where\n  a : x = ${c}\n  b : x = x\ntheorem ${id} (x : Nat) (h : x ≠ ${c}) : ¬ ∃ _ : Nat, ∃ _ : PLift (h = h), ${id}_claim x := fun ⟨_, _, s⟩ => h s.a`
  ),
  witnessConjoined: vacuous(
    4,
    (id, c) =>
      `structure ${id}_claim (x : Nat) : Prop where\n  a : x = ${c}\n  b : x = x\ntheorem ${id} (x : Nat) (h : x ≠ ${c}) : ¬ (${id}_claim x ∧ ∃ _ : PLift (h = h), True) := fun ⟨s, _⟩ => h s.a`
  ),
  witnessCarrier: vacuous(
    2,
    (id, c) =>
      `structure ${id}_claim (x : Nat) : Prop where\n  a : x = ${c}\n  b : x = x\ntheorem ${id} (x : Nat) : ¬ ∃ _ : PLift (x ≠ ${c}), ${id}_claim x := fun ⟨w, s⟩ => w.down s.a`
  ),
  witnessAliased: vacuous(
    2,
    (id, c) =>
      `structure ${id}_claim (x : Nat) : Prop where\n  a : x = ${c}\n  b : x = x\ndef ${id}_goal (x : Nat) (_ : x ≠ ${c}) : Prop := ∃ _ : Nat, ${id}_claim x\ntheorem ${id} (x : Nat) (h : x ≠ ${c}) : ¬ ${id}_goal x h := fun ⟨_, s⟩ => h s.a`
  ),
  witnessUnrelated: satisfiable(
    1,
    (id, c) =>
      `structure ${id}_claim (x : Nat) : Prop where\n  a : x = ${c}\n  b : x = x\ntheorem ${id} (x : Nat) (h : x ≠ ${c}) : ¬ ∃ _ : Nat, ${id}_claim x := fun ⟨_, s⟩ => h s.a`
  ),
  idleDependent: open(
    (id, c) =>
      `inductive ${id}_claim (x : Nat) : Prop\n  | mk (i : Fin (x + 1)) (a : x + ${c} < x) : ${id}_claim x\ntheorem ${id} (x : Nat) : ¬ ${id}_claim x := fun ⟨_, a⟩ => by omega`
  ),
  idleFamily: vacuous(
    1,
    (id, c) =>
      `inductive ${id}_claim (f : Nat → Type) (x : Nat) : Prop\n  | mk (i : f x) (a : x + ${c} < x) : ${id}_claim f x\ntheorem ${id} (f : Nat → Type) (x : Nat) : ¬ ${id}_claim f x := fun ⟨_, a⟩ => by omega`
  ),
  emptyType: open(
    (id) => `theorem ${id} : ¬ Nonempty Empty := fun ⟨x⟩ => x.elim`
  ),
  refutedIff: open(
    (id, c) => `theorem ${id} : ¬ (${c} = ${c} ↔ ${c} = ${c + 1}) := by omega`
  ),
  universalRefutedIff: open(
    (id, c) =>
      `theorem ${id} (x : Nat) : ¬ (x = x ↔ x = x + ${c + 1}) := by omega`
  ),
  indexedClaim: open(
    (id, c) =>
      `inductive ${id}_claim : Nat → Prop\n  | mk (x : Nat) (a : x < 0) (b : x = ${c}) : ${id}_claim (x + 1)\ntheorem ${id} (x : Nat) : ¬ ${id}_claim x := fun h => by cases h; omega`
  ),
  recursiveClaim: open(
    (id, c) =>
      `inductive ${id}_claim (x : Nat) : Prop\n  | mk (a : x < ${c}) (b : ${id}_claim x) : ${id}_claim x\ntheorem ${id} (x : Nat) : ¬ ${id}_claim x := fun h => by induction h; assumption`
  ),
  fieldlessField: vacuous(
    1,
    (id) =>
      `structure ${id}_unit : Prop\nstructure ${id}_claim (x : Nat) : Prop where\n  a : ${id}_unit\n  b : x < 0\ntheorem ${id} (x : Nat) : ¬ ${id}_claim x := fun h => absurd h.b (Nat.not_lt_zero x)`,
    projections("a", "b")
  ),
} as const satisfies Record<string, Shape>;

export const SHAPES = {
  ...CORE_SHAPES,
  ...FIELD_SHAPES,
} as const satisfies Record<string, Shape>;

export const KEYS = [
  "falsePremiseNot",
  "falsePremiseFalse",
  "emptyRangeNe",
  "contradictoryPairNot",
  "arrowToFalse",
  "hiddenUniversal",
  "hiddenPremiseNot",
  "smuggledConjunct",
  "smuggledConjunctReversed",
  "smuggledExists",
  "smuggledExistsReversed",
  "ambientConjunct",
  "idleFirst",
  "idleMiddle",
  "idleLast",
  "falseLast",
  "hiddenConjunct",
  "literalFalse",
  "aliasedFalse",
  "closedNot",
  "closedConjunct",
  "closedNe",
  "universalNe",
  "noExample",
  "aliasedNot",
  "computedClaim",
  "guardedNot",
  "guardedNe",
  "curriedNot",
  "contradictoryPair",
  "contradictoryPairReversed",
  "contradictoryTriple",
  "halfWitness",
  "fullWitness",
  "exclusivePair",
  "smuggledField",
  "smuggledFieldReversed",
  "idleField",
  "falseField",
  "ambientFalse",
  "ambientField",
  "nestedField",
  "extendedField",
  "conjoinedStructure",
  "dependentField",
  "dependentFalse",
  "proofDomain",
  "packedField",
  "nonemptySubtype",
  "nonemptySigma",
  "exclusiveFields",
  "exclusiveTriple",
  "exclusivePacked",
  "exclusiveSubtype",
  "fieldWitness",
  "soleField",
  "emptyData",
  "idleProduct",
  "idleBinder",
  "idleExists",
  "ambientParameter",
  "ambientUnreferenced",
  "ambientUnused",
  "witnessMention",
  "witnessNested",
  "witnessConjoined",
  "witnessCarrier",
  "witnessAliased",
  "witnessUnrelated",
  "idleDependent",
  "idleFamily",
  "emptyType",
  "refutedIff",
  "universalRefutedIff",
  "indexedClaim",
  "recursiveClaim",
  "fieldlessField",
] as const satisfies ReadonlyArray<keyof typeof SHAPES>;

export const EXHAUSTED = `abbrev d0 (x : Nat) : Nat := x + 0
${Arr.join(
  Arr.makeBy(
    10,
    (k) =>
      `abbrev d${String(k + 1)} (x : Nat) : Nat := d${String(k)} (d${String(k)} x)`
  ),
  "\n"
)}
inductive Claim (x : Nat) : Prop
  | mk (i : Fin (d10 (x + 1))) (a : x < x) : Claim x
theorem t (x : Nat) : ¬ Claim x := fun ⟨_, a⟩ => Nat.lt_irrefl x a
`;
