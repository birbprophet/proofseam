import * as Arr from "effect/Array";

import type { VacuityStatus } from "../../contract/receipt/verification.ts";

export interface Shape {
  readonly expected: VacuityStatus;
  readonly hypotheses: number;
  readonly render: (id: string, c: number) => string;
  readonly derived?: (id: string) => ReadonlyArray<string>;
}

const projections =
  (...fields: ReadonlyArray<string>) =>
  (id: string): ReadonlyArray<string> =>
    Arr.map(fields, (field) => `${id}_claim.${field}`);
const none = (): ReadonlyArray<string> => [];
const vacuous = (
  hypotheses: number,
  render: Shape["render"],
  derived: (id: string) => ReadonlyArray<string> = none
): Shape => ({
  expected: "vacuous",
  hypotheses,
  render,
  derived,
});
const open = (
  render: Shape["render"],
  derived: (id: string) => ReadonlyArray<string> = none
): Shape => ({
  expected: "unconditioned",
  hypotheses: 0,
  render,
  derived,
});
const satisfiable = (
  hypotheses: number,
  render: Shape["render"],
  derived: (id: string) => ReadonlyArray<string> = none
): Shape => ({
  expected: "unwitnessed",
  hypotheses,
  render,
  derived,
});

export const shapeOps = {
  open,
  projections,
  satisfiable,
  vacuous,
};

export const CORE_SHAPES = {
  falsePremiseNot: vacuous(
    1,
    (id, c) => `theorem ${id} (h : False) : ¬ (${c} = ${c}) := h.elim`
  ),
  falsePremiseFalse: vacuous(
    1,
    (id) => `theorem ${id} (h : False) : False := h`
  ),
  emptyRangeNe: vacuous(
    1,
    (id, c) =>
      `theorem ${id} (x : Nat) (h : x < 0) : x ≠ ${c} := absurd h (Nat.not_lt_zero x)`
  ),
  contradictoryPairNot: vacuous(
    2,
    (id, c) =>
      `theorem ${id} (x : Nat) (h : x < ${c}) (k : ${c} < x) : ¬ (x = x) := by omega`
  ),
  arrowToFalse: vacuous(
    1,
    (id, c) => `theorem ${id} : ${c} = ${c + 1} → False := by omega`
  ),
  hiddenUniversal: vacuous(
    1,
    (id, c) =>
      `def ${id}_goal : Prop := ∀ x : Nat, x < 0 → x = ${c}\ntheorem ${id} : ${id}_goal := fun x h => absurd h (Nat.not_lt_zero x)`
  ),
  hiddenPremiseNot: vacuous(
    1,
    (id, c) =>
      `def ${id}_goal : Prop := False → ¬ (${c} = ${c})\ntheorem ${id} : ${id}_goal := fun h => h.elim`
  ),
  smuggledConjunct: vacuous(
    1,
    (id, c) =>
      `theorem ${id} (x : Nat) : ¬ (x < 0 ∧ x = ${c}) := fun h => absurd h.1 (Nat.not_lt_zero x)`
  ),
  smuggledConjunctReversed: vacuous(
    1,
    (id, c) =>
      `theorem ${id} (x : Nat) : ¬ (x = ${c} ∧ x < 0) := fun h => absurd h.2 (Nat.not_lt_zero x)`
  ),
  smuggledExistsReversed: vacuous(
    1,
    (id, c) =>
      `theorem ${id} : ¬ ∃ x : Nat, x = ${c} ∧ x < 0 := fun ⟨x, _, h⟩ => absurd h (Nat.not_lt_zero x)`
  ),
  ambientConjunct: vacuous(
    2,
    (id, c) =>
      `theorem ${id} (x y : Nat) (k : x < ${c}) : ¬ (y = ${c} ∧ ${c} < x) := by omega`
  ),
  idleFirst: vacuous(
    2,
    (id, c) =>
      `theorem ${id} (x y : Nat) : ¬ (y = ${c} ∧ x = 1 ∧ x = 2) := by omega`
  ),
  idleMiddle: vacuous(
    2,
    (id, c) =>
      `theorem ${id} (x y : Nat) : ¬ (x = 1 ∧ y = ${c} ∧ x = 2) := by omega`
  ),
  idleLast: vacuous(
    2,
    (id, c) =>
      `theorem ${id} (x y : Nat) : ¬ ((x = 1 ∧ x = 2) ∧ y = ${c}) := by omega`
  ),
  falseLast: vacuous(
    1,
    (id, c) => `theorem ${id} (x : Nat) : ¬ (x = ${c} ∧ False) := fun h => h.2`
  ),
  smuggledExists: vacuous(
    1,
    (id, c) =>
      `theorem ${id} : ¬ ∃ x : Nat, x < 0 ∧ x = ${c} := fun ⟨x, h, _⟩ => absurd h (Nat.not_lt_zero x)`
  ),
  hiddenConjunct: vacuous(
    1,
    (id, c) =>
      `def ${id}_claim : Prop := False ∧ ${c} = ${c}\ntheorem ${id} : ¬ ${id}_claim := fun h => h.1`
  ),
  literalFalse: vacuous(1, (id) => `theorem ${id} : ¬ False := id`),
  aliasedFalse: vacuous(
    1,
    (id) =>
      `def ${id}_claim : Prop := False\ntheorem ${id} : ¬ ${id}_claim := id`
  ),
  closedNot: open((id, c) => `theorem ${id} : ¬ (${c} = ${c + 1}) := by omega`),
  closedConjunct: vacuous(
    1,
    (id, c) =>
      `def ${id}_claim : Prop := ${c} = ${c + 1} ∧ ${c + 1} = ${c + 2}\ntheorem ${id} : ¬ ${id}_claim := by unfold ${id}_claim; omega`
  ),
  closedNe: open((id, c) => `theorem ${id} : ${c} ≠ ${c + 1} := by omega`),
  universalNe: open(
    (id, c) => `theorem ${id} (x : Nat) : x ≠ x + ${c + 1} := by omega`
  ),
  noExample: open(
    (id, c) => `theorem ${id} : ¬ ∃ x : Nat, x + ${c} < x := by omega`
  ),
  aliasedNot: open(
    (id, c) =>
      `def ${id}_goal : Prop := ¬ (${c} = ${c + 1})\ntheorem ${id} : ${id}_goal := by unfold ${id}_goal; omega`
  ),
  computedClaim: open(
    (id, c) =>
      `def ${id}_zero : Nat → Prop\n  | 0 => True\n  | _ + 1 => False\ntheorem ${id} : ¬ ${id}_zero ${c + 1} := id`
  ),
  guardedNot: satisfiable(
    1,
    (id, c) =>
      `theorem ${id} (x : Nat) (h : x < ${c + 1}) : ¬ (${c + 1} < x) := by omega`
  ),
  guardedNe: satisfiable(
    1,
    (id, c) =>
      `theorem ${id} (x : Nat) (h : x < ${c + 1}) : x ≠ ${c + 1} := by omega`
  ),
  curriedNot: satisfiable(
    1,
    (id, c) =>
      `theorem ${id} : ∀ x : Nat, x < ${c + 1} → ¬ (${c + 1} < x) := by omega`
  ),
  contradictoryPair: satisfiable(
    1,
    (id, c) =>
      `theorem ${id} (x : Nat) : ¬ (x = ${c} ∧ x = ${c + 1}) := by omega`
  ),
  contradictoryPairReversed: satisfiable(
    1,
    (id, c) =>
      `theorem ${id} (x : Nat) : ¬ (x = ${c + 1} ∧ x = ${c}) := by omega`
  ),
  contradictoryTriple: satisfiable(
    2,
    (id, c) =>
      `theorem ${id} (x y : Nat) : ¬ (x < y ∧ y < ${c + 2} ∧ ${c} < x) := by omega`
  ),
  halfWitness: satisfiable(
    1,
    (id, c) =>
      `theorem ${id}_nonvacuous : ∃ x : Nat, x < ${c + 1} := ⟨0, by omega⟩\ntheorem ${id} : ¬ ∃ x : Nat, x < ${c + 1} ∧ ${c + 1} < x := by omega`
  ),
  fullWitness: {
    expected: "witnessed",
    hypotheses: 1,
    render: (id, c) =>
      `theorem ${id}_nonvacuous : (∃ x : Nat, ${c + 1} < x) ∧ ∃ x : Nat, x < ${c + 1} := ⟨⟨${c + 2}, by omega⟩, ⟨0, by omega⟩⟩\ntheorem ${id} : ¬ ∃ x : Nat, x < ${c + 1} ∧ ${c + 1} < x := by omega`,
  },
  exclusivePair: satisfiable(
    1,
    (id, c) =>
      `theorem ${id} : ¬ ∃ x : Nat, x < ${c + 1} ∧ ${c + 1} < x := by omega`
  ),
} as const satisfies Record<string, Shape>;
