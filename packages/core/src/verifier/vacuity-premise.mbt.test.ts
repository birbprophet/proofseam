import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import type * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Context from "effect/Context";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { it } from "../split-suite.fake.ts";
import {
  drawTapeRuns,
  replayTapeRuns,
  type Tape,
} from "../tape-replay.fake.ts";
import { probeTheorems } from "./driver-probe.fake.ts";
import * as LeanServices from "./lean-services.fake.ts";

interface Shape {
  readonly expected: C.VacuityStatus;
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

const SHAPES = {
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
  closedConjunct: open(
    (id, c) =>
      `def ${id}_claim : Prop := ${c} = ${c + 1} ∧ ${c + 1} = ${c + 2}\ntheorem ${id} : ¬ ${id}_claim := fun h => by omega`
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
const KEYS = [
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
  "indexedClaim",
  "recursiveClaim",
  "fieldlessField",
] as const satisfies ReadonlyArray<keyof typeof SHAPES>;

const EXHAUSTED = `abbrev d0 (x : Nat) : Nat := x + 0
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

interface Case {
  readonly key: (typeof KEYS)[number];
  readonly value: number;
}

it.live(
  "separates refuted claims from contradictory premises",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const gen = (t: Tape): Case => ({
          key: t.pick(KEYS) ?? "closedNot",
          value: t.int(0, 400),
        });
        const drawn = drawTapeRuns({ seed: 0x7ac_187, runs: 24, gen });
        const fixed = Arr.map(KEYS, (key): Case => ({ key, value: 5 }));
        const cases = [...fixed, ...Arr.map(drawn, ({ value }) => value)];
        const dir = yield* Effect.acquireRelease(
          Effect.sync(() =>
            fs.realpathSync(
              fs.mkdtempSync(path.join(os.tmpdir(), "vacuity-premise-"))
            )
          ),
          (d) =>
            Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
        );
        const name = (i: number) => `t${String(i)}`;
        const bucketCount = 1;
        const buckets = Arr.makeBy(bucketCount, (b) =>
          Arr.filter(
            Arr.map(cases, (c, i) => [c, i] as const),
            ([, i]) => i % bucketCount === b
          )
        );
        const sampleModules = Arr.map(buckets, (bucket, b) => {
          const mod = `Sample${String(b)}`;
          fs.writeFileSync(
            path.join(dir, `${mod}.lean`),
            `${Arr.join(
              Arr.map(bucket, ([c, i]) =>
                SHAPES[c.key].render(name(i), c.value)
              ),
              "\n\n"
            )}\n`
          );
          return mod;
        });
        const driverCache = yield* Effect.acquireRelease(
          Effect.sync(() => V.makeLeanDriverCache()),
          (c) => Effect.sync(() => c.dispose())
        );
        const services = yield* Layer.build(
          V.makeLean4VerifierLayer({
            projectDir: dir,
            workspaceDir: dir,
            sandboxMode: "auto",
            driverCache,
          }).pipe(Layer.provide(LeanServices.layer))
        );
        const backend = Context.get(services, V.VerifierBackend);
        fs.writeFileSync(path.join(dir, "Exhausted.lean"), EXHAUSTED);
        const [sampleReports, exhausted] = yield* Effect.all(
          [
            Effect.forEach(
              sampleModules,
              (mod) =>
                backend.auditModule({
                  moduleName: mod,
                  specHash: "unpinned",
                  sourcePath: `${mod}.lean`,
                }),
              { concurrency: bucketCount }
            ),
            Effect.result(
              backend.auditModule({
                moduleName: "Exhausted",
                specHash: "unpinned",
                sourcePath: "Exhausted.lean",
              })
            ),
          ],
          { concurrency: 2 }
        );
        assert.include(
          Result.isFailure(exhausted) ? exhausted.failure.message : "accepted",
          "maximum recursion depth"
        );
        const got = new Map(
          Arr.flatMap(sampleReports, (report) =>
            Arr.map(report.vacuity, (v) => [v.name, v] as const)
          )
        );
        const status = new Map(
          Arr.flatMap(sampleReports, (report) =>
            Arr.map(report.receipt.claims, (c) => [c.name, c.status] as const)
          )
        );
        const vacuousTheorems = Arr.flatMap(
          sampleReports,
          (report) => report.vacuousTheorems
        );
        const judge = (c: Case, i: number) => {
          const { expected, hypotheses } = SHAPES[c.key];
          const label = `${c.key} ${String(c.value)}`;
          const outcome = got.get(name(i));
          assert.deepStrictEqual(
            [outcome?.status, outcome?.hypothesisCount],
            [expected, hypotheses],
            label
          );
          assert.strictEqual(
            status.get(name(i)),
            expected === "vacuous" ? "inconclusive" : "proven",
            label
          );
          assert.strictEqual(
            Arr.contains(vacuousTheorems, name(i)),
            expected === "vacuous",
            label
          );
        };
        yield* replayTapeRuns({
          drawn,
          gen,
          prop: (c, run) => Effect.sync(() => judge(c, fixed.length + run)),
        });
        for (const [i, c] of fixed.entries()) judge(c, i);
        assert.sameMembers(
          [...vacuousTheorems],
          Arr.flatMap(cases, (c, i) => {
            const shape: Shape = SHAPES[c.key];
            return [
              ...(shape.expected === "vacuous" ? [name(i)] : []),
              ...(shape.derived?.(name(i)) ?? []),
            ];
          })
        );
      })
    ),
  60_000
);

it.live(
  "classifies every premise shape directly with the vacuity predicate",
  () =>
    Effect.gen(function* () {
      const text = Arr.join(
        Arr.map(KEYS, (key, i) => SHAPES[key].render(`t${String(i)}`, 5)),
        "\n\n"
      );
      const output = yield* probeTheorems("vacuity")(text);
      const rows = new Map<string, string>();
      for (const line of Str.split("\n")(output)) {
        const [, name, result] = /^n:VAC:([^:]+):(.+)$/u.exec(line) ?? [];
        if (name === undefined || result === undefined) continue;
        assert.isFalse(rows.has(name), name);
        rows.set(name, result);
      }
      const verdict = yield* exhaustive({
        axes: { index: Arr.range(0, KEYS.length - 1) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const key = Arr.getUnsafe(KEYS, index);
            const shape = SHAPES[key];
            assert.strictEqual(
              rows.get(`t${String(index)}`),
              `${String(shape.hypotheses)}:${shape.expected}`,
              key
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  120_000
);

const compound = (t: Tape) => {
  const n = t.int(0, 12);
  const kind = t.int(0, 2);
  const last = kind === 2 ? n + 1 : n;
  let statement =
    kind === 0
      ? "True"
      : `(∀ x : Nat, x = ${String(n)} → x = ${String(last)} → True)`;
  let proof = kind === 0 ? "trivial" : "(fun _ _ _ => trivial)";
  let branch = "";
  const depth = t.int(1, 7);
  for (let i = 0; i < depth; i += 1) {
    const op = t.pick(["∧", "∨", "↔", "∃"]) ?? "∧";
    if (op === "∃") {
      branch = `E${branch}`;
      statement = `(∃ _ : Nat, ${statement})`;
      proof = `⟨0, ${proof}⟩`;
      continue;
    }
    const left = t.int(0, 1) === 1;
    branch = `${left ? "L" : "R"}${branch}`;
    const a = left ? proof : "trivial";
    const b = left ? "trivial" : proof;
    statement = left
      ? `(${statement} ${op} True)`
      : `(True ${op} ${statement})`;
    if (op === "∧") proof = `⟨${a}, ${b}⟩`;
    else if (op === "↔") proof = `⟨fun _ => ${b}, fun _ => ${a}⟩`;
    else proof = left ? `(Or.inl ${proof})` : `(Or.inr ${proof})`;
  }
  const equalities = n === last ? "2:unwitnessed" : "2:vacuous";
  const expected = kind === 0 ? "0:unconditioned" : equalities;
  return { statement, proof, expected, branch };
};

it.live(
  "classifies nested conclusions by the satisfiability of their local equalities",
  () =>
    Effect.gen(function* () {
      const drawn = drawTapeRuns({ seed: 0x161, runs: 96, gen: compound });
      const source = Arr.join(
        Arr.map(
          drawn,
          ({ value }, i) =>
            `theorem nested${String(i)} : ${value.statement} := ${value.proof}`
        ),
        "\n"
      );
      const output = yield* probeTheorems("vacuity")(source);
      const rows = Str.split("\n")(output);
      yield* replayTapeRuns({
        drawn,
        gen: compound,
        prop: ({ statement, expected, branch }, i) =>
          Effect.sync(() => {
            assert.include(
              rows,
              `n:VAC:nested${String(i)}:${expected}`,
              statement
            );
            if (expected === "2:vacuous")
              assert.include(
                rows,
                `n:PART:nested${String(i)}:${branch}`,
                statement
              );
          }),
      });
    }),
  120_000
);
