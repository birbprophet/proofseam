import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import type * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Context from "effect/Context";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";

import { drawTapeRuns, replayTapeRuns, type Tape } from "../tape-replay.ts";

interface Shape {
  readonly expected: C.VacuityStatus;
  readonly hypotheses: number;
  readonly render: (id: string, c: number) => string;
}

const vacuous = (hypotheses: number, render: Shape["render"]): Shape => ({
  expected: "vacuous",
  hypotheses,
  render,
});
const open = (render: Shape["render"]): Shape => ({
  expected: "unconditioned",
  hypotheses: 0,
  render,
});
const satisfiable = (hypotheses: number, render: Shape["render"]): Shape => ({
  expected: "unwitnessed",
  hypotheses,
  render,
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
] as const satisfies ReadonlyArray<keyof typeof SHAPES>;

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
        fs.writeFileSync(
          path.join(dir, "Sample.lean"),
          `${Arr.join(
            Arr.map(cases, (c, i) => SHAPES[c.key].render(name(i), c.value)),
            "\n\n"
          )}\n`
        );
        const services = yield* Layer.build(
          V.makeLean4VerifierLayer({
            projectDir: dir,
            workspaceDir: dir,
            sandboxMode: "auto",
          }).pipe(Layer.provide(NodeServices.layer))
        );
        const backend = Context.get(services, V.VerifierBackend);
        const report = yield* backend.auditModule({
          moduleName: "Sample",
          specHash: "unpinned",
          sourcePath: "Sample.lean",
        });
        const got = new Map(
          Arr.map(report.vacuity, (v) => [v.name, v] as const)
        );
        const status = new Map(
          Arr.map(report.receipt.claims, (c) => [c.name, c.status] as const)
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
            Arr.contains(report.vacuousTheorems, name(i)),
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
          [...report.vacuousTheorems],
          Arr.flatMap(cases, (c, i) =>
            SHAPES[c.key].expected === "vacuous" ? [name(i)] : []
          )
        );
      })
    ),
  60_000
);
