import { assert, describe, it } from "@effect/vitest";
import * as E from "effect/Effect";

import { H } from "./helpers.ts";

const { diff, eq, finding, rows } = H;
const cases = rows(
  [
    "nat || def p (x : Nat) : Prop := x < 2\n || def p (x : Nat) : Prop := x < 1\n || p || UNCOVERED_CHANGE || x = 1/true/false",
    "int || def p (x : Int) : Prop := x ≥ -1\n || def p (x : Int) : Prop := x ≥ 0\n || p || UNCOVERED_CHANGE || x = Int.negSucc 0/true/false",
    "list || def p (xs : List Nat) : Prop := xs = [0]\n || def p (xs : List Nat) : Prop := xs = [1]\n || p || UNCOVERED_CHANGE || xs = [1]/false/true",
    "bool || def p (b : Bool) : Prop := b = true\n || def p (b : Bool) : Prop := b = false\n || p || UNCOVERED_CHANGE || b = false/false/true",
    "theorem precondition || def f (x : Nat) : Nat := x\ntheorem t (x : Nat) (h : x < 2) : f x < 2 := by unfold f; omega\n || def f (x : Nat) : Nat := x\ntheorem t (x : Nat) (h : x < 1) : f x < 2 := by unfold f; omega\n || t || SILENT_WEAKENING || x = 1/precondition=true/precondition=false",
    "boundary-passing || def p (x : Nat) : Prop := x = 42\n || def p (x : Nat) : Prop := x = 43\n || p || UNCOVERED_CHANGE || x = 42/true/false",
  ],
  " || "
);

describe("@proofseam/core/witness dynamic boundary pre-filter", () => {
  it.live(
    "certifies decidable witnesses and falls through for non-decidable predicates",
    () =>
      E.gen(function* () {
        yield* E.forEach(
          cases,
          ([lbl, b, h, tgt, v, exp]) =>
            E.gen(function* () {
              const r = yield* diff(b ?? "", h ?? "");
              const w = finding(r, tgt ?? "")?.witness;
              eq(
                `${r.verdict}:${w?.input}/${w?.baseOutcome}/${w?.headOutcome}`,
                `${v}:${exp}`,
                lbl
              );
            }),
          { concurrency: 2 }
        );
        const r = yield* diff(
          "def p (R : Nat → Nat → Prop) (x : Nat) : Prop := R x x\n",
          "def p (R : Nat → Nat → Prop) (x : Nat) : Prop := R x x ∧ True\n"
        );
        eq(
          `${r.verdict}/${r.blocking}/${finding(r, "p")?.direction}`,
          "REFACTOR_ONLY/false/equivalent"
        );
        assert.isUndefined(finding(r, "p")?.witness);
      })
  );
});
