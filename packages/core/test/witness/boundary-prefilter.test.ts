import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as E from "effect/Effect";

import * as T from "./helpers.ts";

const witness = (report: W.WitnessReport, name: string) =>
  T.F.finding(report, name)?.witness;

describe("@proofseam/core/witness dynamic boundary pre-filter", () => {
  const cases: ReadonlyArray<
    readonly [string, string, string, string, string, string]
  > = [
    [
      "nat",
      "def p (x : Nat) : Prop := x < 2\n",
      "def p (x : Nat) : Prop := x < 1\n",
      "x = 1",
      "true",
      "false",
    ],
    [
      "int",
      "def p (x : Int) : Prop := x ≥ -1\n",
      "def p (x : Int) : Prop := x ≥ 0\n",
      "x = Int.negSucc 0",
      "true",
      "false",
    ],
    [
      "list",
      "def p (xs : List Nat) : Prop := xs = [0]\n",
      "def p (xs : List Nat) : Prop := xs = [1]\n",
      "xs = [1]",
      "false",
      "true",
    ],
    [
      "bool",
      "def p (b : Bool) : Prop := b = true\n",
      "def p (b : Bool) : Prop := b = false\n",
      "b = false",
      "false",
      "true",
    ],
  ];
  for (const [
    label,
    baseSource,
    headSource,
    input,
    baseOutcome,
    headOutcome,
  ] of cases) {
    it.live(`certifies decidable ${label} boundary witness through Lean`, () =>
      E.gen(function* () {
        const report = yield* W.diffLeanSpecs({ baseSource, headSource });
        const w = witness(report, "p");
        assert.strictEqual(report.verdict, "UNCOVERED_CHANGE", label);
        assert.strictEqual(w?.input, input, label);
        assert.strictEqual(w?.baseOutcome, baseOutcome, label);
        assert.strictEqual(w?.headOutcome, headOutcome, label);
      })
    );
  }
  it.live("certifies decidable theorem precondition witness", () =>
    E.gen(function* () {
      const report = yield* W.diffLeanSpecs({
        baseSource:
          "def f (x : Nat) : Nat := x\ntheorem t (x : Nat) (h : x < 2) : f x < 2 := by unfold f; omega\n",
        headSource:
          "def f (x : Nat) : Nat := x\ntheorem t (x : Nat) (h : x < 1) : f x < 2 := by unfold f; omega\n",
      });
      const w = witness(report, "t");
      assert.strictEqual(report.verdict, "SILENT_WEAKENING");
      assert.strictEqual(
        `${w?.input}/${w?.baseOutcome}/${w?.headOutcome}`,
        "x = 1/precondition=true/precondition=false"
      );
    })
  );
  it.live("falls through for boundary-passing predicates", () =>
    E.gen(function* () {
      const report = yield* W.diffLeanSpecs({
        baseSource: "def p (x : Nat) : Prop := x = 42\n",
        headSource: "def p (x : Nat) : Prop := x = 43\n",
      });
      const w = witness(report, "p");
      assert.strictEqual(report.verdict, "UNCOVERED_CHANGE");
      assert.strictEqual(
        `${w?.input}/${w?.baseOutcome}/${w?.headOutcome}`,
        "x = 42/true/false"
      );
    })
  );
  it.live(
    "falls through for non-decidable predicates without regressions",
    () =>
      E.gen(function* () {
        const report = yield* W.diffLeanSpecs({
          baseSource:
            "def p (R : Nat → Nat → Prop) (x : Nat) : Prop := R x x\n",
          headSource:
            "def p (R : Nat → Nat → Prop) (x : Nat) : Prop := R x x ∧ True\n",
        });
        const f = T.F.finding(report, "p");
        assert.strictEqual(report.verdict, "REFACTOR_ONLY");
        assert.isFalse(report.blocking);
        assert.strictEqual(f?.direction, "equivalent");
        assert.isUndefined(f?.witness);
        assert.strictEqual(T.sum(report), "REFACTOR_ONLY/false");
      })
  );
});
