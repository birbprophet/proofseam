import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as V from "@proofseam/verifier/vacuity-gate";
import * as Arr from "effect/Array";

const planOf = (source: string, target = "t") =>
  Arr.map(V.generateMutations({ source, target }), (m) => [
    m.spec.kind,
    m.statement,
  ]);

describe("Layer B mutation planner", () => {
  it("drops unreferenced binder hypotheses across comparison, prefix, and goal forms", () => {
    assert.deepEqual(
      planOf(
        "theorem t (x : Nat) (_h : (x > 0)) : x < x + 1 := Nat.lt_succ_self x\n"
      ),
      [
        ["dropHypothesis", "∀ (x : Nat), x < x + 1"],
        [
          "swapConstant",
          "∀ (x : Nat) (_ : (x > 0)), (x < x + 2) ∧ (x < x + 0)",
        ],
        ["flipComparison", "∀ (x : Nat) (_ : (x > 0)), x ≥ x + 1"],
        ["negateConclusion", "∀ (x : Nat) (_ : (x > 0)), ¬ (x < x + 1)"],
      ]
    );
    assert.deepEqual(
      planOf(
        "theorem t (x : Nat) (_h : Nat.lt 0 x) : x < x + 1 := Nat.lt_succ_self x\n"
      ),
      [
        ["dropHypothesis", "∀ (x : Nat), x < x + 1"],
        [
          "swapConstant",
          "∀ (x : Nat) (_ : Nat.lt 0 x), (x < x + 2) ∧ (x < x + 0)",
        ],
        ["flipComparison", "∀ (x : Nat) (_ : Nat.lt 0 x), x ≥ x + 1"],
        ["negateConclusion", "∀ (x : Nat) (_ : Nat.lt 0 x), ¬ (x < x + 1)"],
      ]
    );
    assert.deepEqual(
      planOf(
        "theorem t : ∀ x > 0, x < x + 1 := fun x _ => Nat.lt_succ_self x\n"
      ),
      [
        ["dropHypothesis", "∀ x , x < x + 1"],
        ["swapConstant", "∀ x > 0, (x < x + 2) ∧ (x < x + 0)"],
        ["flipComparison", "∀ x > 0, x ≥ x + 1"],
        ["negateConclusion", "∀ x > 0, ¬ (x < x + 1)"],
      ]
    );
  });

  it("falls back to header comparison when goal lacks one and omits swapConstant without positive literal", () => {
    assert.deepEqual(
      planOf("theorem t (x : Nat) (h : x > 0) : P := by exact h\n"),
      [
        ["dropHypothesis", "∀ (x : Nat), P"],
        ["flipComparison", "∀ (x : Nat) (_ : x ≤ 0), P"],
        ["negateConclusion", "∀ (x : Nat) (_ : x > 0), ¬ (P)"],
      ]
    );
    assert.deepEqual(
      planOf(
        "theorem t (x : Nat) (P : x > 0 → Prop) (h : x > 0) : P h := by trivial\n"
      ),
      [
        ["flipComparison", "∀ (x : Nat) (P : x ≤ 0 → Prop) (h : x > 0), P h"],
        [
          "negateConclusion",
          "∀ (x : Nat) (P : x > 0 → Prop) (h : x > 0), ¬ (P h)",
        ],
      ]
    );
  });

  it("fails closed on ambiguous, missing, malformed, unclosed, or oversized headers", () => {
    assert.isEmpty(
      V.generateMutations({
        source: "theorem t : True := trivial\ntheorem t : True := trivial\n",
        target: "t",
      })
    );
    assert.isEmpty(
      V.generateMutations({
        source: "theorem other : True := trivial\n",
        target: "t",
      })
    );
    assert.isEmpty(
      V.generateMutations({
        source: "/- unclosed comment theorem t : True := trivial\n",
        target: "t",
      })
    );
    assert.isEmpty(
      V.generateMutations({
        source: 'def s := r#"unclosed\ntheorem t : True := trivial\n',
        target: "t",
      })
    );
    assert.isEmpty(
      V.generateMutations({
        source: "theorem t where x : Nat := 0\n",
        target: "t",
      })
    );
    const many = Arr.join(
      Arr.map(Arr.range(1, 65), (i) => `(h${i} : Prop)`),
      " "
    );
    assert.isEmpty(
      V.generateMutations({
        source: `theorem t ${many} : True := trivial\n`,
        target: "t",
      })
    );
    assert.strictEqual(
      V.generateMutations({
        source: "theorem t (x : Nat) : x = 0 := rfl\n",
        target: "t",
      })[0]?.spec.sourceHash,
      C.sha256Digest("theorem t (x : Nat) : x = 0 := rfl\n")
    );
  });
});
