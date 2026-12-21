import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/Schema";

import * as T from "./helpers.ts";

const f = "def f (x : Nat) : Nat := x + 1\n";
const theorem = (body: string) =>
  `${f}theorem conj (x : Nat) (h : x ≥ 10) : ${body} := by unfold f; omega\n`;
const clausesOf = (report: W.WitnessReport) =>
  T.F.finding(report, "conj")?.clauses ?? [];
const directions = (report: W.WitnessReport) =>
  A.map(clausesOf(report), (c) => `${String(c.index)}:${c.direction}`);

describe("@proofseam/core/witness conjunction clause verdicts", () => {
  it("decodes and renders optional per-clause findings backward-compatibly", () => {
    const report = T.F.reportFixture([
      {
        name: "conj",
        declKind: "theorem",
        kind: "SILENT_WEAKENING",
        direction: "weaker",
        coveringTheorems: [],
        unfoldedDeps: [],
        detail: "head weaker than base",
        unmentioned: false,
        clauses: [
          {
            index: 0,
            direction: "equivalent",
            base: "f x ≥ x",
            head: "f x ≥ x",
          },
          {
            index: 1,
            direction: "weaker",
            base: "f x ≥ 8",
            head: "f x ≥ 7",
            witness: {
              input: "x = 8",
              baseOutcome: "false",
              headOutcome: "true",
            },
          },
        ],
      },
    ]);
    const decoded = S.decodeSync(S.fromJsonString(W.WitnessReport))(
      JSON.stringify(report)
    );
    const clauses = clausesOf(decoded);
    assert.deepStrictEqual(
      A.map(clauses, (c) => `${String(c.index)}:${c.direction}`),
      ["0:equivalent", "1:weaker"]
    );
    assert.strictEqual(clauses[1]?.witness?.input, "x = 8");
    const rendered = W.renderPrReport(decoded);
    assert.include(rendered, "clauses: [0] equivalent, [1] weaker");
    assert.include(rendered, "`x = 8`: base=`false`, head=`true`");
    const legacy = T.F.reportFixture([
      {
        name: "plain",
        declKind: "theorem",
        kind: "SILENT_WEAKENING",
        direction: "weaker",
        coveringTheorems: [],
        unfoldedDeps: [],
        detail: "head weaker than base",
        unmentioned: false,
      },
    ]);
    const decodedLegacy = S.decodeSync(S.fromJsonString(W.WitnessReport))(
      JSON.stringify(legacy)
    );
    assert.isUndefined(T.F.finding(decodedLegacy, "plain")?.clauses);
    assert.isTrue(
      S.is(W.ClauseVerdict)({
        index: 0,
        direction: "incomparable",
        base: "True",
        head: "True",
      })
    );
  });

  it.live("keeps theorem hypotheses in per-clause verdicts and witnesses", () =>
    E.gen(function* () {
      const [repro, weak] = yield* E.all(
        [
          W.diffLeanSpecs({
            baseSource:
              "theorem conj (x : Nat) (h : x ≥ 10) : x ≥ 5 ∧ x ≥ 0 := by omega\n",
            headSource:
              "theorem conj (x : Nat) (h : x ≥ 10) : x ≥ 3 ∧ x ≥ 0 := by omega\n",
          }),
          W.diffLeanSpecs({
            baseSource: theorem("f x ≥ x ∧ f x ≥ 11 ∧ f x ≥ 1"),
            headSource: theorem("f x ≥ x ∧ f x ≥ 10 ∧ f x ≥ 1"),
          }),
        ],
        { concurrency: 2 }
      );
      assert.strictEqual(repro.verdict, "SILENT_WEAKENING");
      assert.isFalse(
        A.some(clausesOf(repro), (c) => c.witness?.input === "x = 3")
      );
      assert.strictEqual(weak.verdict, "SILENT_WEAKENING");
      assert.deepStrictEqual(directions(weak), [
        "0:equivalent",
        "1:weaker",
        "2:equivalent",
      ]);
      const w = clausesOf(weak)[1]?.witness;
      assert.isTrue(w === undefined || w.input === "x = 10");
    })
  );

  it.live(
    "matches reordered clauses semantically without contradicting the verdict",
    () =>
      E.gen(function* () {
        const report = yield* W.diffLeanSpecs({
          baseSource:
            "theorem conj (x : Nat) (h : x ≥ 10) : x ≥ 5 ∧ x ≥ 0 := by omega\n",
          headSource:
            "theorem conj (x : Nat) (h : x ≥ 10) : x ≥ 0 ∧ x ≥ 5 := by omega\n",
        });
        assert.strictEqual(report.verdict, "REFACTOR_ONLY");
        assert.isFalse(report.blocking);
        const whole = T.F.finding(report, "conj");
        assert.strictEqual(whole?.kind, "REFACTOR_ONLY");
        assert.strictEqual(whole?.direction, "equivalent");
        assert.deepStrictEqual(directions(report), [
          "0:equivalent",
          "1:equivalent",
        ]);
      })
  );

  it.live("reports per-clause strengthening without changing the verdict", () =>
    E.gen(function* () {
      const report = yield* W.diffLeanSpecs({
        baseSource: theorem("f x ≥ x ∧ f x ≥ 10 ∧ f x ≥ 1"),
        headSource: theorem("f x ≥ x ∧ f x ≥ 11 ∧ f x ≥ 1"),
      });
      assert.strictEqual(report.verdict, "SPEC_CHANGED");
      assert.isFalse(report.blocking);
      const whole = T.F.finding(report, "conj");
      assert.strictEqual(whole?.kind, "SPEC_CHANGED");
      assert.strictEqual(whole?.direction, "stronger");
      assert.deepStrictEqual(directions(report), [
        "0:equivalent",
        "1:stronger",
        "2:equivalent",
      ]);
      assert.isUndefined(clausesOf(report)[1]?.witness);
    })
  );

  it.live("preserves an equivalent whole-theorem verdict across clauses", () =>
    E.gen(function* () {
      const report = yield* W.diffLeanSpecs({
        baseSource: theorem("f x ≥ x ∧ f x = x + 1"),
        headSource: theorem("x ≤ f x ∧ f x = x + 1"),
      });
      assert.strictEqual(report.verdict, "REFACTOR_ONLY");
      assert.isFalse(report.blocking);
      const whole = T.F.finding(report, "conj");
      assert.strictEqual(whole?.kind, "REFACTOR_ONLY");
      assert.strictEqual(whole?.direction, "equivalent");
      assert.deepStrictEqual(directions(report), [
        "0:equivalent",
        "1:equivalent",
      ]);
    })
  );

  it.live(
    "pads mismatched clause counts with True and keeps later clauses aligned",
    () =>
      E.gen(function* () {
        const report = yield* W.diffLeanSpecs({
          baseSource:
            "theorem conj (x : Nat) : x + 1 ≥ 1 ∧ x + 1 ≥ 0 := by omega\n",
          headSource:
            "theorem conj (x : Nat) : x + 1 ≥ 1 ∧ x + 1 ≥ 0 ∧ x + 1 = x + 1 := by omega\n",
        });
        assert.strictEqual(report.verdict, "REFACTOR_ONLY");
        assert.isFalse(report.blocking);
        assert.deepStrictEqual(directions(report), [
          "0:equivalent",
          "1:equivalent",
          "2:equivalent",
        ]);
        assert.strictEqual(clausesOf(report)[2]?.base, "True");
      })
  );

  it.live(
    "reports incomparable clauses without contradicting the verdict",
    () =>
      E.gen(function* () {
        const pre = `def p : Nat → Prop
  | 0 => True
  | n + 1 => p n
def q : Nat → Prop
  | 0 => True
  | n + 1 => q n
theorem p_all (x : Nat) : p x := by induction x with | zero => trivial | succ n ih => exact ih
theorem q_all (x : Nat) : q x := by induction x with | zero => trivial | succ n ih => exact ih
`;
        const report = yield* W.diffLeanSpecs({
          baseSource:
            pre +
            "theorem conj (x : Nat) : x = x ∧ p x := by constructor; rfl; exact p_all x\n",
          headSource:
            pre +
            "theorem conj (x : Nat) : x = x ∧ q x := by constructor; rfl; exact q_all x\n",
        });
        assert.strictEqual(report.verdict, "SPEC_CHANGED");
        const whole = T.F.finding(report, "conj");
        assert.strictEqual(whole?.direction, "incomparable");
        assert.deepStrictEqual(directions(report), [
          "0:equivalent",
          "1:incomparable",
        ]);
      })
  );
});
