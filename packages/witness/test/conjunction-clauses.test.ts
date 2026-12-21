import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/witness";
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

describe("@proofseam/witness conjunction clause verdicts", () => {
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
            base: "f x ≥ 11",
            head: "f x ≥ 10",
            witness: {
              input: "x = 9",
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
    assert.strictEqual(clauses[1]?.witness?.input, "x = 9");
    const rendered = W.renderPrReport(decoded);
    assert.include(rendered, "clauses: [0] equivalent, [1] weaker");
    assert.include(rendered, "`x = 9`: base=`false`, head=`true`");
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
        direction: "equivalent",
        base: "True",
        head: "True",
      })
    );
  });

  it.live("reports per-clause weakening with a minimal counterexample", () =>
    E.gen(function* () {
      const report = yield* W.diffLeanSpecs({
        baseSource: theorem("f x ≥ x ∧ f x ≥ 11 ∧ f x ≥ 1"),
        headSource: theorem("f x ≥ x ∧ f x ≥ 10 ∧ f x ≥ 1"),
      });
      assert.strictEqual(report.verdict, "SILENT_WEAKENING");
      assert.isTrue(report.blocking);
      const whole = T.F.finding(report, "conj");
      assert.strictEqual(whole?.kind, "SILENT_WEAKENING");
      assert.strictEqual(whole?.direction, "weaker");
      assert.deepStrictEqual(directions(report), [
        "0:equivalent",
        "1:weaker",
        "2:equivalent",
      ]);
      assert.deepStrictEqual(clausesOf(report)[1]?.witness, {
        input: "x = 9",
        baseOutcome: "false",
        headOutcome: "true",
      });
      assert.include(W.renderPrReport(report), "[1] weaker");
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
});
