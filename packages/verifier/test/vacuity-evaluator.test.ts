import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as V from "@proofseam/verifier/vacuity-gate";
import * as Arr from "effect/Array";
import * as S from "effect/Schema";

const outcomes: ReadonlyArray<V.MutationOutcome> = [
  "killed",
  "survived",
  "timeout",
  "error",
];
const classes: ReadonlyArray<V.MutationClass> = [
  "negateConclusion",
  "dropHypothesis",
  "flipComparison",
  "swapConstant",
];
const spec = (kind: V.MutationClass, id: string): V.MutationSpec => ({
  target: "t",
  kind,
  sourceHash: C.sha256Digest("src"),
  mutantHash: C.sha256Digest(id),
});
const evalSealed = (ledger: V.MutationLedger) =>
  V.evaluateVacuityGate({
    ...ledger,
    digest: V.computeMutationLedgerDigest(ledger),
  });
const expectedVerdict = (
  first: V.MutationOutcome,
  second: V.MutationOutcome
): V.VacuityVerdict => {
  if (first === "survived" || second === "survived") return "vacuous";
  if (first === "killed" && second === "killed") return "sound";
  return "inconclusive";
};

describe("Layer B pure evaluator", () => {
  it("enforces outcome precedence exhaustively across all pairs", () => {
    const drop = spec("dropHypothesis", "d");
    const neg = spec("negateConclusion", "n");
    const req = [drop, neg];
    for (const first of outcomes) {
      for (const second of outcomes) {
        assert.strictEqual(
          evalSealed({
            required: req,
            results: [
              { spec: drop, outcome: first },
              { spec: neg, outcome: second },
            ],
          }),
          expectedVerdict(first, second)
        );
      }
    }
  });

  it("requires at least one non-negation mutant for sound verdict", () => {
    for (const kind of classes) {
      const m = spec(kind, kind);
      assert.strictEqual(
        evalSealed({
          required: [m],
          results: [{ spec: m, outcome: "killed" }],
        }),
        kind === "negateConclusion" ? "inconclusive" : "sound"
      );
    }
  });

  it("computes order-invariant digests and rejects malformed ledgers", () => {
    const flip = spec("flipComparison", "f");
    const swap = spec("swapConstant", "s");
    const req = [flip, swap];
    const res = Arr.map(req, (m) => ({ spec: m, outcome: "killed" as const }));
    const forward = V.computeMutationLedgerDigest({
      required: req,
      results: res,
    });
    const reversed = V.computeMutationLedgerDigest({
      required: Arr.reverse(req),
      results: Arr.reverse(res),
    });
    assert.strictEqual(forward, reversed);
    assert.strictEqual(
      V.evaluateVacuityGate({
        required: Arr.reverse(req),
        results: Arr.reverse(res),
        digest: forward,
        expectedDigest: reversed,
      }),
      "sound"
    );
    assert.isFalse(
      S.is(V.MutationLedger)({
        required: req,
        results: [{ spec: flip, outcome: "bad" }],
      })
    );
    assert.isFalse(
      S.is(V.MutationLedger)({
        required: [{ ...flip, target: "" }],
        results: [],
      })
    );
  });
});
