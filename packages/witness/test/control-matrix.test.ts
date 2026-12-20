import { assert, describe, it } from "@effect/vitest";
import * as CM from "@proofseam/witness/control-matrix";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/Schema";

const assertReportClean = (report: CM.ControlMatrixReport, label: string) => {
  const decoded = S.decodeSync(CM.ControlMatrixReport)(report);
  const failures = A.flatMap(decoded.cases, (c) => {
    if (c.passed) return [];
    const vfs = A.flatMap(c.variants, (v) =>
      v.passed
        ? []
        : [
            `${v.id}:expected=${v.expectedOutcome}[${A.join(v.expectedCodes, ",")}] actual=${v.actualOutcome}[${A.join(v.actualCodes, ",")}] reasons=${A.join(v.reasons, ",")}`,
          ]
    );
    return [
      `${c.id}(${c.surface}): pairErrors=[${A.join(c.pairErrors, ",")}] ${A.join(vfs, "; ")}`,
    ];
  });
  assert.strictEqual(
    decoded.passed,
    true,
    `${label} failed:\n${A.join(failures, "\n")}`
  );
  assert.strictEqual(decoded.failedCases, 0, label);
};

describe("@proofseam/witness paired positive/negative control mutant matrix", () => {
  it("rejects escaped mutants, wrong failure codes, false rejections, and incomplete pairs", () => {
    const escaped = CM.evaluateControlPair({
      id: "meta-escaped",
      surface: "A",
      description: "harmful mutant passes unexpectedly",
      variants: [
        {
          id: "harm",
          role: "harmful",
          expectedCodes: ["SILENT_WEAKENING"],
          actualOutcome: "pass",
          actualCodes: [],
        },
        {
          id: "safe",
          role: "harmless",
          expectedCodes: [],
          actualOutcome: "pass",
          actualCodes: [],
        },
      ],
    });
    assert.strictEqual(escaped.passed, false);
    assert.deepStrictEqual(escaped.variants[0]?.reasons, ["harmful-escaped"]);

    const wrongCode = CM.evaluateControlPair({
      id: "meta-wrong-code",
      surface: "B",
      description: "harmful mutant fails for wrong reason",
      variants: [
        {
          id: "harm",
          role: "harmful",
          expectedCodes: ["non-vacuity"],
          actualOutcome: "fail",
          actualCodes: ["digest-integrity"],
        },
        {
          id: "safe",
          role: "harmless",
          expectedCodes: [],
          actualOutcome: "pass",
          actualCodes: [],
        },
      ],
    });
    assert.strictEqual(wrongCode.passed, false);
    assert.deepStrictEqual(wrongCode.variants[0]?.reasons, [
      "wrong-failure-code",
    ]);

    const extraCode = CM.evaluateControlPair({
      id: "meta-extra-code",
      surface: "B",
      description: "harmful mutant triggers unintended extra refusal",
      variants: [
        {
          id: "harm",
          role: "harmful",
          expectedCodes: ["non-vacuity"],
          actualOutcome: "fail",
          actualCodes: ["non-vacuity", "kernel-replay"],
        },
        {
          id: "safe",
          role: "harmless",
          expectedCodes: [],
          actualOutcome: "pass",
          actualCodes: [],
        },
      ],
    });
    assert.strictEqual(extraCode.passed, false);
    assert.deepStrictEqual(extraCode.variants[0]?.reasons, [
      "wrong-failure-code",
    ]);

    const falseReject = CM.evaluateControlPair({
      id: "meta-false-reject",
      surface: "C",
      description: "harmless sibling refactor rejected",
      variants: [
        {
          id: "harm",
          role: "harmful",
          expectedCodes: ["callgraph-binding"],
          actualOutcome: "fail",
          actualCodes: ["callgraph-binding"],
        },
        {
          id: "safe",
          role: "harmless",
          expectedCodes: [],
          actualOutcome: "fail",
          actualCodes: ["callgraph-binding"],
        },
      ],
    });
    assert.strictEqual(falseReject.passed, false);
    assert.deepStrictEqual(falseReject.variants[1]?.reasons, [
      "harmless-rejected",
    ]);

    const noHarmless = CM.evaluateControlPair({
      id: "meta-no-harmless",
      surface: "A",
      description: "missing harmless control",
      variants: [
        {
          id: "harm",
          role: "harmful",
          expectedCodes: ["SILENT_WEAKENING"],
          actualOutcome: "fail",
          actualCodes: ["SILENT_WEAKENING"],
        },
      ],
    });
    assert.strictEqual(noHarmless.passed, false);
    assert.deepStrictEqual(noHarmless.pairErrors, ["missing-harmless"]);

    const noHarmful = CM.evaluateControlPair({
      id: "meta-no-harmful",
      surface: "A",
      description: "missing harmful mutant",
      variants: [
        {
          id: "safe",
          role: "harmless",
          expectedCodes: [],
          actualOutcome: "pass",
          actualCodes: [],
        },
      ],
    });
    assert.strictEqual(noHarmful.passed, false);
    assert.deepStrictEqual(noHarmful.pairErrors, ["missing-harmful"]);

    const bareFail = CM.evaluateControlPair({
      id: "meta-bare-fail",
      surface: "B",
      description: "harmful mutant with empty expected codes fails closed",
      variants: [
        {
          id: "harm",
          role: "harmful",
          expectedCodes: [],
          actualOutcome: "fail",
          actualCodes: [],
        },
        {
          id: "safe",
          role: "harmless",
          expectedCodes: [],
          actualOutcome: "pass",
          actualCodes: [],
        },
      ],
    });
    assert.strictEqual(bareFail.passed, false);
    assert.deepStrictEqual(bareFail.variants[0]?.reasons, [
      "missing-expected-code",
    ]);

    const summary = CM.summarizeControlMatrix([
      escaped,
      wrongCode,
      extraCode,
      bareFail,
      falseReject,
      noHarmless,
      noHarmful,
    ]);
    assert.strictEqual(summary.passed, false);
    assert.strictEqual(summary.failedCases, 7);
    assert.strictEqual(summary.bySurface.A.total, 3);
    assert.strictEqual(summary.bySurface.B.total, 3);
    assert.strictEqual(summary.bySurface.C.total, 1);
  });

  it("passes paired Surface B and Surface C anti-theater receipt controls with exact refusal codes", () => {
    const report = CM.runReceiptControlMatrix();
    assertReportClean(report, "receipt control matrix");
    assert.strictEqual(report.bySurface.B.total, 7);
    assert.strictEqual(report.bySurface.B.passed, 7);
    assert.strictEqual(report.bySurface.C.total, 2);
    assert.strictEqual(report.bySurface.C.passed, 2);
  });

  it("passes paired Surface C seam dependency controls with exact violation tags and paths", () => {
    const report = CM.runSeamDepsControlMatrix();
    assertReportClean(report, "seam deps control matrix");
    assert.strictEqual(report.bySurface.C.total, 2);
    assert.strictEqual(report.bySurface.C.passed, 2);
  });

  for (const controlCase of CM.LEAN_CONTROL_CASES) {
    it(`pairs harmful and harmless variants for ${controlCase.id} (Surface ${controlCase.surface})`, () => {
      assert.isTrue(
        A.some(controlCase.variants, (v) => v.role === "harmful"),
        `${controlCase.id} missing harmful variant`
      );
      assert.isTrue(
        A.some(controlCase.variants, (v) => v.role === "harmless"),
        `${controlCase.id} missing harmless variant`
      );
    });
    for (const variant of controlCase.variants) {
      it.live(
        `verifies live Lean 4 control ${controlCase.id}/${variant.id} (Surface ${controlCase.surface}, ${variant.role})`,
        () =>
          E.gen(function* () {
            const report = yield* CM.runLeanControlMatrix([
              { ...controlCase, variants: [variant] },
            ]);
            const decoded = yield* S.decodeEffect(CM.ControlMatrixReport)(
              report
            );
            const actual = decoded.cases[0]?.variants[0];
            assert.isDefined(actual, `${controlCase.id}/${variant.id}`);
            assert.strictEqual(
              actual.passed,
              true,
              `${controlCase.id}/${variant.id}: expected=${actual.expectedOutcome}[${A.join(actual.expectedCodes, ",")}] actual=${actual.actualOutcome}[${A.join(actual.actualCodes, ",")}] reasons=${A.join(actual.reasons, ",")}`
            );
          })
      );
    }
  }
});
