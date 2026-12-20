import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as BT from "@proofseam/witness/backtest";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as Result from "effect/Result";

const parentDigest = C.sha256Digest("parent-replay");
const fixDigest = C.sha256Digest("fix-replay");

const sampleCase = (over: Partial<BT.BacktestCase> = {}): BT.BacktestCase => ({
  caseId: "case-01",
  propertyId: "Core.checkedAdd.no_overflow",
  parentRef: "commit-parent-01",
  fixRef: "commit-fix-01",
  expectedFailureReason: "arith_overflow",
  witnessInput: '{"a":255,"b":1}',
  ...over,
});

const parentFail = (
  over: Partial<BT.BacktestCommitOutcome> = {}
): BT.BacktestCommitOutcome => ({
  status: "failed",
  failureReason: "arith_overflow",
  untouchedSource: true,
  lawfulInput: true,
  premisesNarrowed: false,
  semanticsModelError: false,
  replayDigest: parentDigest,
  detail: "reproduced overflow on parent",
  ...over,
});

const fixPass = (
  over: Partial<BT.BacktestCommitOutcome> = {}
): BT.BacktestCommitOutcome => ({
  status: "passed",
  failureReason: null,
  untouchedSource: true,
  lawfulInput: true,
  premisesNarrowed: false,
  semanticsModelError: false,
  replayDigest: fixDigest,
  detail: "property holds on fixed commit",
  ...over,
});

const refusalCodes = (v: BT.BacktestCaseVerdict) =>
  Arr.map(v.refusals, (r) => r.code);

describe("parent/fix back-testing harness", () => {
  it("passes when pre-fix parent fails for intended reason and fix passes cleanly", () => {
    const backtestCase = sampleCase();
    assert.isTrue(Result.isSuccess(BT.decodeBacktestCase(backtestCase)));
    const verdict = BT.evaluateBacktestPair({
      backtestCase,
      parent: parentFail(),
      fix: fixPass(),
    });
    assert.isTrue(verdict.passed);
    assert.isTrue(verdict.parentFailedForIntendedReason);
    assert.isTrue(verdict.fixPassed);
    assert.strictEqual(verdict.triage.category, "confirmed_source_finding");
    assert.isTrue(verdict.fixVerdict.accepted);
    assert.isTrue(verdict.fixVerdict.countsAsConfirmedSourceFix);
    assert.deepStrictEqual(verdict.refusals, []);
  });

  it("rejects pre-fix parent that passes, fails for wrong reason, or is un-replayed", () => {
    const backtestCase = sampleCase();

    const parentPassed = BT.evaluateBacktestPair({
      backtestCase,
      parent: parentFail({ status: "passed", failureReason: null }),
      fix: fixPass(),
    });
    assert.isFalse(parentPassed.passed);
    assert.isFalse(parentPassed.parentFailedForIntendedReason);
    assert.strictEqual(parentPassed.triage.category, "unresolved_candidate");
    assert.include(refusalCodes(parentPassed), "parent-did-not-fail");
    assert.include(
      refusalCodes(parentPassed),
      "parent-not-confirmed-source-finding"
    );

    const wrongReason = BT.evaluateBacktestPair({
      backtestCase,
      parent: parentFail({ failureReason: "unrelated_panic" }),
      fix: fixPass(),
    });
    assert.isFalse(wrongReason.passed);
    assert.isFalse(wrongReason.parentFailedForIntendedReason);
    assert.strictEqual(wrongReason.triage.category, "confirmed_source_finding");
    assert.deepStrictEqual(refusalCodes(wrongReason), [
      "parent-wrong-failure-reason",
    ]);

    const unreplayedParent = BT.evaluateBacktestPair({
      backtestCase,
      parent: parentFail({ status: "unreplayed", replayDigest: null }),
      fix: fixPass(),
    });
    assert.isFalse(unreplayedParent.passed);
    assert.strictEqual(
      unreplayedParent.triage.category,
      "unresolved_candidate"
    );
    assert.include(refusalCodes(unreplayedParent), "parent-did-not-fail");
  });

  it("rejects fixed commits that fail, game via premise narrowing, or skip replay", () => {
    const backtestCase = sampleCase();

    const stillFails = BT.evaluateBacktestPair({
      backtestCase,
      parent: parentFail(),
      fix: fixPass({ status: "failed", failureReason: "arith_overflow" }),
    });
    assert.isFalse(stillFails.passed);
    assert.isFalse(stillFails.fixPassed);
    assert.deepStrictEqual(refusalCodes(stillFails), ["fix-did-not-pass"]);

    const narrowedPremise = BT.evaluateBacktestPair({
      backtestCase,
      parent: parentFail(),
      fix: fixPass({ premisesNarrowed: true }),
    });
    assert.isFalse(narrowedPremise.passed);
    assert.isFalse(narrowedPremise.fixPassed);
    assert.isFalse(narrowedPremise.fixVerdict.countsAsConfirmedSourceFix);
    assert.deepStrictEqual(refusalCodes(narrowedPremise), [
      "fix-premise-exclusion-gaming",
    ]);

    const excludedInput = BT.evaluateBacktestPair({
      backtestCase,
      parent: parentFail(),
      fix: fixPass({ lawfulInput: false }),
    });
    assert.isFalse(excludedInput.passed);
    assert.isFalse(excludedInput.fixPassed);
    assert.deepStrictEqual(refusalCodes(excludedInput), [
      "fix-premise-exclusion-gaming",
    ]);

    const unreplayedFix = BT.evaluateBacktestPair({
      backtestCase,
      parent: parentFail(),
      fix: fixPass({ status: "unreplayed", replayDigest: null }),
    });
    assert.isFalse(unreplayedFix.passed);
    assert.include(refusalCodes(unreplayedFix), "fix-unreplayed");
    assert.include(refusalCodes(unreplayedFix), "fix-missing-replay-digest");

    const modelOnlyFix = BT.evaluateBacktestPair({
      backtestCase,
      parent: parentFail(),
      fix: fixPass({ semanticsModelError: true }),
    });
    assert.isFalse(modelOnlyFix.passed);
    assert.isFalse(modelOnlyFix.fixPassed);
    assert.include(refusalCodes(modelOnlyFix), "fix-source-unverified");
  });

  it.effect(
    "runs suites deterministically independent of input order and aggregates all 5 categories",
    () =>
      E.gen(function* () {
        const cases: ReadonlyArray<BT.BacktestCase> = [
          sampleCase({ caseId: "case-e", parentRef: "p5", fixRef: "f5" }),
          sampleCase({ caseId: "case-a", parentRef: "p1", fixRef: "f1" }),
          sampleCase({ caseId: "case-d", parentRef: "p4", fixRef: "f4" }),
          sampleCase({ caseId: "case-b", parentRef: "p2", fixRef: "f2" }),
          sampleCase({ caseId: "case-c", parentRef: "p3", fixRef: "f3" }),
        ];

        const evaluator: BT.BacktestEvaluator = ({ backtestCase, role }) => {
          if (role === "fix") return E.succeed(fixPass());
          if (backtestCase.caseId === "case-a") return E.succeed(parentFail());
          if (backtestCase.caseId === "case-b")
            return E.succeed(parentFail({ semanticsModelError: true }));
          if (backtestCase.caseId === "case-c")
            return E.fail({
              _tag: "BacktestEvalError",
              detail: "z3 runner crashed",
            });
          if (backtestCase.caseId === "case-d")
            return E.succeed(parentFail({ lawfulInput: false }));
          return E.succeed(
            parentFail({ status: "unreplayed", replayDigest: null })
          );
        };

        const reportA = yield* BT.runBacktestSuite({ cases, evaluator });
        const reportB = yield* BT.runBacktestSuite({
          cases: Arr.reverse(cases),
          evaluator,
        });

        assert.deepStrictEqual(reportA, reportB);
        assert.isTrue(Result.isSuccess(BT.decodeBacktestSuiteReport(reportA)));
        assert.isFalse(reportA.passed);
        assert.strictEqual(reportA.totalCases, 5);
        assert.strictEqual(reportA.passedCases, 1);
        assert.strictEqual(reportA.failedCases, 4);
        assert.deepStrictEqual(
          Arr.map(reportA.verdicts, (v) => v.backtestCase.caseId),
          ["case-a", "case-b", "case-c", "case-d", "case-e"]
        );
        assert.deepStrictEqual(reportA.countsByCategory, {
          confirmed_source_finding: 1,
          semantics_model_error: 1,
          tooling_failure: 1,
          impossible_input_domain_gap: 1,
          unresolved_candidate: 1,
        });
      })
  );

  it.effect(
    "passes clean suites and fails closed on empty, duplicate, or invalid cases",
    () =>
      E.gen(function* () {
        const cleanEvaluator: BT.BacktestEvaluator = ({ role }) =>
          E.succeed(role === "parent" ? parentFail() : fixPass());

        const ok = yield* BT.runBacktestSuite({
          cases: [
            sampleCase({ caseId: "bug-1", parentRef: "p1", fixRef: "f1" }),
            sampleCase({ caseId: "bug-2", parentRef: "p2", fixRef: "f2" }),
          ],
          evaluator: cleanEvaluator,
        });
        assert.isTrue(ok.passed);
        assert.strictEqual(ok.passedCases, 2);
        assert.strictEqual(ok.failedCases, 0);

        const empty = yield* BT.runBacktestSuite({
          cases: [],
          evaluator: cleanEvaluator,
        });
        assert.isFalse(empty.passed);
        assert.strictEqual(empty.totalCases, 0);

        const dupErr = yield* E.flip(
          BT.runBacktestSuite({
            cases: [sampleCase(), sampleCase()],
            evaluator: cleanEvaluator,
          })
        );
        assert.strictEqual(dupErr._tag, "DuplicateCaseId");

        const sameRef = sampleCase({ parentRef: "same", fixRef: "same" });
        assert.isTrue(Result.isFailure(BT.decodeBacktestCase(sameRef)));
        const invalidErr = yield* E.flip(
          BT.runBacktestSuite({
            cases: [sameRef],
            evaluator: cleanEvaluator,
          })
        );
        assert.strictEqual(invalidErr._tag, "InvalidCase");
      })
  );

  it.effect(
    "rejects forged passing reports and individually tampered verdicts, counts, and digests",
    () =>
      E.gen(function* () {
        const digestOf = (verdicts: ReadonlyArray<BT.BacktestCaseVerdict>) =>
          C.sha256Digest(
            C.canonicalJson([BT.BACKTEST_REPORT_SCHEMA_VERSION, verdicts])
          );

        const unreplayedReport = yield* BT.runBacktestSuite({
          cases: [sampleCase()],
          evaluator: ({ role }) =>
            E.succeed(
              role === "parent"
                ? parentFail({ status: "unreplayed", replayDigest: null })
                : fixPass()
            ),
        });
        assert.isFalse(unreplayedReport.passed);
        assert.isTrue(
          Result.isSuccess(BT.decodeBacktestSuiteReport(unreplayedReport))
        );

        const narrowedReport = yield* BT.runBacktestSuite({
          cases: [sampleCase()],
          evaluator: ({ role }) =>
            E.succeed(
              role === "parent"
                ? parentFail()
                : fixPass({ premisesNarrowed: true })
            ),
        });
        assert.isFalse(narrowedReport.passed);
        assert.isTrue(
          Result.isSuccess(BT.decodeBacktestSuiteReport(narrowedReport))
        );

        const cleanReport = yield* BT.runBacktestSuite({
          cases: [sampleCase()],
          evaluator: ({ role }) =>
            E.succeed(role === "parent" ? parentFail() : fixPass()),
        });
        assert.isTrue(cleanReport.passed);
        assert.isTrue(
          Result.isSuccess(BT.decodeBacktestSuiteReport(cleanReport))
        );

        const unreplayedVerdict = unreplayedReport.verdicts[0];
        const narrowedVerdict = narrowedReport.verdicts[0];
        assert.isDefined(unreplayedVerdict);
        assert.isDefined(narrowedVerdict);

        const forgedUnreplayedVerdict: BT.BacktestCaseVerdict = {
          ...unreplayedVerdict,
          passed: true,
          parentFailedForIntendedReason: true,
          fixPassed: true,
          refusals: [],
        };

        const forgedCategoryMismatchVerdict: BT.BacktestCaseVerdict = {
          ...unreplayedVerdict,
          fixVerdict: {
            category: "confirmed_source_finding",
            accepted: true,
            countsAsConfirmedSourceFix: true,
            refusals: [],
          },
        };

        const forgedNarrowedPassingVerdict: BT.BacktestCaseVerdict = {
          ...narrowedVerdict,
          passed: true,
          fixPassed: true,
          refusals: [],
        };

        const tamperedReports: ReadonlyArray<unknown> = [
          {
            ...unreplayedReport,
            passed: true,
            passedCases: 1,
            failedCases: 0,
            countsByCategory: {
              ...unreplayedReport.countsByCategory,
              confirmed_source_finding: 99,
            },
            verdicts: [forgedUnreplayedVerdict],
            reportDigest: C.sha256Digest("anything"),
          },
          {
            ...unreplayedReport,
            passed: true,
            passedCases: 1,
            failedCases: 0,
            verdicts: [forgedUnreplayedVerdict],
            reportDigest: digestOf([forgedUnreplayedVerdict]),
          },
          {
            ...unreplayedReport,
            verdicts: [forgedCategoryMismatchVerdict],
            reportDigest: digestOf([forgedCategoryMismatchVerdict]),
          },
          {
            ...narrowedReport,
            passed: true,
            passedCases: 1,
            failedCases: 0,
            verdicts: [forgedNarrowedPassingVerdict],
            reportDigest: digestOf([forgedNarrowedPassingVerdict]),
          },
          {
            ...unreplayedReport,
            passed: true,
            passedCases: 1,
            failedCases: 0,
          },
          {
            ...cleanReport,
            countsByCategory: {
              ...cleanReport.countsByCategory,
              confirmed_source_finding: 99,
            },
          },
          {
            ...cleanReport,
            reportDigest: C.sha256Digest("tampered"),
          },
        ];

        for (const tampered of tamperedReports) {
          assert.isTrue(
            Result.isFailure(BT.decodeBacktestSuiteReport(tampered))
          );
        }
      })
  );
});
