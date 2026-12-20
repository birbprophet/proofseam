import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

export const BACKTEST_REPORT_SCHEMA_VERSION = "witness-backtest/1";
const strict = { onExcessProperty: "error" } as const;
const [NE, St, B] = [C.WellFormedString, S.Struct, S.Boolean];
const Nat = S.Int.check(S.isGreaterThanOrEqualTo(0));
export const BacktestRefusalCode = S.Literals([
  "same-commit-ref",
  "parent-did-not-fail",
  "parent-wrong-failure-reason",
  "parent-not-confirmed-source-finding",
  "fix-did-not-pass",
  "fix-tooling-failure",
  "fix-unreplayed",
  "fix-source-unverified",
  "fix-missing-replay-digest",
  "fix-premise-exclusion-gaming",
]);
export type BacktestRefusalCode = typeof BacktestRefusalCode.Type;
export const BacktestCase = St({
  caseId: NE,
  propertyId: NE,
  parentRef: NE,
  fixRef: NE,
  expectedFailureReason: NE,
  witnessInput: C.WellFormedText,
}).check(S.makeFilter((c) => c.parentRef !== c.fixRef || "same commit ref"));
export type BacktestCase = typeof BacktestCase.Type;
export const decodeBacktestCase = (x: unknown) =>
  S.decodeUnknownResult(BacktestCase)(x, strict);
export const BacktestCommitOutcome = St({
  status: S.Literals(["passed", "failed", "tooling_error", "unreplayed"]),
  failureReason: S.NullOr(NE),
  untouchedSource: B,
  lawfulInput: B,
  premisesNarrowed: B,
  semanticsModelError: B,
  replayDigest: S.NullOr(C.Sha256Digest),
  detail: C.WellFormedText,
});
export type BacktestCommitOutcome = typeof BacktestCommitOutcome.Type;
export type BacktestCommitStatus = BacktestCommitOutcome["status"];
export const BacktestCaseVerdict = St({
  backtestCase: BacktestCase,
  passed: B,
  parentFailedForIntendedReason: B,
  fixPassed: B,
  triage: C.CounterexampleTriageVerdict,
  fixVerdict: C.CounterexampleFixVerdict,
  refusals: S.Array(St({ code: BacktestRefusalCode, reason: NE })),
}).check(
  S.makeFilter(
    (v) =>
      (v.passed === (v.refusals.length === 0) &&
        v.fixVerdict.category === v.triage.category &&
        (!v.fixPassed || v.fixVerdict.countsAsConfirmedSourceFix) &&
        (!v.passed ||
          (v.parentFailedForIntendedReason &&
            v.fixPassed &&
            v.triage.category === "confirmed_source_finding" &&
            v.fixVerdict.countsAsConfirmedSourceFix))) ||
      "invalid case verdict"
  )
);
export type BacktestCaseVerdict = typeof BacktestCaseVerdict.Type;

const reportDigestOf = (verdicts: ReadonlyArray<BacktestCaseVerdict>) =>
  C.sha256Digest(C.canonicalJson([BACKTEST_REPORT_SCHEMA_VERSION, verdicts]));

const tallyVerdicts = (verdicts: ReadonlyArray<BacktestCaseVerdict>) => {
  const counts: Record<C.CounterexampleTriageCategory, number> = {
    confirmed_source_finding: 0,
    semantics_model_error: 0,
    tooling_failure: 0,
    impossible_input_domain_gap: 0,
    unresolved_candidate: 0,
  };
  let passedCases = 0;
  for (const v of verdicts) {
    counts[v.triage.category] += 1;
    if (v.passed) passedCases += 1;
  }
  return { counts, passedCases };
};

export const BacktestSuiteReport = St({
  schemaVersion: S.Literal(BACKTEST_REPORT_SCHEMA_VERSION),
  passed: B,
  totalCases: Nat,
  passedCases: Nat,
  failedCases: Nat,
  countsByCategory: S.Record(C.CounterexampleTriageCategory, Nat),
  verdicts: S.Array(BacktestCaseVerdict),
  reportDigest: C.Sha256Digest,
}).check(
  S.makeFilter((r) => {
    const { counts, passedCases } = tallyVerdicts(r.verdicts);
    const countsOk = Arr.every(
      C.COUNTEREXAMPLE_TRIAGE_CATEGORIES,
      (k) => r.countsByCategory[k] === counts[k]
    );
    return (
      (r.totalCases === r.verdicts.length &&
        r.passedCases === passedCases &&
        r.failedCases === r.totalCases - passedCases &&
        r.passed === (r.totalCases > 0 && r.failedCases === 0) &&
        countsOk &&
        r.reportDigest === reportDigestOf(r.verdicts)) ||
      "invalid suite report"
    );
  })
);
export type BacktestSuiteReport = typeof BacktestSuiteReport.Type;
export const decodeBacktestSuiteReport = (x: unknown) =>
  S.decodeUnknownResult(BacktestSuiteReport)(x, strict);
export const BacktestEvalError = S.TaggedStruct("BacktestEvalError", {
  detail: NE,
});
export type BacktestEvalError = typeof BacktestEvalError.Type;
export const BacktestSuiteError = S.TaggedUnion({
  DuplicateCaseId: { caseId: NE },
  InvalidCase: { index: Nat, reason: NE },
});
export type BacktestSuiteError = typeof BacktestSuiteError.Type;
export type BacktestEvaluator = (request: {
  readonly backtestCase: BacktestCase;
  readonly role: "parent" | "fix";
  readonly commitRef: string;
}) => E.Effect<BacktestCommitOutcome, BacktestEvalError>;

const REPLAY_STATUS = {
  failed: "reproduced",
  passed: "not_reproduced",
  tooling_error: "tooling_error",
  unreplayed: "unreplayed",
} as const satisfies Record<BacktestCommitStatus, C.CounterexampleReplayStatus>;

const fixKindFor = (o: BacktestCommitOutcome): C.CounterexampleFixKind => {
  if (o.premisesNarrowed) return "premise_narrowing";
  if (!o.lawfulInput) return "input_exclusion";
  if (o.semanticsModelError) return "model_alignment";
  return o.status === "passed" ? "source_fix" : "none";
};

const toolingOutcome = (detail: string): BacktestCommitOutcome => ({
  status: "tooling_error",
  failureReason: null,
  untouchedSource: false,
  lawfulInput: true,
  premisesNarrowed: false,
  semanticsModelError: false,
  replayDigest: null,
  detail: S.is(C.WellFormedText)(detail) ? detail : "evaluator failure",
});

export const evaluateBacktestPair = ({
  backtestCase: c,
  parent: p,
  fix: f,
}: {
  readonly backtestCase: BacktestCase;
  readonly parent: BacktestCommitOutcome;
  readonly fix: BacktestCommitOutcome;
}): BacktestCaseVerdict => {
  const triage = C.classifyCounterexample({
    subject: c.caseId,
    property: c.propertyId,
    witnessInput: c.witnessInput,
    replay: {
      status: REPLAY_STATUS[p.status],
      untouchedSource: p.untouchedSource,
      lawfulInput: p.lawfulInput,
      replayDigest: p.replayDigest,
    },
    semanticsModelError: p.semanticsModelError,
    toolingError:
      p.status === "tooling_error" ? p.detail || "parent tooling error" : null,
  });
  const fixVerdict = C.evaluateCounterexampleFix({
    category: triage.category,
    fix: {
      fixKind: fixKindFor(f),
      premisesNarrowed: f.premisesNarrowed,
      failingInputStillAdmitted: f.lawfulInput && !f.premisesNarrowed,
      failingInputPassesAfterFix: f.status === "passed",
      sourceModified: c.parentRef !== c.fixRef,
    },
  });
  const intended =
    p.status === "failed" && p.failureReason === c.expectedFailureReason;
  const refusals: Array<BacktestCaseVerdict["refusals"][number]> = [];
  const fail = (code: BacktestRefusalCode, reason: string) =>
    refusals.push({ code, reason });
  if (c.parentRef === c.fixRef) fail("same-commit-ref", "same ref");
  if (p.status !== "failed") fail("parent-did-not-fail", `got ${p.status}`);
  else if (!intended)
    fail("parent-wrong-failure-reason", p.failureReason ?? "none");
  if (triage.category !== "confirmed_source_finding")
    fail("parent-not-confirmed-source-finding", triage.category);
  if (f.status === "tooling_error") fail("fix-tooling-failure", "tooling err");
  else if (f.status === "unreplayed") fail("fix-unreplayed", "unreplayed");
  else if (f.status === "failed") fail("fix-did-not-pass", "fix failed");
  if (!f.untouchedSource || f.semanticsModelError)
    fail("fix-source-unverified", "unverified fix source");
  if (f.replayDigest === null) fail("fix-missing-replay-digest", "no digest");
  if (f.premisesNarrowed || !f.lawfulInput)
    fail("fix-premise-exclusion-gaming", "premise excluded");
  return {
    backtestCase: c,
    passed: refusals.length === 0,
    parentFailedForIntendedReason: intended,
    fixPassed:
      f.untouchedSource &&
      f.replayDigest !== null &&
      fixVerdict.countsAsConfirmedSourceFix,
    triage,
    fixVerdict,
    refusals,
  };
};

const byCaseId = Order.mapInput(Order.String, (c: BacktestCase) => c.caseId);

const validateCases = (
  cases: ReadonlyArray<BacktestCase>
): Result.Result<ReadonlyArray<BacktestCase>, BacktestSuiteError> => {
  const out: Array<BacktestCase> = [];
  const seen = new Set<string>();
  for (const [index, raw] of cases.entries()) {
    const dec = decodeBacktestCase(raw);
    if (Result.isFailure(dec))
      return Result.fail({ _tag: "InvalidCase", index, reason: "bad case" });
    const { caseId } = dec.success;
    if (seen.has(caseId))
      return Result.fail({ _tag: "DuplicateCaseId", caseId });
    seen.add(caseId);
    out.push(dec.success);
  }
  return Result.succeed(Arr.sort(out, byCaseId));
};

export const runBacktestSuite = ({
  cases,
  evaluator,
}: {
  readonly cases: ReadonlyArray<BacktestCase>;
  readonly evaluator: BacktestEvaluator;
}): E.Effect<BacktestSuiteReport, BacktestSuiteError> =>
  E.gen(function* () {
    const sorted = yield* E.fromResult(validateCases(cases));
    const evalOne = (c: BacktestCase, role: "parent" | "fix") =>
      evaluator({
        backtestCase: c,
        role,
        commitRef: role === "parent" ? c.parentRef : c.fixRef,
      }).pipe(
        E.map((raw) =>
          Result.getOrElse(
            S.decodeResult(BacktestCommitOutcome)(raw, strict),
            () => toolingOutcome("invalid commit outcome")
          )
        ),
        E.catch((err) => E.succeed(toolingOutcome(err.detail)))
      );
    const verdicts = yield* E.forEach(
      sorted,
      (c) =>
        E.all([evalOne(c, "parent"), evalOne(c, "fix")], {
          concurrency: 1,
        }).pipe(
          E.map(([parent, fix]) =>
            evaluateBacktestPair({ backtestCase: c, parent, fix })
          )
        ),
      { concurrency: 1 }
    );
    const { counts, passedCases } = tallyVerdicts(verdicts);
    const failedCases = verdicts.length - passedCases;
    return {
      schemaVersion: BACKTEST_REPORT_SCHEMA_VERSION,
      passed: verdicts.length > 0 && failedCases === 0,
      totalCases: verdicts.length,
      passedCases,
      failedCases,
      countsByCategory: counts,
      verdicts,
      reportDigest: reportDigestOf(verdicts),
    };
  });
