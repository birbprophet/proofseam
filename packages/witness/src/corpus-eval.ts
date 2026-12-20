import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { scanLeanTokens } from "./dx.ts";
import {
  type DeclFinding,
  diffLeanSpecs,
  type DriftKind,
  effectiveBlocking,
  WitnessError,
} from "./index.ts";

export const CORPUS_EVAL_SCHEMA_VERSION = "witness-corpus-eval/1";
const Z_95 = 1.959963984540054;
const strict = { onExcessProperty: "error" } as const;
const [NE, St, B] = [C.WellFormedString, S.Struct, S.Boolean];
const Nat = S.Int.check(S.isGreaterThanOrEqualTo(0));
const Unit = S.Number.check(S.isBetween({ minimum: 0, maximum: 1 }));
const SignedUnit = S.Number.check(S.isBetween({ minimum: -1, maximum: 1 }));

export const CorpusLabel = S.Literals(["drift_defect", "equivalent_refactor"]);
export type CorpusLabel = typeof CorpusLabel.Type;

export const CorpusLabelOrigin = S.Literals([
  "independent_oracle",
  "independent_review",
]);
export type CorpusLabelOrigin = typeof CorpusLabelOrigin.Type;

export const CorpusDefectClass = S.Literals([
  "unfolded_dep_weakening",
  "uncovered_behavior_change",
  "direct_statement_weakening",
  "renamed_statement_weakening",
  "axiom_or_sorry_escape",
  "binder_alpha_refactor",
  "def_body_refactor",
  "proof_tactic_refactor",
  "theorem_rename_refactor",
  "commuted_predicate_refactor",
]);
export type CorpusDefectClass = typeof CorpusDefectClass.Type;

export const ConfidenceInterval = St({
  low: Unit,
  high: Unit,
}).check(S.makeFilter((ci) => ci.low <= ci.high || "invalid interval"));
export type ConfidenceInterval = typeof ConfidenceInterval.Type;

export const DeltaInterval = St({
  low: SignedUnit,
  high: SignedUnit,
}).check(S.makeFilter((ci) => ci.low <= ci.high || "invalid delta interval"));
export type DeltaInterval = typeof DeltaInterval.Type;

const protocolBodyDigest = (p: {
  readonly protocolId: string;
  readonly frozenAt: string;
  readonly baselineId: "statement_text_diff";
  readonly candidateId: "proofseam_witness_triage";
  readonly falsePositiveCap: number;
  readonly confidenceLevel: number;
  readonly bootstrapIterations: number;
  readonly bootstrapSeed: number;
  readonly excludedFamilies: ReadonlyArray<string>;
}) =>
  C.sha256Digest(C.canonicalJson([CORPUS_EVAL_SCHEMA_VERSION, "protocol", p]));

export const CorpusEvalProtocol = St({
  protocolId: NE,
  frozenAt: NE,
  baselineId: S.Literal("statement_text_diff"),
  candidateId: S.Literal("proofseam_witness_triage"),
  falsePositiveCap: S.Number.check(
    S.isGreaterThan(0),
    S.isLessThanOrEqualTo(1)
  ),
  confidenceLevel: S.Number.check(S.isGreaterThan(0), S.isLessThan(1)),
  bootstrapIterations: S.Int.check(S.isGreaterThanOrEqualTo(100)),
  bootstrapSeed: Nat,
  excludedFamilies: S.Array(NE),
  protocolDigest: C.Sha256Digest,
}).check(
  S.makeFilter((p) => {
    const { protocolDigest, ...body } = p;
    return (
      protocolDigest === protocolBodyDigest(body) || "protocol digest mismatch"
    );
  })
);
export type CorpusEvalProtocol = typeof CorpusEvalProtocol.Type;

export const freezeCorpusEvalProtocol = (input: {
  readonly protocolId: string;
  readonly frozenAt: string;
  readonly falsePositiveCap: number;
  readonly confidenceLevel?: number;
  readonly bootstrapIterations?: number;
  readonly bootstrapSeed?: number;
  readonly excludedFamilies: ReadonlyArray<string>;
}): CorpusEvalProtocol => {
  const excludedFamilies = Arr.sort(
    Arr.dedupe(
      Arr.map(input.excludedFamilies, (f) => Str.toLowerCase(Str.trim(f)))
    ),
    Order.String
  );
  const body = {
    protocolId: input.protocolId,
    frozenAt: input.frozenAt,
    baselineId: "statement_text_diff" as const,
    candidateId: "proofseam_witness_triage" as const,
    falsePositiveCap: input.falsePositiveCap,
    confidenceLevel: input.confidenceLevel ?? 0.95,
    bootstrapIterations: input.bootstrapIterations ?? 2000,
    bootstrapSeed: input.bootstrapSeed ?? 88,
    excludedFamilies,
  };
  return {
    ...body,
    protocolDigest: protocolBodyDigest(body),
  };
};

export const CorpusEvalCase = St({
  caseId: NE,
  familyId: NE,
  label: CorpusLabel,
  labelOrigin: CorpusLabelOrigin,
  defectClass: CorpusDefectClass,
  propertyId: NE,
  baseSource: NE,
  headSource: NE,
  witnessInput: C.WellFormedText,
  expectedFailureReason: S.NullOr(NE),
}).check(
  S.makeFilter((c) =>
    c.label === "drift_defect"
      ? c.expectedFailureReason !== null || "defect needs expectedFailureReason"
      : c.expectedFailureReason === null || "refactor must not expect failure"
  )
);
export type CorpusEvalCase = typeof CorpusEvalCase.Type;

export const decodeCorpusEvalCase = (x: unknown) =>
  S.decodeUnknownResult(CorpusEvalCase)(x, strict);

export const CorpusEvalError = S.TaggedUnion({
  InvalidProtocol: { reason: NE },
  EmptyCorpus: {},
  MissingLabelClass: { missing: CorpusLabel },
  DuplicateCaseId: { caseId: NE },
  InvalidCase: { index: Nat, reason: NE },
  DisjointnessViolation: { caseId: NE, familyId: NE },
  CandidateEvalError: { caseId: NE, detail: NE },
});
export type CorpusEvalError = typeof CorpusEvalError.Type;

const normFamily = (value: string) => Str.toLowerCase(Str.trim(value));

export const validateCorpusDisjointness = ({
  protocol,
  cases,
}: {
  readonly protocol: CorpusEvalProtocol;
  readonly cases: ReadonlyArray<CorpusEvalCase>;
}): Result.Result<ReadonlyArray<CorpusEvalCase>, CorpusEvalError> => {
  const protOk = S.decodeResult(CorpusEvalProtocol)(protocol, strict);
  if (Result.isFailure(protOk))
    return Result.fail({ _tag: "InvalidProtocol", reason: "invalid protocol" });
  if (cases.length === 0) return Result.fail({ _tag: "EmptyCorpus" });
  const excluded = new Set(
    Arr.map(protOk.success.excludedFamilies, normFamily)
  );
  const seen = new Set<string>();
  const out: Array<CorpusEvalCase> = [];
  let hasPos = false;
  let hasNeg = false;
  for (const [index, raw] of cases.entries()) {
    const dec = decodeCorpusEvalCase(raw);
    if (Result.isFailure(dec))
      return Result.fail({
        _tag: "InvalidCase",
        index,
        reason: "invalid case",
      });
    const item = dec.success;
    if (seen.has(item.caseId))
      return Result.fail({ _tag: "DuplicateCaseId", caseId: item.caseId });
    const fam = normFamily(item.familyId);
    if (excluded.has(fam))
      return Result.fail({
        _tag: "DisjointnessViolation",
        caseId: item.caseId,
        familyId: item.familyId,
      });
    seen.add(item.caseId);
    if (item.label === "drift_defect") hasPos = true;
    else hasNeg = true;
    out.push(item);
  }
  if (!hasPos)
    return Result.fail({ _tag: "MissingLabelClass", missing: "drift_defect" });
  if (!hasNeg)
    return Result.fail({
      _tag: "MissingLabelClass",
      missing: "equivalent_refactor",
    });
  const byId = Order.mapInput(Order.String, (c: CorpusEvalCase) => c.caseId);
  return Result.succeed(Arr.sort(out, byId));
};

export interface BaselineOutcome {
  readonly flagged: boolean;
  readonly reasons: ReadonlyArray<string>;
}

const extractLeanSignatures = (source: string) => {
  const scan = scanLeanTokens(source);
  const theorems = new Map<string, string>();
  const axioms = new Set<string>();
  const tokens = scan.tokens;
  let i = 0;
  while (i < tokens.length) {
    const tok = tokens[i];
    if (tok === undefined) break;
    if (tok.kind === "id" && tok.text === "theorem") {
      const nameTok = tokens[i + 1];
      if (nameTok !== undefined && nameTok.kind === "id") {
        const parts: Array<string> = [];
        let j = i + 2;
        while (j < tokens.length) {
          const cur = tokens[j];
          const nxt = tokens[j + 1];
          if (cur === undefined || cur.text === "where") break;
          if (cur.text === ":" && nxt?.text === "=") break;
          parts.push(cur.text);
          j += 1;
        }
        theorems.set(nameTok.text, Arr.join(parts, " "));
        i = j;
        continue;
      }
    }
    if (tok.kind === "id" && tok.text === "axiom") {
      const nameTok = tokens[i + 1];
      if (nameTok !== undefined && nameTok.kind === "id") {
        axioms.add(nameTok.text);
        i += 2;
        continue;
      }
    }
    i += 1;
  }
  return { theorems, axioms };
};

export const evaluateStatementTextBaseline = ({
  baseSource,
  headSource,
}: {
  readonly baseSource: string;
  readonly headSource: string;
}): BaselineOutcome => {
  const base = extractLeanSignatures(baseSource);
  const head = extractLeanSignatures(headSource);
  const reasons: Array<string> = [];
  for (const [name, sig] of base.theorems) {
    const next = head.theorems.get(name);
    if (next === undefined) reasons.push(`theorem-removed:${name}`);
    else if (next !== sig) reasons.push(`statement-changed:${name}`);
  }
  for (const ax of head.axioms) {
    if (!base.axioms.has(ax)) reasons.push(`axiom-added:${ax}`);
  }
  const sorted = Arr.sort(reasons, Order.String);
  return { flagged: sorted.length > 0, reasons: sorted };
};

const round6 = (n: number) => Num.round(n, 6);
const clamp01 = Num.clamp({ minimum: 0, maximum: 1 });
const clampDelta = Num.clamp({ minimum: -1, maximum: 1 });
const safeRatio = (numerator: number, denominator: number) =>
  Option.getOrElse(Num.divide(numerator, denominator), () => 0);

export const wilsonInterval = ({
  successes,
  total,
  z = Z_95,
}: {
  readonly successes: number;
  readonly total: number;
  readonly z?: number;
}): ConfidenceInterval => {
  if (total <= 0) return { low: 0, high: 1 };
  const p = safeRatio(successes, total);
  const z2 = z * z;
  const denom = 1 + safeRatio(z2, total);
  const center = safeRatio(p + safeRatio(z2, 2 * total), denom);
  const margin = safeRatio(
    z *
      Math.sqrt(
        safeRatio(p * (1 - p), total) + safeRatio(z2, 4 * total * total)
      ),
    denom
  );
  return {
    low: round6(clamp01(center - margin)),
    high: round6(clamp01(center + margin)),
  };
};

const logChoose = (n: number, k: number): number => {
  if (k <= 0 || k >= n) return 0;
  const m = Math.min(k, n - k);
  let acc = 0;
  for (let i = 1; i <= m; i += 1) {
    acc += Math.log(n - m + i) - Math.log(i);
  }
  return acc;
};

export const mcnemarExactTwoSided = ({
  candidateOnly,
  baselineOnly,
}: {
  readonly candidateOnly: number;
  readonly baselineOnly: number;
}): number => {
  const n = candidateOnly + baselineOnly;
  if (n <= 0) return 1;
  const k = Math.min(candidateOnly, baselineOnly);
  const logHalfN = -n * Math.LN2;
  let tail = 0;
  for (let i = 0; i <= k; i += 1) {
    tail += Math.exp(logChoose(n, i) + logHalfN);
  }
  return round6(clamp01(2 * tail));
};

const mulberry32 = (seed: number) => {
  let state = seed >>> 0;
  return () => {
    state = (state + 0x6d2b79f5) | 0;
    let t = Math.imul(state ^ (state >>> 15), 1 | state);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4_294_967_296;
  };
};

export const pairedBootstrapDeltaCi = ({
  pairs,
  iterations,
  seed,
}: {
  readonly pairs: ReadonlyArray<
    readonly [baselineHit: boolean, candidateHit: boolean]
  >;
  readonly iterations: number;
  readonly seed: number;
}): DeltaInterval => {
  const n = pairs.length;
  if (n === 0) return { low: 0, high: 0 };
  const rng = mulberry32(seed);
  const deltas: Array<number> = [];
  for (let iter = 0; iter < iterations; iter += 1) {
    let diff = 0;
    for (let i = 0; i < n; i += 1) {
      const idx = Math.floor(rng() * n);
      const pair = pairs[idx];
      if (pair !== undefined) {
        diff += (pair[1] ? 1 : 0) - (pair[0] ? 1 : 0);
      }
    }
    deltas.push(diff / n);
  }
  const sorted = Arr.sort(deltas, Order.Number);
  const lowIdx = Math.max(0, Math.floor(0.025 * (iterations - 1)));
  const highIdx = Math.min(iterations - 1, Math.ceil(0.975 * (iterations - 1)));
  return {
    low: round6(clampDelta(sorted[lowIdx] ?? 0)),
    high: round6(clampDelta(sorted[highIdx] ?? 0)),
  };
};

export const CorpusCaseResult = St({
  caseId: NE,
  familyId: NE,
  label: CorpusLabel,
  defectClass: CorpusDefectClass,
  baselineFlagged: B,
  baselineReasons: S.Array(NE),
  candidateFlagged: B,
  candidateVerdict: S.Literals([
    "UNCOVERED_CHANGE",
    "SILENT_WEAKENING",
    "SPEC_CHANGED",
    "REFACTOR_ONLY",
    "UNMENTIONED_DELTA",
  ]),
  candidateBlocking: B,
  triageCategory: S.NullOr(C.CounterexampleTriageCategory),
  triageVerdictDigest: S.NullOr(C.Sha256Digest),
  witnessInput: C.WellFormedText,
  replayDigest: C.Sha256Digest,
  durationMs: Nat,
});
export type CorpusCaseResult = typeof CorpusCaseResult.Type;

export const ArmMetrics = St({
  tp: Nat,
  fn: Nat,
  fp: Nat,
  tn: Nat,
  recall: Unit,
  recallCi: ConfidenceInterval,
  fpr: Unit,
  fprCi: ConfidenceInterval,
  precision: Unit,
});
export type ArmMetrics = typeof ArmMetrics.Type;

export const PairedComparison = St({
  positives: Nat,
  negatives: Nat,
  bothCaught: Nat,
  candidateOnlyCaught: Nat,
  baselineOnlyCaught: Nat,
  neitherCaught: Nat,
  bothClean: Nat,
  candidateOnlyFp: Nat,
  baselineOnlyFp: Nat,
  bothFp: Nat,
  catchRateDelta: SignedUnit,
  catchRateDeltaCi: DeltaInterval,
  mcnemarCatchPValue: Unit,
  fprDelta: SignedUnit,
  mcnemarFprPValue: Unit,
});
export type PairedComparison = typeof PairedComparison.Type;

const evalReportDigest = (body: {
  readonly schemaVersion: typeof CORPUS_EVAL_SCHEMA_VERSION;
  readonly protocolDigest: C.Sha256Digest;
  readonly totalCases: number;
  readonly familyCount: number;
  readonly baseline: ArmMetrics;
  readonly candidate: ArmMetrics;
  readonly paired: PairedComparison;
  readonly fpCapSatisfied: boolean;
  readonly failingExampleCaseId: string | null;
  readonly passingControlCaseId: string | null;
  readonly results: ReadonlyArray<CorpusCaseResult>;
}) => C.sha256Digest(C.canonicalJson(body));

export const CorpusEvalReport = St({
  schemaVersion: S.Literal(CORPUS_EVAL_SCHEMA_VERSION),
  protocolDigest: C.Sha256Digest,
  totalCases: Nat,
  familyCount: Nat,
  baseline: ArmMetrics,
  candidate: ArmMetrics,
  paired: PairedComparison,
  fpCapSatisfied: B,
  failingExampleCaseId: S.NullOr(NE),
  passingControlCaseId: S.NullOr(NE),
  results: S.Array(CorpusCaseResult),
  reportDigest: C.Sha256Digest,
}).check(
  S.makeFilter((r) => {
    const { reportDigest: expectedDigest, ...body } = r;
    return (
      (r.totalCases === r.results.length &&
        expectedDigest === evalReportDigest(body)) ||
      "corpus eval report digest mismatch"
    );
  })
);
export type CorpusEvalReport = typeof CorpusEvalReport.Type;

export const decodeCorpusEvalReport = (x: unknown) =>
  S.decodeUnknownResult(CorpusEvalReport)(x, strict);

const computeArmMetrics = (
  results: ReadonlyArray<CorpusCaseResult>,
  pick: (r: CorpusCaseResult) => boolean
): ArmMetrics => {
  let tp = 0;
  let fn = 0;
  let fp = 0;
  let tn = 0;
  for (const r of results) {
    const flagged = pick(r);
    if (r.label === "drift_defect") {
      if (flagged) tp += 1;
      else fn += 1;
    } else if (flagged) fp += 1;
    else tn += 1;
  }
  const pos = tp + fn;
  const neg = fp + tn;
  return {
    tp,
    fn,
    fp,
    tn,
    recall: round6(safeRatio(tp, pos)),
    recallCi: wilsonInterval({ successes: tp, total: pos }),
    fpr: round6(safeRatio(fp, neg)),
    fprCi: wilsonInterval({ successes: fp, total: neg }),
    precision: round6(safeRatio(tp, tp + fp)),
  };
};

const computePaired = (
  results: ReadonlyArray<CorpusCaseResult>,
  protocol: CorpusEvalProtocol
): PairedComparison => {
  let bothCaught = 0;
  let candidateOnlyCaught = 0;
  let baselineOnlyCaught = 0;
  let neitherCaught = 0;
  let bothClean = 0;
  let candidateOnlyFp = 0;
  let baselineOnlyFp = 0;
  let bothFp = 0;
  const posPairs: Array<readonly [boolean, boolean]> = [];
  for (const r of results) {
    const b = r.baselineFlagged;
    const c = r.candidateFlagged;
    if (r.label === "drift_defect") {
      posPairs.push([b, c]);
      if (b && c) bothCaught += 1;
      else if (!b && c) candidateOnlyCaught += 1;
      else if (b && !c) baselineOnlyCaught += 1;
      else neitherCaught += 1;
    } else if (b && c) bothFp += 1;
    else if (!b && c) candidateOnlyFp += 1;
    else if (b && !c) baselineOnlyFp += 1;
    else bothClean += 1;
  }
  const positives = posPairs.length;
  const negatives = bothClean + candidateOnlyFp + baselineOnlyFp + bothFp;
  const baseRecall = safeRatio(bothCaught + baselineOnlyCaught, positives);
  const candRecall = safeRatio(bothCaught + candidateOnlyCaught, positives);
  const baseFpr = safeRatio(bothFp + baselineOnlyFp, negatives);
  const candFpr = safeRatio(bothFp + candidateOnlyFp, negatives);
  return {
    positives,
    negatives,
    bothCaught,
    candidateOnlyCaught,
    baselineOnlyCaught,
    neitherCaught,
    bothClean,
    candidateOnlyFp,
    baselineOnlyFp,
    bothFp,
    catchRateDelta: round6(clampDelta(candRecall - baseRecall)),
    catchRateDeltaCi: pairedBootstrapDeltaCi({
      pairs: posPairs,
      iterations: protocol.bootstrapIterations,
      seed: protocol.bootstrapSeed,
    }),
    mcnemarCatchPValue: mcnemarExactTwoSided({
      candidateOnly: candidateOnlyCaught,
      baselineOnly: baselineOnlyCaught,
    }),
    fprDelta: round6(clampDelta(candFpr - baseFpr)),
    mcnemarFprPValue: mcnemarExactTwoSided({
      candidateOnly: candidateOnlyFp,
      baselineOnly: baselineOnlyFp,
    }),
  };
};

export interface CandidateRunnerOutcome {
  readonly verdict: DriftKind;
  readonly blocking: boolean;
  readonly replayDigest: C.Sha256Digest;
  readonly durationMs: number;
}

export type CorpusCandidateRunner = (
  item: CorpusEvalCase
) => E.Effect<CandidateRunnerOutcome, WitnessError>;

export type CorpusSuiteRunner = (
  cases: ReadonlyArray<CorpusEvalCase>
) => E.Effect<ReadonlyMap<string, CandidateRunnerOutcome>, WitnessError>;

const defaultCandidateRunner: CorpusCandidateRunner = (item) =>
  diffLeanSpecs({
    baseSource: item.baseSource,
    headSource: item.headSource,
  }).pipe(
    E.map((report) => ({
      verdict: report.verdict,
      blocking: report.blocking,
      replayDigest: C.sha256Digest(
        C.canonicalJson([
          report.baseHash,
          report.headHash,
          report.verdict,
          report.findings,
        ])
      ),
      durationMs: Math.max(0, Math.round(report.durationMs)),
    }))
  );

const sanitizeCaseKey = (caseId: string) =>
  Str.replaceAll(/[^A-Za-z0-9_]/gu, "_")(caseId);

const verdictOfFindings = (findings: ReadonlyArray<DeclFinding>): DriftKind => {
  const kinds = new Set(Arr.map(findings, (f) => f.kind));
  let verdict: DriftKind = kinds.has("SPEC_CHANGED")
    ? "SPEC_CHANGED"
    : "REFACTOR_ONLY";
  if (kinds.has("UNCOVERED_CHANGE")) verdict = "UNCOVERED_CHANGE";
  if (kinds.has("SILENT_WEAKENING")) verdict = "SILENT_WEAKENING";
  return verdict;
};

const findingBelongsToNs = (name: string, ns: string) =>
  name === ns ||
  Str.startsWith(`${ns}.`)(name) ||
  Str.includes(`.${ns}.`)(name) ||
  Str.endsWith(`.${ns}`)(name);

const prepareBatchedLeanSources = (cases: ReadonlyArray<CorpusEvalCase>) => {
  const nsByCase = new Map<string, string>();
  const seenKeys = new Set<string>();
  const baseParts: Array<string> = [];
  const headParts: Array<string> = [];
  for (const item of cases) {
    const key = sanitizeCaseKey(item.caseId);
    if (seenKeys.has(key)) {
      return Result.fail(
        WitnessError.make({
          message: `sanitized case key collision: ${key}`,
        })
      );
    }
    seenKeys.add(key);
    const ns = `Case_${key}`;
    nsByCase.set(item.caseId, ns);
    baseParts.push(`namespace ${ns}\n${item.baseSource}\nend ${ns}`);
    headParts.push(`namespace ${ns}\n${item.headSource}\nend ${ns}`);
  }
  return Result.succeed({
    nsByCase,
    baseSource: `${Arr.join(baseParts, "\n")}\n`,
    headSource: `${Arr.join(headParts, "\n")}\n`,
  });
};

export const batchedLeanSuiteRunner: CorpusSuiteRunner = (cases) =>
  E.gen(function* () {
    const prepared = yield* E.fromResult(prepareBatchedLeanSources(cases));
    const report = yield* diffLeanSpecs({
      baseSource: prepared.baseSource,
      headSource: prepared.headSource,
    });
    const perCaseDuration =
      cases.length === 0
        ? 0
        : Math.max(0, Math.round(report.durationMs / cases.length));
    const outcomes = new Map<string, CandidateRunnerOutcome>();
    for (const item of cases) {
      const ns = prepared.nsByCase.get(item.caseId) ?? "";
      const caseFindings = Arr.filter(report.findings, (f) =>
        findingBelongsToNs(f.name, ns)
      );
      const verdict = verdictOfFindings(caseFindings);
      const blocking = effectiveBlocking({
        ...report,
        verdict,
        blocking: false,
        findings: caseFindings,
        unmentionedSymbols: [],
      });
      outcomes.set(item.caseId, {
        verdict,
        blocking,
        replayDigest: C.sha256Digest(
          C.canonicalJson([
            report.baseHash,
            report.headHash,
            item.caseId,
            verdict,
            blocking,
            caseFindings,
          ])
        ),
        durationMs: perCaseDuration,
      });
    }
    return outcomes;
  });

export const runCorpusEval = ({
  protocol,
  cases,
  runner = defaultCandidateRunner,
  suiteRunner,
  concurrency = 2,
}: {
  readonly protocol: CorpusEvalProtocol;
  readonly cases: ReadonlyArray<CorpusEvalCase>;
  readonly runner?: CorpusCandidateRunner;
  readonly suiteRunner?: CorpusSuiteRunner;
  readonly concurrency?: number;
}): E.Effect<CorpusEvalReport, CorpusEvalError> =>
  E.gen(function* () {
    const validated = yield* E.fromResult(
      validateCorpusDisjointness({ protocol, cases })
    );
    const batchOutcomes =
      suiteRunner === undefined
        ? undefined
        : yield* suiteRunner(validated).pipe(
            E.mapError((err): CorpusEvalError => ({
              _tag: "CandidateEvalError",
              caseId: "batch",
              detail: err.message,
            }))
          );
    const results = yield* E.forEach(
      validated,
      (item) =>
        E.gen(function* () {
          const base = evaluateStatementTextBaseline({
            baseSource: item.baseSource,
            headSource: item.headSource,
          });
          const cand =
            batchOutcomes?.get(item.caseId) ??
            (yield* runner(item).pipe(
              E.mapError((err): CorpusEvalError => ({
                _tag: "CandidateEvalError",
                caseId: item.caseId,
                detail: err.message,
              }))
            ));
          const triage = cand.blocking
            ? C.classifyCounterexample({
                subject: item.caseId,
                property: item.propertyId,
                witnessInput: item.witnessInput,
                replay: {
                  status: "reproduced",
                  untouchedSource: true,
                  lawfulInput: true,
                  replayDigest: cand.replayDigest,
                },
                semanticsModelError: false,
                toolingError: null,
              })
            : null;
          const candidateFlagged =
            triage !== null && triage.category === "confirmed_source_finding";
          return {
            caseId: item.caseId,
            familyId: item.familyId,
            label: item.label,
            defectClass: item.defectClass,
            baselineFlagged: base.flagged,
            baselineReasons: base.reasons,
            candidateFlagged,
            candidateVerdict: cand.verdict,
            candidateBlocking: cand.blocking,
            triageCategory: triage?.category ?? null,
            triageVerdictDigest: triage?.verdictDigest ?? null,
            witnessInput: item.witnessInput,
            replayDigest: cand.replayDigest,
            durationMs: cand.durationMs,
          } satisfies CorpusCaseResult;
        }),
      { concurrency: Num.clamp(concurrency, { minimum: 1, maximum: 4 }) }
    );
    const baseline = computeArmMetrics(results, (r) => r.baselineFlagged);
    const candidate = computeArmMetrics(results, (r) => r.candidateFlagged);
    const paired = computePaired(results, protocol);
    const families = Arr.dedupe(
      Arr.map(validated, (c) => normFamily(c.familyId))
    );
    const failingExample = Option.orElse(
      Arr.findFirst(
        results,
        (r) =>
          r.label === "drift_defect" && r.candidateFlagged && !r.baselineFlagged
      ),
      () =>
        Arr.findFirst(
          results,
          (r) => r.label === "drift_defect" && r.candidateFlagged
        )
    );
    const passingControl = Option.orElse(
      Arr.findFirst(
        results,
        (r) =>
          r.label === "equivalent_refactor" &&
          !r.candidateFlagged &&
          r.baselineFlagged
      ),
      () =>
        Arr.findFirst(
          results,
          (r) => r.label === "equivalent_refactor" && !r.candidateFlagged
        )
    );
    const body = {
      schemaVersion:
        CORPUS_EVAL_SCHEMA_VERSION as typeof CORPUS_EVAL_SCHEMA_VERSION,
      protocolDigest: protocol.protocolDigest,
      totalCases: results.length,
      familyCount: families.length,
      baseline,
      candidate,
      paired,
      fpCapSatisfied: candidate.fpr <= protocol.falsePositiveCap,
      failingExampleCaseId:
        failingExample._tag === "Some" ? failingExample.value.caseId : null,
      passingControlCaseId:
        passingControl._tag === "Some" ? passingControl.value.caseId : null,
      results,
    };
    return {
      ...body,
      reportDigest: evalReportDigest(body),
    };
  });
