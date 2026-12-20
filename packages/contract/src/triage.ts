import * as S from "effect/Schema";

import { digestOf } from "./internal.ts";
import { Sha256Digest } from "./merkle.ts";
import { canonicalJson } from "./seam.ts";
import { WellFormedString as NE, WellFormedText } from "./text.ts";

export const TRIAGE_SCHEMA_VERSION = "counterexample-triage/1";
const strict = { onExcessProperty: "error" } as const;
const [St, B] = [S.Struct, S.Boolean];
export const COUNTEREXAMPLE_TRIAGE_CATEGORIES = [
  "confirmed_source_finding",
  "semantics_model_error",
  "tooling_failure",
  "impossible_input_domain_gap",
  "unresolved_candidate",
] as const;
export const CounterexampleTriageCategory = S.Literals(
  COUNTEREXAMPLE_TRIAGE_CATEGORIES
);
export type CounterexampleTriageCategory =
  typeof CounterexampleTriageCategory.Type;
export const CounterexampleFixKind = S.Literals([
  "source_fix",
  "premise_narrowing",
  "input_exclusion",
  "model_alignment",
  "domain_refinement",
  "none",
]);
export type CounterexampleFixKind = typeof CounterexampleFixKind.Type;
export const CounterexampleFixRefusalCode = S.Literals([
  "premise-exclusion-forbidden",
  "non-source-fix",
  "failing-input-not-resolved",
  "unconfirmed-finding",
]);
export type CounterexampleFixRefusalCode =
  typeof CounterexampleFixRefusalCode.Type;
export const CounterexampleTriageEvidence = St({
  subject: NE,
  property: NE,
  witnessInput: WellFormedText,
  replay: St({
    status: S.Literals([
      "unreplayed",
      "reproduced",
      "not_reproduced",
      "tooling_error",
    ]),
    untouchedSource: B,
    lawfulInput: B,
    replayDigest: S.NullOr(Sha256Digest),
  }),
  semanticsModelError: B,
  toolingError: S.NullOr(NE),
});
export type CounterexampleTriageEvidence =
  typeof CounterexampleTriageEvidence.Type;
export type CounterexampleReplayStatus =
  CounterexampleTriageEvidence["replay"]["status"];
export const decodeCounterexampleTriageEvidence = (x: unknown) =>
  S.decodeUnknownResult(CounterexampleTriageEvidence)(x, strict);

const classify = (
  e: CounterexampleTriageEvidence
): readonly [CounterexampleTriageCategory, string] => {
  const r = e.replay;
  if (r.status === "tooling_error")
    return ["tooling_failure", e.toolingError ?? "replay tooling error"];
  if (r.status === "unreplayed")
    return ["unresolved_candidate", "fail-closed: unreplayed"];
  if (e.toolingError !== null) return ["tooling_failure", e.toolingError];
  if (e.semanticsModelError) return ["semantics_model_error", "model error"];
  if (!r.lawfulInput) return ["impossible_input_domain_gap", "unlawful input"];
  if (!r.untouchedSource)
    return ["unresolved_candidate", "fail-closed: modified source"];
  if (r.replayDigest === null)
    return ["unresolved_candidate", "fail-closed: missing digest"];
  return r.status === "reproduced"
    ? ["confirmed_source_finding", "replayed on untouched source"]
    : ["unresolved_candidate", "fail-closed: not reproduced"];
};
export const deriveTriageCategory = (e: CounterexampleTriageEvidence) =>
  classify(e)[0];
export const triageVerdictDigest = (v: {
  readonly category: CounterexampleTriageCategory;
  readonly evidence: CounterexampleTriageEvidence;
  readonly reason: string;
}): Sha256Digest =>
  digestOf(TRIAGE_SCHEMA_VERSION, [
    v.category,
    canonicalJson(v.evidence),
    v.reason,
  ]);
export const CounterexampleTriageVerdict = St({
  schemaVersion: S.Literal(TRIAGE_SCHEMA_VERSION),
  category: CounterexampleTriageCategory,
  evidence: CounterexampleTriageEvidence,
  reason: NE,
  verdictDigest: Sha256Digest,
}).check(
  S.makeFilter((v) => {
    const exp = deriveTriageCategory(v.evidence);
    if (v.category !== exp) return `expected ${exp}`;
    return v.verdictDigest === triageVerdictDigest(v) || "digest mismatch";
  })
);
export type CounterexampleTriageVerdict =
  typeof CounterexampleTriageVerdict.Type;
export const decodeCounterexampleTriageVerdict = (x: unknown) =>
  S.decodeUnknownResult(CounterexampleTriageVerdict)(x, strict);
export const classifyCounterexample = (
  evidence: CounterexampleTriageEvidence
): CounterexampleTriageVerdict => {
  const [category, reason] = classify(evidence);
  const body = { category, evidence, reason };
  return {
    schemaVersion: TRIAGE_SCHEMA_VERSION,
    ...body,
    verdictDigest: triageVerdictDigest(body),
  };
};
export const CounterexampleFixAssessment = St({
  fixKind: CounterexampleFixKind,
  premisesNarrowed: B,
  failingInputStillAdmitted: B,
  failingInputPassesAfterFix: B,
  sourceModified: B,
});
export type CounterexampleFixAssessment =
  typeof CounterexampleFixAssessment.Type;
export const CounterexampleFixVerdict = St({
  category: CounterexampleTriageCategory,
  accepted: B,
  countsAsConfirmedSourceFix: B,
  refusals: S.Array(St({ code: CounterexampleFixRefusalCode, reason: NE })),
}).check(
  S.makeFilter((v) => {
    if (v.accepted !== (v.refusals.length === 0)) return "bad accepted";
    return (
      !v.countsAsConfirmedSourceFix ||
      (v.accepted && v.category === "confirmed_source_finding") ||
      "bad confirmed fix"
    );
  })
);
export type CounterexampleFixVerdict = typeof CounterexampleFixVerdict.Type;

export const evaluateCounterexampleFix = ({
  category,
  fix,
}: {
  readonly category: CounterexampleTriageCategory;
  readonly fix: CounterexampleFixAssessment;
}): CounterexampleFixVerdict => {
  const refusals: Array<CounterexampleFixVerdict["refusals"][number]> = [];
  const fail = (code: CounterexampleFixRefusalCode, reason: string) =>
    refusals.push({ code, reason });
  const excluded =
    fix.fixKind === "premise_narrowing" ||
    fix.fixKind === "input_exclusion" ||
    fix.premisesNarrowed ||
    !fix.failingInputStillAdmitted;
  if (
    category === "confirmed_source_finding" ||
    category === "semantics_model_error"
  ) {
    if (excluded) fail("premise-exclusion-forbidden", "premise excluded");
    if (
      category === "confirmed_source_finding"
        ? fix.fixKind !== "source_fix" || !fix.sourceModified
        : fix.fixKind !== "model_alignment"
    )
      fail("non-source-fix", "wrong fix kind");
    if (!fix.failingInputPassesAfterFix)
      fail("failing-input-not-resolved", "failing input still fails");
  } else if (category === "impossible_input_domain_gap") {
    if (fix.fixKind !== "domain_refinement")
      fail("non-source-fix", "requires domain refinement");
  } else fail("unconfirmed-finding", `unconfirmed ${category}`);
  const accepted = refusals.length === 0;
  return {
    category,
    accepted,
    countsAsConfirmedSourceFix:
      accepted && category === "confirmed_source_finding",
    refusals,
  };
};
