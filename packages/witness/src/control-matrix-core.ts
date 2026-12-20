import * as C from "@proofseam/contract";
import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as S from "effect/Schema";

export const ControlSurface = S.Literals(["A", "B", "C"]);
export type ControlSurface = typeof ControlSurface.Type;

export const ControlRole = S.Literals(["harmful", "harmless"]);
export type ControlRole = typeof ControlRole.Type;

export const ControlOutcome = S.Literals(["pass", "fail"]);
export type ControlOutcome = typeof ControlOutcome.Type;

export const ControlFailureReason = S.Literals([
  "missing-harmful",
  "missing-harmless",
  "missing-expected-code",
  "harmful-escaped",
  "wrong-failure-code",
  "harmless-rejected",
  "missing-witness",
  "missing-finding",
  "wrong-finding-kind",
  "wrong-finding-direction",
  "wrong-immutability",
  "wrong-violation-status",
  "wrong-diagnostic-codes",
  "wrong-refusal-detail",
  "wrong-violation-path",
]);
export type ControlFailureReason = typeof ControlFailureReason.Type;

export const ControlVariantVerdict = S.Struct({
  id: C.WellFormedString,
  role: ControlRole,
  expectedOutcome: ControlOutcome,
  actualOutcome: ControlOutcome,
  expectedCodes: S.Array(S.String),
  actualCodes: S.Array(S.String),
  passed: S.Boolean,
  reasons: S.Array(ControlFailureReason),
});
export type ControlVariantVerdict = typeof ControlVariantVerdict.Type;

export const ControlCaseVerdict = S.Struct({
  id: C.WellFormedString,
  surface: ControlSurface,
  description: C.WellFormedString,
  passed: S.Boolean,
  pairErrors: S.Array(ControlFailureReason),
  variants: S.Array(ControlVariantVerdict),
});
export type ControlCaseVerdict = typeof ControlCaseVerdict.Type;

export const ControlSurfaceCounts = S.Struct({
  total: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  passed: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  failed: S.Int.check(S.isGreaterThanOrEqualTo(0)),
});
export type ControlSurfaceCounts = typeof ControlSurfaceCounts.Type;

export const ControlMatrixReport = S.Struct({
  passed: S.Boolean,
  totalCases: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  passedCases: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  failedCases: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  bySurface: S.Struct({
    A: ControlSurfaceCounts,
    B: ControlSurfaceCounts,
    C: ControlSurfaceCounts,
  }),
  cases: S.Array(ControlCaseVerdict),
});
export type ControlMatrixReport = typeof ControlMatrixReport.Type;

export interface ControlVariantEvaluation {
  readonly id: string;
  readonly role: ControlRole;
  readonly expectedCodes: ReadonlyArray<string>;
  readonly actualOutcome: ControlOutcome;
  readonly actualCodes: ReadonlyArray<string>;
  readonly extraReasons?: ReadonlyArray<ControlFailureReason> | undefined;
}

const sortUnique = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  A.sort(A.dedupe(xs), Order.String);

export const sameStringSet = ({
  a,
  b,
}: {
  readonly a: ReadonlyArray<string>;
  readonly b: ReadonlyArray<string>;
}): boolean => {
  const sa = sortUnique(a);
  const sb = sortUnique(b);
  return sa.length === sb.length && A.every(sa, (x, i) => x === sb[i]);
};

export const evaluateControlPair = ({
  id,
  surface,
  description,
  variants,
}: {
  readonly id: string;
  readonly surface: ControlSurface;
  readonly description: string;
  readonly variants: ReadonlyArray<ControlVariantEvaluation>;
}): ControlCaseVerdict => {
  const pairErrors: Array<ControlFailureReason> = [];
  if (!A.some(variants, (v) => v.role === "harmful"))
    pairErrors.push("missing-harmful");
  if (!A.some(variants, (v) => v.role === "harmless"))
    pairErrors.push("missing-harmless");

  const evaluated = A.map(variants, (v): ControlVariantVerdict => {
    const expectedOutcome: ControlOutcome =
      v.role === "harmful" ? "fail" : "pass";
    const expectedCodes = sortUnique(v.expectedCodes);
    const actualCodes = sortUnique(v.actualCodes);
    const reasons: Array<ControlFailureReason> = [];
    if (v.role === "harmful") {
      if (expectedCodes.length === 0) reasons.push("missing-expected-code");
      if (v.actualOutcome !== "fail") reasons.push("harmful-escaped");
      else if (
        expectedCodes.length > 0 &&
        !sameStringSet({ a: expectedCodes, b: actualCodes })
      )
        reasons.push("wrong-failure-code");
    } else if (v.actualOutcome !== "pass" || actualCodes.length > 0) {
      reasons.push("harmless-rejected");
    }
    for (const extra of v.extraReasons ?? []) reasons.push(extra);
    return {
      id: v.id,
      role: v.role,
      expectedOutcome,
      actualOutcome: v.actualOutcome,
      expectedCodes,
      actualCodes,
      passed: reasons.length === 0,
      reasons,
    };
  });

  const passed = pairErrors.length === 0 && A.every(evaluated, (v) => v.passed);
  return {
    id,
    surface,
    description,
    passed,
    pairErrors,
    variants: evaluated,
  };
};

const countSurface = (
  cases: ReadonlyArray<ControlCaseVerdict>,
  surface: ControlSurface
): ControlSurfaceCounts => {
  const scoped = A.filter(cases, (c) => c.surface === surface);
  const passed = A.length(A.filter(scoped, (c) => c.passed));
  return {
    total: scoped.length,
    passed,
    failed: scoped.length - passed,
  };
};

export const summarizeControlMatrix = (
  cases: ReadonlyArray<ControlCaseVerdict>
): ControlMatrixReport => {
  const passedCases = A.length(A.filter(cases, (c) => c.passed));
  const failedCases = cases.length - passedCases;
  return {
    passed: cases.length > 0 && failedCases === 0,
    totalCases: cases.length,
    passedCases,
    failedCases,
    bySurface: {
      A: countSurface(cases, "A"),
      B: countSurface(cases, "B"),
      C: countSurface(cases, "C"),
    },
    cases,
  };
};
