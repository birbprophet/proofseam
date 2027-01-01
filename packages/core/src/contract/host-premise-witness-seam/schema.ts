import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import {
  isNonBlankWellFormed,
  isPlainRecord,
  NonBlankWellFormedString as NB,
} from "../seam-value.ts";
import { digestOf, Sha256Digest as H, kit } from "../text.ts";
import {
  HOST_PREMISE_WITNESS_SCHEMA_VERSION,
  sortStrings,
  StrictNat,
} from "./constants.ts";

const { Struct: St, Array: A, Literal: L, Literals: Lit, Union: U } = S;
const { optionalKey: Opt, Boolean: B } = S;

export const HostStateRole = Lit(["lowered", "abstract", "pre-state"]);
export type HostStateRole = typeof HostStateRole.Type;

export const HostObservationPhase = Lit(["after", "before", "dropped"]);
export type HostObservationPhase = typeof HostObservationPhase.Type;

export const RefinementObservationSpec = St({
  stateRole: HostStateRole,
  stateVar: NB,
  phase: HostObservationPhase,
  expression: NB,
});
export type RefinementObservationSpec = typeof RefinementObservationSpec.Type;

export const RefinementTargetSpec = St({
  expectedLoweredVar: NB,
  abstractVar: NB,
  observedLhs: Opt(RefinementObservationSpec),
  observedRhs: Opt(RefinementObservationSpec),
  conclusionSignature: NB,
});
export type RefinementTargetSpec = typeof RefinementTargetSpec.Type;

export interface HostPremiseWitnessSource {
  readonly path: string;
  readonly content: string | null;
}

export const HostPremiseWitnessViolationCode = Lit([
  "invalid-input",
  "empty-theorems",
  "empty-fixtures",
  "empty-theorem-catalog",
  "duplicate-fixture",
  "duplicate-theorem",
  "duplicate-host-premise",
  "duplicate-completeness-premise",
  "malformed-constraint",
  "host-fixture-unhashed",
  "host-fixture-stale",
  "host-premise-missing-witness",
  "host-premise-parameter-mismatch",
  "host-premise-type-mismatch",
  "host-premise-unsatisfied",
  "host-constant-unwitnessed",
  "completeness-discharge-missing",
  "completeness-discharge-unverified",
  "completeness-discharge-sorry",
  "completeness-discharge-axiom",
  "completeness-discharge-premise-mismatch",
  "completeness-discharge-conclusion-mismatch",
  "completeness-discharge-circular",
  "refinement-target-missing",
  "refinement-target-weakened",
  "refinement-target-dropped-post-state",
  "refinement-target-tautological",
  "refinement-target-signature-mismatch",
  "unresolved-source",
  "unwired-theorem-symbol",
]);
export type HostPremiseWitnessViolationCode =
  typeof HostPremiseWitnessViolationCode.Type;

export const HostPremiseWitnessFinding = St({
  code: HostPremiseWitnessViolationCode,
  theorem: NB,
  subject: NB,
  message: NB,
});
export type HostPremiseWitnessFinding = typeof HostPremiseWitnessFinding.Type;

export const HostPremiseWitnessTotals = St({
  theorems: StrictNat,
  hostPremises: StrictNat,
  witnessedHostPremises: StrictNat,
  completenessPremises: StrictNat,
  dischargedCompletenessPremises: StrictNat,
  targetsChecked: StrictNat,
  targetsIntact: StrictNat,
});
export type HostPremiseWitnessTotals = typeof HostPremiseWitnessTotals.Type;

export const CompletenessPremiseDeclaration = St({
  premiseId: NB,
  predicate: NB,
  topLevelInvariant: NB,
  dischargingTheorem: Opt(NB),
});
export type CompletenessPremiseDeclaration =
  typeof CompletenessPremiseDeclaration.Type;

const buildDomainSchemas = <
  Exact extends S.Top,
  Sym extends S.Top,
  RepoPath extends S.Top,
>(
  HostExactNumber: Exact,
  HostPremiseSymbol: Sym,
  HostPremiseRepoPath: RepoPath
) => {
  const HostParameterValue = U([
    St({ kind: L("number"), value: HostExactNumber }),
    St({ kind: L("string"), value: NB }),
    St({ kind: L("boolean"), value: B }),
  ]);
  const HostPremiseConstraint = U([
    St({ kind: L("eq"), expected: HostParameterValue }),
    St({ kind: L("gte"), bound: HostExactNumber }),
    St({ kind: L("gt"), bound: HostExactNumber }),
    St({ kind: L("lte"), bound: HostExactNumber }),
    St({ kind: L("lt"), bound: HostExactNumber }),
    St({
      kind: L("range"),
      min: HostExactNumber,
      max: HostExactNumber,
      minInclusive: B,
      maxInclusive: B,
    }),
    St({ kind: L("one-of"), values: S.NonEmptyArray(HostParameterValue) }),
  ]);
  const HostParameterFixture = St({
    fixtureId: NB,
    parameter: NB,
    cluster: NB,
    slotOrBlock: StrictNat,
    snapshotHash: H,
    recordedValue: HostParameterValue,
    sourceUrl: Opt(NB),
    maxAgeSlots: Opt(StrictNat),
  });
  const HostPremiseDeclaration = St({
    premiseId: NB,
    parameter: NB,
    constraint: HostPremiseConstraint,
    assumedExpression: NB,
    witnessFixtureId: Opt(NB),
  });
  const DischargingTheoremRecord = St({
    theorem: HostPremiseSymbol,
    premise: NB,
    conclusion: NB,
    verified: B,
    usesSorry: B,
    axioms: A(NB),
    dependsOn: Opt(A(HostPremiseSymbol)),
    sourcePath: Opt(HostPremiseRepoPath),
  });
  const RefinementTheoremEntry = St({
    theorem: HostPremiseSymbol,
    sourcePath: Opt(HostPremiseRepoPath),
    hostPremises: A(HostPremiseDeclaration),
    assumedHostConstants: Opt(A(NB)),
    completenessPremises: A(CompletenessPremiseDeclaration),
    target: Opt(RefinementTargetSpec),
  });
  const HostPremiseWitnessInput = St({
    schemaVersion: L(HOST_PREMISE_WITNESS_SCHEMA_VERSION),
    seamId: NB,
    referenceSlot: Opt(StrictNat),
    maxFixtureAgeSlots: Opt(StrictNat),
    fixtures: A(HostParameterFixture),
    theoremCatalog: A(DischargingTheoremRecord),
    theorems: A(RefinementTheoremEntry),
  });
  return {
    HostParameterValue,
    HostPremiseConstraint,
    HostParameterFixture,
    HostPremiseDeclaration,
    DischargingTheoremRecord,
    RefinementTheoremEntry,
    HostPremiseWitnessInput,
  };
};

export interface VerdictShape {
  readonly schemaVersion: typeof HOST_PREMISE_WITNESS_SCHEMA_VERSION;
  readonly seamId: string;
  readonly accepted: boolean;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedTheorems: ReadonlyArray<string>;
  readonly checkedFixtures: ReadonlyArray<string>;
  readonly checkedCatalogTheorems: ReadonlyArray<string>;
  readonly totals: HostPremiseWitnessTotals;
  readonly violations: ReadonlyArray<HostPremiseWitnessFinding>;
  readonly verdictDigest: H;
}

export const EMPTY_TOTALS: HostPremiseWitnessTotals = {
  theorems: 0,
  hostPremises: 0,
  witnessedHostPremises: 0,
  completenessPremises: 0,
  dischargedCompletenessPremises: 0,
  targetsChecked: 0,
  targetsIntact: 0,
};

export const findingSortKey = (f: HostPremiseWitnessFinding): string =>
  canonicalJson([f.code, f.theorem, f.subject, f.message]);

export const buildVerdict = (body: {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedTheorems: ReadonlyArray<string>;
  readonly checkedFixtures: ReadonlyArray<string>;
  readonly checkedCatalogTheorems: ReadonlyArray<string>;
  readonly totals: HostPremiseWitnessTotals;
  readonly violations: ReadonlyArray<HostPremiseWitnessFinding>;
}): VerdictShape => {
  const seamId = isNonBlankWellFormed(body.seamId) ? body.seamId : "<input>";
  const checkedTheorems = sortStrings(Arr.dedupe(body.checkedTheorems));
  const checkedFixtures = sortStrings(Arr.dedupe(body.checkedFixtures));
  const checkedCatalogTheorems = sortStrings(
    Arr.dedupe(body.checkedCatalogTheorems)
  );
  const violations = kit.sortBy(body.violations, findingSortKey);
  const sealed = {
    schemaVersion: HOST_PREMISE_WITNESS_SCHEMA_VERSION,
    seamId,
    accepted: violations.length === 0,
    inputDigest: body.inputDigest,
    sourcesDigest: body.sourcesDigest,
    checkedTheorems,
    checkedFixtures,
    checkedCatalogTheorems,
    totals: body.totals,
    violations,
  };
  return {
    ...sealed,
    verdictDigest: digestOf("host-premise-witness-verdict/1", [
      canonicalJson({
        ...sealed,
        totals: { ...sealed.totals },
        violations: Arr.map(violations, (v) => ({ ...v })),
      }),
    ]),
  };
};

const refuseWithSeamId = (
  message: string,
  seamId: string
): VerdictShape =>
  buildVerdict({
    seamId,
    inputDigest: null,
    sourcesDigest: null,
    checkedTheorems: [],
    checkedFixtures: [],
    checkedCatalogTheorems: [],
    totals: EMPTY_TOTALS,
    violations: [
      {
        code: "invalid-input",
        theorem: "<input>",
        subject: "<input>",
        message: isNonBlankWellFormed(message)
          ? message
          : "Host premise witness input was refused",
      },
    ],
  });

export const refuseHostPremiseWitness = (message: string): VerdictShape =>
  refuseWithSeamId(message, "<input>");

export const extractSeamId = (raw: unknown): string =>
  isPlainRecord(raw) &&
  Rec.has(raw, "seamId") &&
  isNonBlankWellFormed(raw["seamId"])
    ? raw["seamId"]
    : "<input>";

const formatCanonicalMessages = (
  messages: ReadonlyArray<string>,
  canonicalizePath: (text: string) => string
): string => {
  const normalized = sortStrings(
    Arr.dedupe(Arr.map(messages, (m) => canonicalizePath(m)))
  );
  return Arr.join(normalized, "; ");
};

const formatCanonicalSchemaError = (
  message: string,
  canonicalizePath: (text: string) => string
): string => {
  const lines = Str.split("\n")(message);
  const blocks: Array<string> = [];
  for (const line of lines) {
    if (Str.startsWith("  at ")(line) && blocks.length > 0) {
      const lastIdx = blocks.length - 1;
      const prev = blocks[lastIdx] ?? "";
      blocks[lastIdx] = `${prev} ${Str.trim(line)}`;
    } else {
      const trimmed = Str.trim(line);
      if (trimmed.length > 0) blocks.push(trimmed);
    }
  }
  if (blocks.length === 0) return canonicalizePath(message);
  return formatCanonicalMessages(blocks, canonicalizePath);
};

const makeCpFailReporter = (
  violations: Array<HostPremiseWitnessFinding>,
  tName: string,
  cpId: string,
  thm: string
) => {
  let ok = true;
  const fail = (code: HostPremiseWitnessViolationCode, message: string) => {
    ok = false;
    violations.push({ code, theorem: tName, subject: cpId, message });
  };
  return {
    isOk: () => ok,
    unverified: () =>
      fail(
        "completeness-discharge-unverified",
        `Discharging theorem ${thm} is marked unverified`
      ),
    sorry: () =>
      fail(
        "completeness-discharge-sorry",
        `Discharging theorem ${thm} uses sorry/admit`
      ),
    badAxiom: (bad: ReadonlyArray<string>) =>
      fail(
        "completeness-discharge-axiom",
        `Discharging theorem ${thm} depends on non-standard axiom(s): ${Arr.join(bad, ", ")}`
      ),
    premiseMismatch: (got: string, exp: string) =>
      fail(
        "completeness-discharge-premise-mismatch",
        `Discharging theorem ${thm} assumes '${got}', expected top-level invariant '${exp}'`
      ),
    conclusionMismatch: (got: string, exp: string) =>
      fail(
        "completeness-discharge-conclusion-mismatch",
        `Discharging theorem ${thm} proves '${got}', expected completeness premise '${exp}'`
      ),
    circular: () =>
      fail(
        "completeness-discharge-circular",
        `Discharging theorem ${thm} forms a circular discharge with ${tName}`
      ),
    transMissing: (miss: string) =>
      fail(
        "completeness-discharge-missing",
        `Discharging theorem ${thm} transitively depends on missing theorem ${miss}`
      ),
    transUnverified: (unv: string) =>
      fail(
        "completeness-discharge-unverified",
        `Discharging theorem ${thm} transitively depends on unverified theorem ${unv}`
      ),
    transSorry: (sry: string) =>
      fail(
        "completeness-discharge-sorry",
        `Discharging theorem ${thm} transitively depends on sorry/admit theorem ${sry}`
      ),
    transBadAxiom: (depName: string, depBad: ReadonlyArray<string>) =>
      fail(
        "completeness-discharge-axiom",
        `Discharging theorem ${thm} transitively depends on ${depName} with non-standard axiom(s): ${Arr.join(depBad, ", ")}`
      ),
  };
};

export const schemaOps = {
  buildDomainSchemas,
  formatCanonicalMessages,
  formatCanonicalSchemaError,
  makeCpFailReporter,
  refuseWithSeamId,
};
