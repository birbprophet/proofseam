import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";

export const makeEvidence = (input: {
  readonly axioms?: ReadonlyArray<string>;
  readonly stmtHash?: C.Sha256Digest;
  readonly statementText?: string;
  readonly closureHash?: C.Sha256Digest;
  readonly nonVacuity?: C.VacuityStatus;
}) => {
  const axs = input.axioms ?? [];
  const head =
    axs.length === 0
      ? "lean4 kernel: axiom-free proof"
      : `lean4 kernel proof; axioms: ${Arr.join(axs, ",")}`;
  const stmtPart =
    input.stmtHash === undefined ? "" : `; stmt=${input.stmtHash}`;
  const textPart =
    input.statementText === undefined
      ? ""
      : `; statement=${input.statementText}`;
  const closurePart =
    input.closureHash === undefined ? "" : `; closure=${input.closureHash}`;
  const vacPart =
    input.nonVacuity === undefined ? "" : `; non-vacuity=${input.nonVacuity}`;
  return `${head}${stmtPart}${textPart}${closurePart}${vacPart}; mem=systemd; sandbox=bwrap`;
};

export const makeStatementReport = (input: {
  readonly moduleName: string;
  readonly specHash: C.Sha256Digest;
  readonly toolchain: string;
  readonly theorems: ReadonlyArray<{
    readonly name: string;
    readonly rawType: string;
    readonly elaboratedType: string;
    readonly axioms: ReadonlyArray<string>;
    readonly defBody?: string;
  }>;
}): V.StatementInspectReport => {
  const closure: Array<V.StatementClosureEntry> = Arr.map(
    input.theorems,
    (t) => ({
      name: `${t.name}_helper`,
      module: input.moduleName,
      kind: "def",
      levelParams: [],
      elaboratedType: "Nat -> Nat",
      rawType: "F(C(Nat,[]),C(Nat,[]))",
      elaboratedValue: t.defBody ?? "fun n => n",
      rawValue: t.defBody ?? "L(C(Nat,[]),B0)",
      axioms: [],
      references: [],
    })
  );
  const theorems: Array<V.InspectedTheoremStatement> = Arr.map(
    input.theorems,
    (t, idx) => {
      const def = closure[idx];
      const statementHash = V.computeStatementHash({
        name: t.name,
        levelParams: [],
        rawType: t.rawType,
      });
      const transitiveClosureHash = V.computeTransitiveClosureHash({
        toolchain: input.toolchain,
        name: t.name,
        levelParams: [],
        rawType: t.rawType,
        axioms: t.axioms,
        definitions: def === undefined ? [] : [def],
      });
      return {
        name: t.name,
        module: input.moduleName,
        levelParams: [],
        elaboratedType: t.elaboratedType,
        rawType: t.rawType,
        statementHash,
        transitiveClosureHash,
        axioms: [...t.axioms],
        directReferences: def === undefined ? [] : [def.name],
        closureNames: def === undefined ? [] : [def.name],
      };
    }
  );
  const reportDigest = V.computeStatementReportDigest({
    moduleName: input.moduleName,
    specHash: input.specHash,
    toolchain: input.toolchain,
    theorems,
    closure,
  });
  return {
    schemaVersion: V.STATEMENT_INSPECT_SCHEMA_VERSION,
    moduleName: input.moduleName,
    specHash: input.specHash,
    toolchain: input.toolchain,
    backend: "lean4",
    zeroCache: true,
    cacheBypassed: true,
    cacheHits: 0,
    sandbox: "bwrap",
    memGuard: "systemd",
    theorems,
    closure,
    reportDigest,
  };
};

export interface ScenarioContext {
  readonly mod: string;
  readonly toolchain: string;
  readonly baseSpec: C.Sha256Digest;
  readonly headSpec: C.Sha256Digest;
  readonly stmt0: C.Sha256Digest;
  readonly stmt1: C.Sha256Digest;
  readonly closure0: C.Sha256Digest;
  readonly patch0: C.Sha256Digest;
  readonly claimA: C.SurfaceClaim;
  readonly claimB: C.SurfaceClaim;
  readonly baseReceipt: C.VerificationReceipt;
}

export const makeScenarioContext = (id: number): ScenarioContext => {
  const mod = `Proofseam.Mod${String(id)}`;
  const toolchain = "leanprover/lean4:v4.36.0";
  const baseSpec = C.sha256Digest(`base-spec-${String(id)}`);
  const headSpec = C.sha256Digest(`head-spec-${String(id)}`);
  const stmt0 = C.sha256Digest(`stmt-0-${String(id)}`);
  const stmt1 = C.sha256Digest(`stmt-1-${String(id)}`);
  const closure0 = C.sha256Digest(`closure-0-${String(id)}`);
  const patch0 = C.sha256Digest(`patch-0-${String(id)}`);
  const claimA: C.SurfaceClaim = {
    name: "thm_a",
    status: "proven",
    evidence: makeEvidence({ axioms: ["propext"], stmtHash: stmt0 }),
  };
  const claimB: C.SurfaceClaim = {
    name: "thm_b",
    status: "proven",
    evidence: makeEvidence({ axioms: [], stmtHash: stmt1 }),
  };
  const baseReceipt: C.VerificationReceipt = {
    moduleName: mod,
    specHash: baseSpec,
    backend: "lean4",
    toolchain,
    tcbLoc: 120,
    deBruijnBudgetLoc: 2200,
    policy: C.DEFAULT_VERIFICATION_POLICY,
    theoremCount: 2,
    claims: [claimA, claimB],
    mode: "strict",
    vacuity: [
      {
        name: "thm_a",
        hypothesisCount: 1,
        status: "witnessed",
        witnessTheorem: "thm_a_witness",
      },
      { name: "thm_b", hypothesisCount: 0, status: "unconditioned" },
    ],
  };
  return {
    mod,
    toolchain,
    baseSpec,
    headSpec,
    stmt0,
    stmt1,
    closure0,
    patch0,
    claimA,
    claimB,
    baseReceipt,
  };
};

export const SCENARIOS = [
  "identical",
  "unchangedWithPublicExpectedAxiom",
  "unchangedWithPublicExpectedAxiomAndStatements",
  "proofRefactorWithStatements",
  "proofRefactorWithEvidenceHash",
  "proofRefactorWithSignatures",
  "additiveVerifiedTheorem",
  "additiveVerifiedTheoremWithStatements",
  "additiveVerifiedTheoremWithStatementText",
  "additiveVerifiedModule",
  "fewerNonStandardAxioms",
  "backendUpgrade",
  "rungUpgrade",
  "vacuityUpgrade",
  "validPinnedDigests",
  "theoremDeleted",
  "statementAlteredInEvidence",
  "statementDroppedInHeadEvidence",
  "statementAlteredInReport",
  "statementAlteredInSignature",
  "closureDefAlteredInReport",
  "closureHashAlteredInEvidence",
  "specChangedWithoutStatementEvidence",
  "statusDowngradedAssumed",
  "statusDowngradedUnverified",
  "statusDowngradedInconclusive",
  "backendDowngraded",
  "rungDowngraded",
  "vacuityDowngraded",
  "vacuousHeadTheorem",
  "axiomAddedExisting",
  "axiomAddedNewTheorem",
  "newTheoremNotProven",
  "sorryInEvidence",
  "nativeDecideInEvidence",
  "forbiddenAxiomInEvidence",
  "forbiddenAxiomInPolicy",
  "unrecognizedEvidence",
  "headDiagnosticMode",
  "headOverTcbBudget",
  "headTheoremCountMismatch",
  "tamperedTheoremCountWithExpectedAxiom",
  "missingBaseReceipt",
  "missingHeadModule",
  "unmatchedModuleName",
  "asymmetricStatements",
  "tamperedReportDigest",
  "tamperedStatementHash",
  "duplicateJsonKeyBase",
  "duplicateJsonKeyHead",
  "corruptJsonInput",
  "pinnedClosureMissingActual",
  "pinnedClosureMismatch",
  "pinnedPatchMissingActual",
  "pinnedPatchMismatch",
  "pinnedBaseReceiptMismatch",
  "pinnedHeadReceiptMismatch",
  "pinnedToolchainMismatch",
  "addedClaimMissingFromReport",
  "addedClaimAxiomMismatchReport",
  "addedClaimStmtHashMismatchReport",
  "addedClaimStmtTextMismatchReport",
  "addedClaimNonStandardAxiomInReport",
  "addedClaimMissingFromSignatures",
  "addedClaimInconsistentSignature",
  "preservedClaimAxiomMismatchReport",
  "preservedClaimStmtTextMismatchReport",
  "preservedClaimAxiomMismatchSignature",
  "additiveModuleMissingReport",
] as const;

export type Scenario = (typeof SCENARIOS)[number];

export const EXPECTED_FAILURE_CODE: Readonly<
  Partial<Record<Scenario, V.StatementImmutabilityViolationCode>>
> = {
  theoremDeleted: "theorem-deleted",
  statementAlteredInEvidence: "statement-altered",
  statementDroppedInHeadEvidence: "statement-altered",
  statementAlteredInReport: "statement-altered",
  statementAlteredInSignature: "statement-altered",
  closureDefAlteredInReport: "closure-altered",
  closureHashAlteredInEvidence: "closure-altered",
  specChangedWithoutStatementEvidence: "statement-altered",
  statusDowngradedAssumed: "status-downgraded",
  statusDowngradedUnverified: "forbidden-gap",
  statusDowngradedInconclusive: "forbidden-gap",
  backendDowngraded: "status-downgraded",
  rungDowngraded: "status-downgraded",
  vacuityDowngraded: "status-downgraded",
  vacuousHeadTheorem: "forbidden-gap",
  axiomAddedExisting: "axiom-added",
  axiomAddedNewTheorem: "axiom-added",
  newTheoremNotProven: "forbidden-gap",
  sorryInEvidence: "forbidden-gap",
  nativeDecideInEvidence: "forbidden-gap",
  forbiddenAxiomInEvidence: "forbidden-gap",
  forbiddenAxiomInPolicy: "forbidden-gap",
  unrecognizedEvidence: "forbidden-gap",
  headDiagnosticMode: "invalid-receipt",
  headOverTcbBudget: "invalid-receipt",
  headTheoremCountMismatch: "invalid-receipt",
  tamperedTheoremCountWithExpectedAxiom: "invalid-receipt",
  missingBaseReceipt: "missing-receipt",
  missingHeadModule: "missing-receipt",
  unmatchedModuleName: "unmatched-receipt",
  asymmetricStatements: "unmatched-receipt",
  tamperedReportDigest: "invalid-receipt",
  tamperedStatementHash: "invalid-receipt",
  duplicateJsonKeyBase: "invalid-receipt",
  duplicateJsonKeyHead: "invalid-receipt",
  corruptJsonInput: "invalid-receipt",
  pinnedClosureMissingActual: "unverified-digest-pin",
  pinnedClosureMismatch: "unverified-digest-pin",
  pinnedPatchMissingActual: "unverified-digest-pin",
  pinnedPatchMismatch: "unverified-digest-pin",
  pinnedBaseReceiptMismatch: "unverified-digest-pin",
  pinnedHeadReceiptMismatch: "unverified-digest-pin",
  pinnedToolchainMismatch: "unmatched-receipt",
  addedClaimMissingFromReport: "unmatched-receipt",
  addedClaimAxiomMismatchReport: "unmatched-receipt",
  addedClaimStmtHashMismatchReport: "unmatched-receipt",
  addedClaimStmtTextMismatchReport: "unmatched-receipt",
  addedClaimNonStandardAxiomInReport: "axiom-added",
  addedClaimMissingFromSignatures: "unmatched-receipt",
  addedClaimInconsistentSignature: "unmatched-receipt",
  preservedClaimAxiomMismatchReport: "unmatched-receipt",
  preservedClaimStmtTextMismatchReport: "unmatched-receipt",
  preservedClaimAxiomMismatchSignature: "unmatched-receipt",
  additiveModuleMissingReport: "unmatched-receipt",
};
