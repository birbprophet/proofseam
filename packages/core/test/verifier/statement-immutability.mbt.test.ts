import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

const makeEvidence = (input: {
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

const makeStatementReport = (input: {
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

const SCENARIOS = [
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

type Scenario = (typeof SCENARIOS)[number];

const EXPECTED_FAILURE_CODE: Readonly<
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

const runScenario = (
  scenario: Scenario,
  id: number
): V.StatementImmutabilityVerdict => {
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

  switch (scenario) {
    case "identical":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: baseReceipt,
      });
    case "unchangedWithPublicExpectedAxiom": {
      const withExpectedAxiom: C.VerificationReceipt = {
        ...baseReceipt,
        theoremCount: 2,
        claims: [
          ...baseReceipt.claims,
          {
            name: "CustomExpectedAxiom",
            status: "assumed",
            evidence: "expected axiom",
          },
        ],
      };
      return V.compareStatementImmutability({
        baseReceipt: withExpectedAxiom,
        headReceipt: withExpectedAxiom,
      });
    }
    case "unchangedWithPublicExpectedAxiomAndStatements": {
      const thms = [
        {
          name: "thm_a",
          rawType: "F(C(Nat,[]),C(Eq,[]))",
          elaboratedType: "forall n : Nat, n = n",
          axioms: ["propext"],
        },
        {
          name: "thm_b",
          rawType: "C(True,[])",
          elaboratedType: "True",
          axioms: [],
        },
      ];
      const rep = makeStatementReport({
        moduleName: mod,
        specHash: baseSpec,
        toolchain,
        theorems: thms,
      });
      const withExpectedAxiom: C.VerificationReceipt = {
        ...baseReceipt,
        theoremCount: 2,
        claims: [
          {
            name: "thm_a",
            status: "proven",
            evidence: makeEvidence({ axioms: ["propext"] }),
          },
          {
            name: "thm_b",
            status: "proven",
            evidence: makeEvidence({ axioms: [] }),
          },
          {
            name: "CustomExpectedAxiom",
            status: "assumed",
            evidence: "expected axiom",
          },
        ],
      };
      return V.compareStatementImmutability({
        baseReceipt: withExpectedAxiom,
        headReceipt: withExpectedAxiom,
        baseStatements: rep,
        headStatements: rep,
      });
    }
    case "proofRefactorWithStatements": {
      const headReceipt: C.VerificationReceipt = {
        ...baseReceipt,
        specHash: headSpec,
        claims: [
          {
            name: "thm_a",
            status: "proven",
            evidence: makeEvidence({ axioms: ["propext", "Quot.sound"] }),
          },
          {
            name: "thm_b",
            status: "proven",
            evidence: makeEvidence({ axioms: [] }),
          },
        ],
      };
      const baseNoStmt: C.VerificationReceipt = {
        ...baseReceipt,
        claims: [
          {
            name: "thm_a",
            status: "proven",
            evidence: makeEvidence({ axioms: ["propext"] }),
          },
          {
            name: "thm_b",
            status: "proven",
            evidence: makeEvidence({ axioms: [] }),
          },
        ],
      };
      const baseThms = [
        {
          name: "thm_a",
          rawType: "F(C(Nat,[]),C(Eq,[]))",
          elaboratedType: "forall n : Nat, n = n",
          axioms: ["propext"],
        },
        {
          name: "thm_b",
          rawType: "C(True,[])",
          elaboratedType: "True",
          axioms: [],
        },
      ];
      const headThms = [
        {
          name: "thm_a",
          rawType: "F(C(Nat,[]),C(Eq,[]))",
          elaboratedType: "forall n : Nat, n = n",
          axioms: ["propext", "Quot.sound"],
        },
        {
          name: "thm_b",
          rawType: "C(True,[])",
          elaboratedType: "True",
          axioms: [],
        },
      ];
      return V.compareStatementImmutability({
        baseReceipt: baseNoStmt,
        headReceipt,
        baseStatements: makeStatementReport({
          moduleName: mod,
          specHash: baseSpec,
          toolchain,
          theorems: baseThms,
        }),
        headStatements: makeStatementReport({
          moduleName: mod,
          specHash: headSpec,
          toolchain,
          theorems: headThms,
        }),
      });
    }
    case "proofRefactorWithEvidenceHash":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: { ...baseReceipt, specHash: headSpec },
      });
    case "proofRefactorWithSignatures": {
      const sigs: ReadonlyArray<C.TheoremSignature> = [
        {
          name: "thm_a",
          statementHash: stmt0,
          statement: "forall n : Nat, n = n",
          allowedAxioms: ["propext"],
        },
        {
          name: "thm_b",
          statementHash: stmt1,
          statement: "True",
          allowedAxioms: [],
        },
      ];
      const noStmtClaims: ReadonlyArray<C.SurfaceClaim> = [
        {
          name: "thm_a",
          status: "proven",
          evidence: makeEvidence({ axioms: ["propext"] }),
        },
        {
          name: "thm_b",
          status: "proven",
          evidence: makeEvidence({ axioms: [] }),
        },
      ];
      return V.compareStatementImmutability({
        baseReceipt: {
          ...baseReceipt,
          claims: noStmtClaims,
        },
        headReceipt: {
          ...baseReceipt,
          specHash: headSpec,
          claims: noStmtClaims,
        },
        baseStatements: sigs,
        headStatements: sigs,
      });
    }
    case "additiveVerifiedTheorem":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          specHash: headSpec,
          theoremCount: 3,
          claims: [
            ...baseReceipt.claims,
            {
              name: "thm_c",
              status: "proven",
              evidence: makeEvidence({
                axioms: ["propext"],
                stmtHash: C.sha256Digest("stmt-c"),
              }),
            },
          ],
        },
      });
    case "additiveVerifiedTheoremWithStatements": {
      const baseThms = [
        {
          name: "thm_a",
          rawType: "F(C(Nat,[]),C(Eq,[]))",
          elaboratedType: "forall n : Nat, n = n",
          axioms: ["propext"],
        },
        {
          name: "thm_b",
          rawType: "C(True,[])",
          elaboratedType: "True",
          axioms: [],
        },
      ];
      const addedThm = {
        name: "thm_c",
        rawType: "C(True,[])",
        elaboratedType: "True",
        axioms: ["propext"],
      };
      const baseRep = makeStatementReport({
        moduleName: mod,
        specHash: baseSpec,
        toolchain,
        theorems: baseThms,
      });
      const headRep = makeStatementReport({
        moduleName: mod,
        specHash: headSpec,
        toolchain,
        theorems: [...baseThms, addedThm],
      });
      const addedStmtHash = V.computeStatementHash({
        name: addedThm.name,
        levelParams: [],
        rawType: addedThm.rawType,
      });
      const baseNoStmt: C.VerificationReceipt = {
        ...baseReceipt,
        claims: [
          {
            name: "thm_a",
            status: "proven",
            evidence: makeEvidence({ axioms: ["propext"] }),
          },
          {
            name: "thm_b",
            status: "proven",
            evidence: makeEvidence({ axioms: [] }),
          },
        ],
      };
      return V.compareStatementImmutability({
        baseReceipt: baseNoStmt,
        headReceipt: {
          ...baseNoStmt,
          specHash: headSpec,
          theoremCount: 3,
          claims: [
            ...baseNoStmt.claims,
            {
              name: "thm_c",
              status: "proven",
              evidence: makeEvidence({
                axioms: ["propext"],
                stmtHash: addedStmtHash,
              }),
            },
          ],
        },
        baseStatements: baseRep,
        headStatements: headRep,
      });
    }
    case "additiveVerifiedModule":
      return V.compareStatementImmutability({
        baseReceipt: [baseReceipt],
        headReceipt: [
          baseReceipt,
          {
            ...baseReceipt,
            moduleName: `${mod}.Extra`,
            theoremCount: 1,
            claims: [
              {
                name: "thm_extra",
                status: "proven",
                evidence: makeEvidence({ axioms: [] }),
              },
            ],
            vacuity: [
              {
                name: "thm_extra",
                hypothesisCount: 0,
                status: "unconditioned",
              },
            ],
          },
        ],
      });
    case "fewerNonStandardAxioms":
      return V.compareStatementImmutability({
        baseReceipt: {
          ...baseReceipt,
          claims: [
            {
              name: "thm_a",
              status: "assumed",
              evidence: makeEvidence({
                axioms: ["propext", "CustomAxiom"],
                stmtHash: stmt0,
              }),
            },
            {
              name: "thm_b",
              status: "proven",
              evidence: makeEvidence({ axioms: [], stmtHash: stmt1 }),
            },
          ],
        },
        headReceipt: {
          ...baseReceipt,
          specHash: headSpec,
          claims: [
            {
              name: "thm_a",
              status: "proven",
              evidence: makeEvidence({ axioms: ["propext"], stmtHash: stmt0 }),
            },
            {
              name: "thm_b",
              status: "proven",
              evidence: makeEvidence({ axioms: [], stmtHash: stmt1 }),
            },
          ],
        },
      });
    case "backendUpgrade":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: { ...baseReceipt, backend: "independent-kernel" },
      });
    case "rungUpgrade":
      return V.compareStatementImmutability({
        baseReceipt: { ...baseReceipt, rung: "SMT-Bounded" },
        headReceipt: { ...baseReceipt, rung: "Kernel-Proven" },
      });
    case "vacuityUpgrade":
      return V.compareStatementImmutability({
        baseReceipt: {
          ...baseReceipt,
          vacuity: [
            { name: "thm_a", hypothesisCount: 1, status: "unwitnessed" },
            { name: "thm_b", hypothesisCount: 0, status: "unconditioned" },
          ],
        },
        headReceipt: baseReceipt,
      });
    case "validPinnedDigests": {
      const headReceipt = { ...baseReceipt, specHash: headSpec };
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt,
        pinned: {
          baseReceiptDigest: C.receiptDigest(baseReceipt),
          headReceiptDigest: C.receiptDigest(headReceipt),
          baseSpecHash: baseSpec,
          headSpecHash: headSpec,
          closureDigest: closure0,
          patchDigest: patch0,
          toolchain,
        },
        actualDigests: {
          closureDigest: closure0,
          patchDigest: patch0,
        },
      });
    }
    case "theoremDeleted":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          theoremCount: 1,
          claims: Arr.take(baseReceipt.claims, 1),
        },
      });
    case "statementAlteredInEvidence":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          specHash: headSpec,
          claims: [
            {
              name: "thm_a",
              status: "proven",
              evidence: makeEvidence({
                axioms: ["propext"],
                stmtHash: C.sha256Digest("mutated-stmt"),
              }),
            },
            claimB,
          ],
        },
      });
    case "statementDroppedInHeadEvidence":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          specHash: headSpec,
          claims: [
            {
              name: "thm_a",
              status: "proven",
              evidence: makeEvidence({ axioms: ["propext"] }),
            },
            claimB,
          ],
        },
      });
    case "statementAlteredInReport": {
      const baseRep = makeStatementReport({
        moduleName: mod,
        specHash: baseSpec,
        toolchain,
        theorems: [
          {
            name: "thm_a",
            rawType: "F(C(Nat,[]),C(Eq,[]))",
            elaboratedType: "forall n : Nat, n = n",
            axioms: ["propext"],
          },
          {
            name: "thm_b",
            rawType: "C(True,[])",
            elaboratedType: "True",
            axioms: [],
          },
        ],
      });
      const headRep = makeStatementReport({
        moduleName: mod,
        specHash: headSpec,
        toolchain,
        theorems: [
          {
            name: "thm_a",
            rawType: "C(True,[])",
            elaboratedType: "True",
            axioms: ["propext"],
          },
          {
            name: "thm_b",
            rawType: "C(True,[])",
            elaboratedType: "True",
            axioms: [],
          },
        ],
      });
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: { ...baseReceipt, specHash: headSpec },
        baseStatements: baseRep,
        headStatements: headRep,
      });
    }
    case "statementAlteredInSignature":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: { ...baseReceipt, specHash: headSpec },
        baseStatements: [
          {
            name: "thm_a",
            statementHash: stmt0,
            statement: "forall n : Nat, n = n",
            allowedAxioms: ["propext"],
          },
          {
            name: "thm_b",
            statementHash: stmt1,
            statement: "True",
            allowedAxioms: [],
          },
        ],
        headStatements: [
          {
            name: "thm_a",
            statementHash: C.sha256Digest("weakened"),
            statement: "True",
            allowedAxioms: ["propext"],
          },
          {
            name: "thm_b",
            statementHash: stmt1,
            statement: "True",
            allowedAxioms: [],
          },
        ],
      });
    case "closureDefAlteredInReport": {
      const baseRep = makeStatementReport({
        moduleName: mod,
        specHash: baseSpec,
        toolchain,
        theorems: [
          {
            name: "thm_a",
            rawType: "F(C(Nat,[]),C(Eq,[]))",
            elaboratedType: "forall n : Nat, n = n",
            axioms: ["propext"],
            defBody: "L(C(Nat,[]),B0)",
          },
          {
            name: "thm_b",
            rawType: "C(True,[])",
            elaboratedType: "True",
            axioms: [],
          },
        ],
      });
      const headRep = makeStatementReport({
        moduleName: mod,
        specHash: headSpec,
        toolchain,
        theorems: [
          {
            name: "thm_a",
            rawType: "F(C(Nat,[]),C(Eq,[]))",
            elaboratedType: "forall n : Nat, n = n",
            axioms: ["propext"],
            defBody: "L(C(Nat,[]),N0)",
          },
          {
            name: "thm_b",
            rawType: "C(True,[])",
            elaboratedType: "True",
            axioms: [],
          },
        ],
      });
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: { ...baseReceipt, specHash: headSpec },
        baseStatements: baseRep,
        headStatements: headRep,
      });
    }
    case "closureHashAlteredInEvidence":
      return V.compareStatementImmutability({
        baseReceipt: {
          ...baseReceipt,
          claims: [
            {
              name: "thm_a",
              status: "proven",
              evidence: makeEvidence({
                axioms: ["propext"],
                stmtHash: stmt0,
                closureHash: closure0,
              }),
            },
            claimB,
          ],
        },
        headReceipt: {
          ...baseReceipt,
          claims: [
            {
              name: "thm_a",
              status: "proven",
              evidence: makeEvidence({
                axioms: ["propext"],
                stmtHash: stmt0,
                closureHash: C.sha256Digest("mutated-closure"),
              }),
            },
            claimB,
          ],
        },
      });
    case "specChangedWithoutStatementEvidence": {
      const noStmt: C.VerificationReceipt = {
        ...baseReceipt,
        claims: Arr.map(baseReceipt.claims, (c) => ({
          ...c,
          evidence: makeEvidence({ axioms: ["propext"] }),
        })),
      };
      return V.compareStatementImmutability({
        baseReceipt: noStmt,
        headReceipt: { ...noStmt, specHash: headSpec },
      });
    }
    case "statusDowngradedAssumed":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          claims: [{ ...claimA, status: "assumed" }, claimB],
        },
      });
    case "statusDowngradedUnverified":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          claims: [{ ...claimA, status: "unverified" }, claimB],
        },
      });
    case "statusDowngradedInconclusive":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          claims: [{ ...claimA, status: "inconclusive" }, claimB],
        },
      });
    case "backendDowngraded":
      return V.compareStatementImmutability({
        baseReceipt: { ...baseReceipt, backend: "independent-kernel" },
        headReceipt: baseReceipt,
      });
    case "rungDowngraded":
      return V.compareStatementImmutability({
        baseReceipt: { ...baseReceipt, rung: "Kernel-Proven" },
        headReceipt: { ...baseReceipt, rung: "SMT-Bounded" },
      });
    case "vacuityDowngraded":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          vacuity: [
            { name: "thm_a", hypothesisCount: 1, status: "unwitnessed" },
            { name: "thm_b", hypothesisCount: 0, status: "unconditioned" },
          ],
        },
      });
    case "vacuousHeadTheorem":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          vacuity: [
            { name: "thm_a", hypothesisCount: 1, status: "vacuous" },
            { name: "thm_b", hypothesisCount: 0, status: "unconditioned" },
          ],
        },
      });
    case "axiomAddedExisting":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          claims: [
            {
              name: "thm_a",
              status: "proven",
              evidence: makeEvidence({
                axioms: ["propext", "SneakyAxiom"],
                stmtHash: stmt0,
              }),
            },
            claimB,
          ],
        },
      });
    case "axiomAddedNewTheorem":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          theoremCount: 3,
          claims: [
            ...baseReceipt.claims,
            {
              name: "thm_c",
              status: "proven",
              evidence: makeEvidence({
                axioms: ["propext", "NewCustomAx"],
                stmtHash: C.sha256Digest("stmt-c"),
              }),
            },
          ],
        },
      });
    case "newTheoremNotProven":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          theoremCount: 3,
          claims: [
            ...baseReceipt.claims,
            {
              name: "thm_c",
              status: "assumed",
              evidence: "expected axiom",
            },
          ],
        },
      });
    case "sorryInEvidence":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          claims: [
            {
              name: "thm_a",
              status: "proven",
              evidence: `lean4 kernel proof; axioms: propext,sorryAx; stmt=${stmt0}; mem=systemd; sandbox=bwrap`,
            },
            claimB,
          ],
        },
      });
    case "nativeDecideInEvidence":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          claims: [
            {
              name: "thm_a",
              status: "proven",
              evidence: `lean4 kernel: axiom-free proof; compare=native_decide; stmt=${stmt0}; mem=systemd; sandbox=bwrap`,
            },
            claimB,
          ],
        },
      });
    case "forbiddenAxiomInEvidence":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          claims: [
            {
              name: "thm_a",
              status: "proven",
              evidence: `lean4 kernel proof; axioms: Lean.trustCompiler; stmt=${stmt0}; mem=systemd; sandbox=bwrap`,
            },
            claimB,
          ],
        },
      });
    case "forbiddenAxiomInPolicy":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: baseReceipt,
        allowedStandardAxioms: ["propext", "sorryAx"],
      });
    case "unrecognizedEvidence":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          claims: [
            {
              name: "thm_a",
              status: "proven",
              evidence: "trust me bro",
            },
            claimB,
          ],
        },
      });
    case "headDiagnosticMode":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: { ...baseReceipt, mode: "diagnostic" },
      });
    case "headOverTcbBudget":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          tcbLoc: baseReceipt.deBruijnBudgetLoc + 1,
        },
      });
    case "headTheoremCountMismatch":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: { ...baseReceipt, theoremCount: 9 },
      });
    case "missingBaseReceipt":
      return V.compareStatementImmutability({
        baseReceipt: [],
        headReceipt: baseReceipt,
      });
    case "missingHeadModule":
      return V.compareStatementImmutability({
        baseReceipt: [
          baseReceipt,
          { ...baseReceipt, moduleName: `${mod}.Second` },
        ],
        headReceipt: [baseReceipt],
      });
    case "unmatchedModuleName":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: { ...baseReceipt, moduleName: `${mod}.Other` },
      });
    case "asymmetricStatements":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: baseReceipt,
        baseStatements: [
          {
            name: "thm_a",
            statementHash: stmt0,
            statement: "True",
            allowedAxioms: ["propext"],
          },
        ],
      });
    case "tamperedReportDigest": {
      const rep = makeStatementReport({
        moduleName: mod,
        specHash: baseSpec,
        toolchain,
        theorems: [
          {
            name: "thm_a",
            rawType: "C(True,[])",
            elaboratedType: "True",
            axioms: ["propext"],
          },
          {
            name: "thm_b",
            rawType: "C(True,[])",
            elaboratedType: "True",
            axioms: [],
          },
        ],
      });
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: baseReceipt,
        baseStatements: rep,
        headStatements: {
          ...rep,
          reportDigest: C.sha256Digest("tampered-report"),
        },
      });
    }
    case "tamperedStatementHash": {
      const rep = makeStatementReport({
        moduleName: mod,
        specHash: baseSpec,
        toolchain,
        theorems: [
          {
            name: "thm_a",
            rawType: "C(True,[])",
            elaboratedType: "True",
            axioms: ["propext"],
          },
          {
            name: "thm_b",
            rawType: "C(True,[])",
            elaboratedType: "True",
            axioms: [],
          },
        ],
      });
      const badThms = Arr.map(rep.theorems, (t, idx) =>
        idx === 0 ? { ...t, statementHash: C.sha256Digest("forged-stmt") } : t
      );
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: baseReceipt,
        baseStatements: rep,
        headStatements: {
          ...rep,
          theorems: badThms,
          reportDigest: V.computeStatementReportDigest({
            moduleName: rep.moduleName,
            specHash: rep.specHash,
            toolchain: rep.toolchain,
            theorems: badThms,
            closure: rep.closure,
          }),
        },
      });
    }
    case "duplicateJsonKeyBase": {
      const raw = `{"moduleName":"${mod}","moduleName":"${mod}"}`;
      return V.compareReceiptJsonPair({
        baseReceiptJson: raw,
        headReceiptJson: C.canonicalJson(baseReceipt),
      });
    }
    case "duplicateJsonKeyHead": {
      const raw = `{"moduleName":"${mod}","\\u006doduleName":"${mod}"}`;
      return V.compareReceiptJsonPair({
        baseReceiptJson: C.canonicalJson(baseReceipt),
        headReceiptJson: raw,
      });
    }
    case "corruptJsonInput":
      return V.evaluateStatementImmutabilityJson("{corrupt json");
    case "pinnedClosureMissingActual":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: baseReceipt,
        pinned: { closureDigest: closure0 },
      });
    case "pinnedClosureMismatch":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: baseReceipt,
        pinned: { closureDigest: closure0 },
        actualDigests: { closureDigest: C.sha256Digest("other-closure") },
      });
    case "pinnedPatchMissingActual":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: baseReceipt,
        pinned: { patchDigest: patch0 },
      });
    case "pinnedPatchMismatch":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: baseReceipt,
        pinned: { patchDigest: patch0 },
        actualDigests: { patchDigest: C.sha256Digest("other-patch") },
      });
    case "pinnedBaseReceiptMismatch":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: baseReceipt,
        pinned: { baseReceiptDigest: C.sha256Digest("wrong-base") },
      });
    case "pinnedHeadReceiptMismatch":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: baseReceipt,
        pinned: { headReceiptDigest: C.sha256Digest("wrong-head") },
      });
    case "pinnedToolchainMismatch":
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: baseReceipt,
        pinned: { toolchain: "leanprover/lean4:v4.99.0" },
      });
    case "tamperedTheoremCountWithExpectedAxiom": {
      const tampered: C.VerificationReceipt = {
        ...baseReceipt,
        theoremCount: 3,
        claims: [
          ...baseReceipt.claims,
          {
            name: "CustomExpectedAxiom",
            status: "assumed",
            evidence: "expected axiom",
          },
        ],
      };
      return V.compareStatementImmutability({
        baseReceipt: tampered,
        headReceipt: tampered,
      });
    }
    case "addedClaimMissingFromReport": {
      const thms = [
        {
          name: "thm_a",
          rawType: "F(C(Nat,[]),C(Eq,[]))",
          elaboratedType: "forall n : Nat, n = n",
          axioms: ["propext"],
        },
        {
          name: "thm_b",
          rawType: "C(True,[])",
          elaboratedType: "True",
          axioms: [],
        },
      ];
      const baseNoStmt: C.VerificationReceipt = {
        ...baseReceipt,
        claims: [
          {
            name: "thm_a",
            status: "proven",
            evidence: makeEvidence({ axioms: ["propext"] }),
          },
          {
            name: "thm_b",
            status: "proven",
            evidence: makeEvidence({ axioms: [] }),
          },
        ],
      };
      return V.compareStatementImmutability({
        baseReceipt: baseNoStmt,
        headReceipt: {
          ...baseNoStmt,
          specHash: headSpec,
          theoremCount: 3,
          claims: [
            ...baseNoStmt.claims,
            {
              name: "thm_c",
              status: "proven",
              evidence: makeEvidence({ axioms: [] }),
            },
          ],
        },
        baseStatements: makeStatementReport({
          moduleName: mod,
          specHash: baseSpec,
          toolchain,
          theorems: thms,
        }),
        headStatements: makeStatementReport({
          moduleName: mod,
          specHash: headSpec,
          toolchain,
          theorems: thms,
        }),
      });
    }
    case "addedClaimAxiomMismatchReport": {
      const baseThms = [
        {
          name: "thm_a",
          rawType: "F(C(Nat,[]),C(Eq,[]))",
          elaboratedType: "forall n : Nat, n = n",
          axioms: ["propext"],
        },
        {
          name: "thm_b",
          rawType: "C(True,[])",
          elaboratedType: "True",
          axioms: [],
        },
      ];
      const baseNoStmt: C.VerificationReceipt = {
        ...baseReceipt,
        claims: [
          {
            name: "thm_a",
            status: "proven",
            evidence: makeEvidence({ axioms: ["propext"] }),
          },
          {
            name: "thm_b",
            status: "proven",
            evidence: makeEvidence({ axioms: [] }),
          },
        ],
      };
      return V.compareStatementImmutability({
        baseReceipt: baseNoStmt,
        headReceipt: {
          ...baseNoStmt,
          specHash: headSpec,
          theoremCount: 3,
          claims: [
            ...baseNoStmt.claims,
            {
              name: "thm_c",
              status: "proven",
              evidence: makeEvidence({ axioms: [] }),
            },
          ],
        },
        baseStatements: makeStatementReport({
          moduleName: mod,
          specHash: baseSpec,
          toolchain,
          theorems: baseThms,
        }),
        headStatements: makeStatementReport({
          moduleName: mod,
          specHash: headSpec,
          toolchain,
          theorems: [
            ...baseThms,
            {
              name: "thm_c",
              rawType: "C(True,[])",
              elaboratedType: "True",
              axioms: ["propext"],
            },
          ],
        }),
      });
    }
    case "addedClaimStmtHashMismatchReport": {
      const baseThms = [
        {
          name: "thm_a",
          rawType: "F(C(Nat,[]),C(Eq,[]))",
          elaboratedType: "forall n : Nat, n = n",
          axioms: ["propext"],
        },
        {
          name: "thm_b",
          rawType: "C(True,[])",
          elaboratedType: "True",
          axioms: [],
        },
      ];
      const baseNoStmt: C.VerificationReceipt = {
        ...baseReceipt,
        claims: [
          {
            name: "thm_a",
            status: "proven",
            evidence: makeEvidence({ axioms: ["propext"] }),
          },
          {
            name: "thm_b",
            status: "proven",
            evidence: makeEvidence({ axioms: [] }),
          },
        ],
      };
      return V.compareStatementImmutability({
        baseReceipt: baseNoStmt,
        headReceipt: {
          ...baseNoStmt,
          specHash: headSpec,
          theoremCount: 3,
          claims: [
            ...baseNoStmt.claims,
            {
              name: "thm_c",
              status: "proven",
              evidence: makeEvidence({
                axioms: [],
                stmtHash: C.sha256Digest("mismatched-added-stmt"),
              }),
            },
          ],
        },
        baseStatements: makeStatementReport({
          moduleName: mod,
          specHash: baseSpec,
          toolchain,
          theorems: baseThms,
        }),
        headStatements: makeStatementReport({
          moduleName: mod,
          specHash: headSpec,
          toolchain,
          theorems: [
            ...baseThms,
            {
              name: "thm_c",
              rawType: "C(True,[])",
              elaboratedType: "True",
              axioms: [],
            },
          ],
        }),
      });
    }
    case "addedClaimNonStandardAxiomInReport": {
      const baseThms = [
        {
          name: "thm_a",
          rawType: "F(C(Nat,[]),C(Eq,[]))",
          elaboratedType: "forall n : Nat, n = n",
          axioms: ["propext"],
        },
        {
          name: "thm_b",
          rawType: "C(True,[])",
          elaboratedType: "True",
          axioms: [],
        },
      ];
      const baseNoStmt: C.VerificationReceipt = {
        ...baseReceipt,
        claims: [
          {
            name: "thm_a",
            status: "proven",
            evidence: makeEvidence({ axioms: ["propext"] }),
          },
          {
            name: "thm_b",
            status: "proven",
            evidence: makeEvidence({ axioms: [] }),
          },
        ],
      };
      return V.compareStatementImmutability({
        baseReceipt: baseNoStmt,
        headReceipt: {
          ...baseNoStmt,
          specHash: headSpec,
          theoremCount: 3,
          claims: [
            ...baseNoStmt.claims,
            {
              name: "thm_c",
              status: "proven",
              evidence: makeEvidence({ axioms: ["propext"] }),
            },
          ],
        },
        baseStatements: makeStatementReport({
          moduleName: mod,
          specHash: baseSpec,
          toolchain,
          theorems: baseThms,
        }),
        headStatements: makeStatementReport({
          moduleName: mod,
          specHash: headSpec,
          toolchain,
          theorems: [
            ...baseThms,
            {
              name: "thm_c",
              rawType: "C(True,[])",
              elaboratedType: "True",
              axioms: ["propext", "HiddenCustomAxiom"],
            },
          ],
        }),
      });
    }
    case "addedClaimMissingFromSignatures": {
      const sigs: ReadonlyArray<C.TheoremSignature> = [
        {
          name: "thm_a",
          statementHash: stmt0,
          statement: "forall n : Nat, n = n",
          allowedAxioms: ["propext"],
        },
        {
          name: "thm_b",
          statementHash: stmt1,
          statement: "True",
          allowedAxioms: [],
        },
      ];
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          specHash: headSpec,
          theoremCount: 3,
          claims: [
            ...baseReceipt.claims,
            {
              name: "thm_c",
              status: "proven",
              evidence: makeEvidence({
                axioms: [],
                stmtHash: C.sha256Digest("stmt-c"),
              }),
            },
          ],
        },
        baseStatements: sigs,
        headStatements: sigs,
      });
    }
    case "addedClaimInconsistentSignature": {
      const baseSigs: ReadonlyArray<C.TheoremSignature> = [
        {
          name: "thm_a",
          statementHash: stmt0,
          statement: "forall n : Nat, n = n",
          allowedAxioms: ["propext"],
        },
        {
          name: "thm_b",
          statementHash: stmt1,
          statement: "True",
          allowedAxioms: [],
        },
      ];
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: {
          ...baseReceipt,
          specHash: headSpec,
          theoremCount: 3,
          claims: [
            ...baseReceipt.claims,
            {
              name: "thm_c",
              status: "proven",
              evidence: makeEvidence({
                axioms: ["propext"],
                stmtHash: C.sha256Digest("stmt-c"),
              }),
            },
          ],
        },
        baseStatements: baseSigs,
        headStatements: [
          ...baseSigs,
          {
            name: "thm_c",
            statementHash: C.sha256Digest("stmt-c"),
            statement: "True",
            allowedAxioms: [],
          },
        ],
      });
    }
    case "preservedClaimAxiomMismatchReport": {
      const baseNoStmt: C.VerificationReceipt = {
        ...baseReceipt,
        claims: [
          {
            name: "thm_a",
            status: "proven",
            evidence: makeEvidence({ axioms: ["propext"] }),
          },
          {
            name: "thm_b",
            status: "proven",
            evidence: makeEvidence({ axioms: [] }),
          },
        ],
      };
      return V.compareStatementImmutability({
        baseReceipt: baseNoStmt,
        headReceipt: { ...baseNoStmt, specHash: headSpec },
        baseStatements: makeStatementReport({
          moduleName: mod,
          specHash: baseSpec,
          toolchain,
          theorems: [
            {
              name: "thm_a",
              rawType: "F(C(Nat,[]),C(Eq,[]))",
              elaboratedType: "forall n : Nat, n = n",
              axioms: ["propext"],
            },
            {
              name: "thm_b",
              rawType: "C(True,[])",
              elaboratedType: "True",
              axioms: [],
            },
          ],
        }),
        headStatements: makeStatementReport({
          moduleName: mod,
          specHash: headSpec,
          toolchain,
          theorems: [
            {
              name: "thm_a",
              rawType: "F(C(Nat,[]),C(Eq,[]))",
              elaboratedType: "forall n : Nat, n = n",
              axioms: ["propext", "Quot.sound"],
            },
            {
              name: "thm_b",
              rawType: "C(True,[])",
              elaboratedType: "True",
              axioms: [],
            },
          ],
        }),
      });
    }
    case "preservedClaimAxiomMismatchSignature": {
      const sigs: ReadonlyArray<C.TheoremSignature> = [
        {
          name: "thm_a",
          statementHash: stmt0,
          statement: "forall n : Nat, n = n",
          allowedAxioms: [],
        },
        {
          name: "thm_b",
          statementHash: stmt1,
          statement: "True",
          allowedAxioms: [],
        },
      ];
      return V.compareStatementImmutability({
        baseReceipt,
        headReceipt: baseReceipt,
        baseStatements: sigs,
        headStatements: sigs,
      });
    }
    case "additiveModuleMissingReport": {
      const baseNoStmt: C.VerificationReceipt = {
        ...baseReceipt,
        claims: [
          {
            name: "thm_a",
            status: "proven",
            evidence: makeEvidence({ axioms: ["propext"] }),
          },
          {
            name: "thm_b",
            status: "proven",
            evidence: makeEvidence({ axioms: [] }),
          },
        ],
      };
      const baseRep = makeStatementReport({
        moduleName: mod,
        specHash: baseSpec,
        toolchain,
        theorems: [
          {
            name: "thm_a",
            rawType: "F(C(Nat,[]),C(Eq,[]))",
            elaboratedType: "forall n : Nat, n = n",
            axioms: ["propext"],
          },
          {
            name: "thm_b",
            rawType: "C(True,[])",
            elaboratedType: "True",
            axioms: [],
          },
        ],
      });
      return V.compareStatementImmutability({
        baseReceipt: [baseNoStmt],
        headReceipt: [
          baseNoStmt,
          {
            ...baseNoStmt,
            moduleName: `${mod}.Extra`,
            theoremCount: 1,
            claims: [
              {
                name: "thm_extra",
                status: "proven",
                evidence: makeEvidence({ axioms: [] }),
              },
            ],
            vacuity: [
              {
                name: "thm_extra",
                hypothesisCount: 0,
                status: "unconditioned",
              },
            ],
          },
        ],
        baseStatements: [baseRep],
        headStatements: [baseRep],
      });
    }
    case "additiveVerifiedTheoremWithStatementText": {
      const baseThms = [
        {
          name: "thm_a",
          rawType: "F(C(Nat,[]),C(Eq,[]))",
          elaboratedType: "forall n : Nat, n = n",
          axioms: ["propext"],
        },
        {
          name: "thm_b",
          rawType: "C(True,[])",
          elaboratedType: "True",
          axioms: [],
        },
      ];
      const addedThm = {
        name: "thm_c",
        rawType: "C(True,[])",
        elaboratedType: "True",
        axioms: ["propext"],
      };
      const baseTextReceipt: C.VerificationReceipt = {
        ...baseReceipt,
        claims: [
          {
            name: "thm_a",
            status: "proven",
            evidence: makeEvidence({
              axioms: ["propext"],
              statementText: "forall n : Nat, n = n",
            }),
          },
          {
            name: "thm_b",
            status: "proven",
            evidence: makeEvidence({
              axioms: [],
              statementText: "True",
            }),
          },
        ],
      };
      return V.compareStatementImmutability({
        baseReceipt: baseTextReceipt,
        headReceipt: {
          ...baseTextReceipt,
          specHash: headSpec,
          theoremCount: 3,
          claims: [
            ...baseTextReceipt.claims,
            {
              name: "thm_c",
              status: "proven",
              evidence: makeEvidence({
                axioms: ["propext"],
                statementText: "True",
              }),
            },
          ],
        },
        baseStatements: makeStatementReport({
          moduleName: mod,
          specHash: baseSpec,
          toolchain,
          theorems: baseThms,
        }),
        headStatements: makeStatementReport({
          moduleName: mod,
          specHash: headSpec,
          toolchain,
          theorems: [...baseThms, addedThm],
        }),
      });
    }
    case "addedClaimStmtTextMismatchReport": {
      const baseThms = [
        {
          name: "thm_a",
          rawType: "F(C(Nat,[]),C(Eq,[]))",
          elaboratedType: "forall n : Nat, n = n",
          axioms: ["propext"],
        },
        {
          name: "thm_b",
          rawType: "C(True,[])",
          elaboratedType: "True",
          axioms: [],
        },
      ];
      const baseNoStmt: C.VerificationReceipt = {
        ...baseReceipt,
        claims: [
          {
            name: "thm_a",
            status: "proven",
            evidence: makeEvidence({ axioms: ["propext"] }),
          },
          {
            name: "thm_b",
            status: "proven",
            evidence: makeEvidence({ axioms: [] }),
          },
        ],
      };
      return V.compareStatementImmutability({
        baseReceipt: baseNoStmt,
        headReceipt: {
          ...baseNoStmt,
          specHash: headSpec,
          theoremCount: 3,
          claims: [
            ...baseNoStmt.claims,
            {
              name: "thm_c",
              status: "proven",
              evidence: makeEvidence({
                axioms: [],
                statementText: "False",
              }),
            },
          ],
        },
        baseStatements: makeStatementReport({
          moduleName: mod,
          specHash: baseSpec,
          toolchain,
          theorems: baseThms,
        }),
        headStatements: makeStatementReport({
          moduleName: mod,
          specHash: headSpec,
          toolchain,
          theorems: [
            ...baseThms,
            {
              name: "thm_c",
              rawType: "C(True,[])",
              elaboratedType: "True",
              axioms: [],
            },
          ],
        }),
      });
    }
    case "preservedClaimStmtTextMismatchReport": {
      const thms = [
        {
          name: "thm_a",
          rawType: "F(C(Nat,[]),C(Eq,[]))",
          elaboratedType: "forall n : Nat, n = n",
          axioms: ["propext"],
        },
        {
          name: "thm_b",
          rawType: "C(True,[])",
          elaboratedType: "True",
          axioms: [],
        },
      ];
      const badTextReceipt: C.VerificationReceipt = {
        ...baseReceipt,
        claims: [
          {
            name: "thm_a",
            status: "proven",
            evidence: makeEvidence({
              axioms: ["propext"],
              statementText: "True",
            }),
          },
          {
            name: "thm_b",
            status: "proven",
            evidence: makeEvidence({
              axioms: [],
              statementText: "True",
            }),
          },
        ],
      };
      return V.compareStatementImmutability({
        baseReceipt: badTextReceipt,
        headReceipt: { ...badTextReceipt, specHash: headSpec },
        baseStatements: makeStatementReport({
          moduleName: mod,
          specHash: baseSpec,
          toolchain,
          theorems: thms,
        }),
        headStatements: makeStatementReport({
          moduleName: mod,
          specHash: headSpec,
          toolchain,
          theorems: thms,
        }),
      });
    }
  }
};

it.effect(
  "statement-immutability diff gate enforces theorem preservation, axiom monotonicity, and pinned digests fail-closed",
  () =>
    Effect.gen(function* () {
      const seen = new Set<Scenario>();
      const verdict = yield* checkTape({
        seed: 0x1337_5747,
        runs: 1000,
        gen: (t) => ({
          scenario: t.pick(SCENARIOS) ?? "identical",
          id: t.int(1, 50),
        }),
        prop: ({ scenario, id }) =>
          Effect.sync(() => {
            seen.add(scenario);
            const res = runScenario(scenario, id);
            const expectedCode = EXPECTED_FAILURE_CODE[scenario];
            if (expectedCode === undefined) {
              assert.isTrue(
                res.accepted,
                `Expected ${scenario} to pass, got: ${JSON.stringify(res.violations)}`
              );
              assert.strictEqual(res.violations.length, 0);
              if (scenario === "fewerNonStandardAxioms") {
                assert.isAtLeast(res.strengthenedTheorems.length, 1);
              }
              if (
                scenario === "additiveVerifiedTheorem" ||
                scenario === "additiveVerifiedTheoremWithStatements" ||
                scenario === "additiveVerifiedTheoremWithStatementText" ||
                scenario === "additiveVerifiedModule"
              ) {
                assert.isAtLeast(res.addedTheorems.length, 1);
              }
              return;
            }
            assert.isFalse(
              res.accepted,
              `Expected ${scenario} to fail with ${expectedCode}`
            );
            assert.isTrue(
              Arr.some(res.violations, (v) => v.code === expectedCode),
              `Expected violation ${expectedCode} for ${scenario}, got ${JSON.stringify(res.violations)}`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...SCENARIOS]);
    }),
  30_000
);
