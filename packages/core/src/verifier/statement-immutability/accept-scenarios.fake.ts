import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";

import {
  makeEvidence,
  makeStatementReport,
  type ScenarioContext,
} from "./fixtures.fake.ts";

export const ACCEPT_SCENARIO_HANDLERS = {
  identical: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: baseReceipt,
    }),
  unchangedWithPublicExpectedAxiom: ({ baseReceipt }: ScenarioContext) => {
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
  },
  unchangedWithPublicExpectedAxiomAndStatements: ({
    baseReceipt,
    baseSpec,
    mod,
    toolchain,
  }: ScenarioContext) => {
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
  },
  proofRefactorWithStatements: ({
    baseReceipt,
    baseSpec,
    headSpec,
    mod,
    toolchain,
  }: ScenarioContext) => {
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
  },
  proofRefactorWithEvidenceHash: ({
    baseReceipt,
    headSpec,
  }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: { ...baseReceipt, specHash: headSpec },
    }),
  proofRefactorWithSignatures: ({
    baseReceipt,
    headSpec,
    stmt0,
    stmt1,
  }: ScenarioContext) => {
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
  },
  additiveVerifiedTheorem: ({ baseReceipt, headSpec }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
  additiveVerifiedTheoremWithStatements: ({
    baseReceipt,
    baseSpec,
    headSpec,
    mod,
    toolchain,
  }: ScenarioContext) => {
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
  },
  additiveVerifiedTheoremWithStatementText: ({
    baseReceipt,
    baseSpec,
    headSpec,
    mod,
    toolchain,
  }: ScenarioContext) => {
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
  },
  additiveVerifiedModule: ({ baseReceipt, mod }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
  fewerNonStandardAxioms: ({
    baseReceipt,
    headSpec,
    stmt0,
    stmt1,
  }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
  backendUpgrade: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: { ...baseReceipt, backend: "independent-kernel" },
    }),
  rungUpgrade: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt: { ...baseReceipt, rung: "SMT-Bounded" },
      headReceipt: { ...baseReceipt, rung: "Kernel-Proven" },
    }),
  vacuityUpgrade: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt: {
        ...baseReceipt,
        vacuity: [
          { name: "thm_a", hypothesisCount: 1, status: "unwitnessed" },
          { name: "thm_b", hypothesisCount: 0, status: "unconditioned" },
        ],
      },
      headReceipt: baseReceipt,
    }),
  validPinnedDigests: ({
    baseReceipt,
    baseSpec,
    closure0,
    headSpec,
    patch0,
    toolchain,
  }: ScenarioContext) => {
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
  },
} as const;
