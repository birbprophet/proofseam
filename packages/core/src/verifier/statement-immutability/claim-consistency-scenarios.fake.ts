import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";

import {
  makeEvidence,
  makeStatementReport,
  type ScenarioContext,
} from "./fixtures.fake.ts";

export const CLAIM_CONSISTENCY_HANDLERS = {
  addedClaimMissingFromReport: ({
    baseReceipt,
    baseSpec,
    headSpec,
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
  },
  addedClaimAxiomMismatchReport: ({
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
  },
  addedClaimStmtHashMismatchReport: ({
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
  },
  addedClaimStmtTextMismatchReport: ({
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
  },
  addedClaimNonStandardAxiomInReport: ({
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
  },
  addedClaimMissingFromSignatures: ({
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
  },
  addedClaimInconsistentSignature: ({
    baseReceipt,
    headSpec,
    stmt0,
    stmt1,
  }: ScenarioContext) => {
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
  },
  preservedClaimAxiomMismatchReport: ({
    baseReceipt,
    baseSpec,
    headSpec,
    mod,
    toolchain,
  }: ScenarioContext) => {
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
  },
  preservedClaimStmtTextMismatchReport: ({
    baseReceipt,
    baseSpec,
    headSpec,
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
  },
  preservedClaimAxiomMismatchSignature: ({
    baseReceipt,
    stmt0,
    stmt1,
  }: ScenarioContext) => {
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
  },
  additiveModuleMissingReport: ({
    baseReceipt,
    baseSpec,
    mod,
    toolchain,
  }: ScenarioContext) => {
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
  },
} as const;
