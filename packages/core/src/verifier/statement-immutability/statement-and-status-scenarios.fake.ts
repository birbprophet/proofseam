import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";

import {
  makeEvidence,
  makeStatementReport,
  type ScenarioContext,
} from "./fixtures.fake.ts";

export const STATEMENT_AND_STATUS_HANDLERS = {
  theoremDeleted: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: {
        ...baseReceipt,
        theoremCount: 1,
        claims: Arr.take(baseReceipt.claims, 1),
      },
    }),
  statementAlteredInEvidence: ({
    baseReceipt,
    claimB,
    headSpec,
  }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
  statementDroppedInHeadEvidence: ({
    baseReceipt,
    claimB,
    headSpec,
  }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
  statementAlteredInReport: ({
    baseReceipt,
    baseSpec,
    headSpec,
    mod,
    toolchain,
  }: ScenarioContext) => {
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
  },
  statementAlteredInSignature: ({
    baseReceipt,
    headSpec,
    stmt0,
    stmt1,
  }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
  closureDefAlteredInReport: ({
    baseReceipt,
    baseSpec,
    headSpec,
    mod,
    toolchain,
  }: ScenarioContext) => {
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
  },
  closureHashAlteredInEvidence: ({
    baseReceipt,
    claimB,
    closure0,
    stmt0,
  }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
  specChangedWithoutStatementEvidence: ({
    baseReceipt,
    headSpec,
  }: ScenarioContext) => {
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
  },
  statusDowngradedAssumed: ({ baseReceipt, claimA, claimB }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: {
        ...baseReceipt,
        claims: [{ ...claimA, status: "assumed" }, claimB],
      },
    }),
  statusDowngradedUnverified: ({
    baseReceipt,
    claimA,
    claimB,
  }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: {
        ...baseReceipt,
        claims: [{ ...claimA, status: "unverified" }, claimB],
      },
    }),
  statusDowngradedInconclusive: ({
    baseReceipt,
    claimA,
    claimB,
  }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: {
        ...baseReceipt,
        claims: [{ ...claimA, status: "inconclusive" }, claimB],
      },
    }),
  backendDowngraded: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt: { ...baseReceipt, backend: "independent-kernel" },
      headReceipt: baseReceipt,
    }),
  rungDowngraded: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt: { ...baseReceipt, rung: "Kernel-Proven" },
      headReceipt: { ...baseReceipt, rung: "SMT-Bounded" },
    }),
  vacuityDowngraded: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: {
        ...baseReceipt,
        vacuity: [
          { name: "thm_a", hypothesisCount: 1, status: "unwitnessed" },
          { name: "thm_b", hypothesisCount: 0, status: "unconditioned" },
        ],
      },
    }),
  vacuousHeadTheorem: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: {
        ...baseReceipt,
        vacuity: [
          { name: "thm_a", hypothesisCount: 1, status: "vacuous" },
          { name: "thm_b", hypothesisCount: 0, status: "unconditioned" },
        ],
      },
    }),
  axiomAddedExisting: ({ baseReceipt, claimB, stmt0 }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
  axiomAddedNewTheorem: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
  newTheoremNotProven: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
  sorryInEvidence: ({ baseReceipt, claimB, stmt0 }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
  nativeDecideInEvidence: ({ baseReceipt, claimB, stmt0 }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
  forbiddenAxiomInEvidence: ({ baseReceipt, claimB, stmt0 }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
  forbiddenAxiomInPolicy: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: baseReceipt,
      allowedStandardAxioms: ["propext", "sorryAx"],
    }),
  unrecognizedEvidence: ({ baseReceipt, claimB }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
} as const;
