import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";

import { makeStatementReport, type ScenarioContext } from "./fixtures.fake.ts";

export const RECEIPT_AND_PIN_HANDLERS = {
  headDiagnosticMode: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: { ...baseReceipt, mode: "diagnostic" },
    }),
  headOverTcbBudget: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: {
        ...baseReceipt,
        tcbLoc: baseReceipt.deBruijnBudgetLoc + 1,
      },
    }),
  headTheoremCountMismatch: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: { ...baseReceipt, theoremCount: 9 },
    }),
  tamperedTheoremCountWithExpectedAxiom: ({ baseReceipt }: ScenarioContext) => {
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
  },
  missingBaseReceipt: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt: [],
      headReceipt: baseReceipt,
    }),
  missingHeadModule: ({ baseReceipt, mod }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt: [
        baseReceipt,
        { ...baseReceipt, moduleName: `${mod}.Second` },
      ],
      headReceipt: [baseReceipt],
    }),
  unmatchedModuleName: ({ baseReceipt, mod }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: { ...baseReceipt, moduleName: `${mod}.Other` },
    }),
  asymmetricStatements: ({ baseReceipt, stmt0 }: ScenarioContext) =>
    V.compareStatementImmutability({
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
    }),
  tamperedReportDigest: ({
    baseReceipt,
    baseSpec,
    mod,
    toolchain,
  }: ScenarioContext) => {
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
  },
  tamperedStatementHash: ({
    baseReceipt,
    baseSpec,
    mod,
    toolchain,
  }: ScenarioContext) => {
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
  },
  duplicateJsonKeyBase: ({ baseReceipt, mod }: ScenarioContext) => {
    const raw = `{"moduleName":"${mod}","moduleName":"${mod}"}`;
    return V.compareReceiptJsonPair({
      baseReceiptJson: raw,
      headReceiptJson: C.canonicalJson(baseReceipt),
    });
  },
  duplicateJsonKeyHead: ({ baseReceipt, mod }: ScenarioContext) => {
    const raw = `{"moduleName":"${mod}","\\u006doduleName":"${mod}"}`;
    return V.compareReceiptJsonPair({
      baseReceiptJson: C.canonicalJson(baseReceipt),
      headReceiptJson: raw,
    });
  },
  corruptJsonInput: () => V.evaluateStatementImmutabilityJson("{corrupt json"),
  pinnedClosureMissingActual: ({ baseReceipt, closure0 }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: baseReceipt,
      pinned: { closureDigest: closure0 },
    }),
  pinnedClosureMismatch: ({ baseReceipt, closure0 }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: baseReceipt,
      pinned: { closureDigest: closure0 },
      actualDigests: { closureDigest: C.sha256Digest("other-closure") },
    }),
  pinnedPatchMissingActual: ({ baseReceipt, patch0 }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: baseReceipt,
      pinned: { patchDigest: patch0 },
    }),
  pinnedPatchMismatch: ({ baseReceipt, patch0 }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: baseReceipt,
      pinned: { patchDigest: patch0 },
      actualDigests: { patchDigest: C.sha256Digest("other-patch") },
    }),
  pinnedBaseReceiptMismatch: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: baseReceipt,
      pinned: { baseReceiptDigest: C.sha256Digest("wrong-base") },
    }),
  pinnedHeadReceiptMismatch: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: baseReceipt,
      pinned: { headReceiptDigest: C.sha256Digest("wrong-head") },
    }),
  pinnedToolchainMismatch: ({ baseReceipt }: ScenarioContext) =>
    V.compareStatementImmutability({
      baseReceipt,
      headReceipt: baseReceipt,
      pinned: { toolchain: "leanprover/lean4:v4.99.0" },
    }),
} as const;
