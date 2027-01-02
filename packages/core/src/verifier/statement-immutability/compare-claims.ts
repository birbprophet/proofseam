import * as Arr from "effect/Array";
import * as Result from "effect/Result";

import * as C from "../../contract/index.ts";
import type {
  InspectedTheoremStatement,
  StatementInspectReport,
} from "../statement-inspect.ts";
import { isForbiddenKernelAxiom } from "../verdict-axioms.ts";
import { isPublicExpectedAxiomClaim, parseClaimEvidence } from "./evidence.ts";
import { type NormalizedStatements, normalizeOps } from "./normalize.ts";
import {
  reconcileAddedClaim,
  reconcileClaimWithReport,
  reconcileClaimWithSignature,
} from "./reconcile.ts";
import type { StatementImmutabilityFinding } from "./schema.ts";
import {
  NON_VACUITY_RANK,
  SURFACE_STATUS_RANK,
  verdictOps,
} from "./verdict.ts";

const { statementClosureDefinitionFingerprint } = normalizeOps;
const { isStrictSubset, nonStandardAxiomsOf } = verdictOps;

export interface CompareModuleClaimsInput {
  readonly base: C.VerificationReceipt;
  readonly head: C.VerificationReceipt;
  readonly baseClaims: ReadonlyMap<string, C.SurfaceClaim>;
  readonly headClaims: ReadonlyMap<string, C.SurfaceClaim>;
  readonly baseReport: StatementInspectReport | undefined;
  readonly headReport: StatementInspectReport | undefined;
  readonly baseReportThms: ReadonlyMap<string, InspectedTheoremStatement>;
  readonly headReportThms: ReadonlyMap<string, InspectedTheoremStatement>;
  readonly baseStmt: NormalizedStatements;
  readonly headStmt: NormalizedStatements;
  readonly specChanged: boolean;
  readonly allowedStd: ReadonlySet<string>;
  readonly preservedTheorems: Array<string>;
  readonly addedTheorems: Array<string>;
  readonly strengthenedTheorems: Array<string>;
  readonly violations: Array<StatementImmutabilityFinding>;
}

export const compareModuleClaims = (input: CompareModuleClaimsInput): void => {
  const {
    base,
    head,
    baseClaims,
    headClaims,
    baseReport,
    headReport,
    baseReportThms,
    headReportThms,
    baseStmt,
    headStmt,
    specChanged,
    allowedStd,
    preservedTheorems,
    addedTheorems,
    strengthenedTheorems,
    violations,
  } = input;

  for (const [name, baseClaim] of baseClaims) {
    const qualName = `${base.moduleName}::${name}`;
    const headClaim = headClaims.get(name);
    if (headClaim === undefined) {
      violations.push({
        code: "theorem-deleted",
        moduleName: base.moduleName,
        theoremName: name,
        message: `Public theorem/claim deleted: ${name}`,
      });
      continue;
    }
    if (
      headClaim.status === "unverified" ||
      headClaim.status === "inconclusive"
    ) {
      violations.push({
        code: "forbidden-gap",
        moduleName: base.moduleName,
        theoremName: name,
        message: `Head claim ${name} has unverified gap status ${headClaim.status}`,
      });
    }
    if (
      SURFACE_STATUS_RANK[headClaim.status] <
      SURFACE_STATUS_RANK[baseClaim.status]
    ) {
      violations.push({
        code: "status-downgraded",
        moduleName: base.moduleName,
        theoremName: name,
        message: `Claim ${name} status downgraded: ${baseClaim.status} -> ${headClaim.status}`,
      });
    }

    const baseEv = parseClaimEvidence(baseClaim);
    const headEv = parseClaimEvidence(headClaim);
    if (Result.isFailure(baseEv)) {
      violations.push({
        code: "invalid-receipt",
        moduleName: base.moduleName,
        theoremName: name,
        message: `Base ${baseEv.failure}`,
      });
    }
    if (Result.isFailure(headEv)) {
      violations.push({
        code: "forbidden-gap",
        moduleName: base.moduleName,
        theoremName: name,
        message: `Head ${headEv.failure}`,
      });
    }

    if (baseClaim.premises !== undefined) {
      const known = new Set(Arr.map(baseClaim.premises, (p) => p.digest));
      if (headClaim.premises === undefined) {
        violations.push({
          code: "premise-altered",
          moduleName: base.moduleName,
          theoremName: name,
          message: `Head claim ${name} dropped its premise enumeration`,
        });
      }
      for (const premise of headClaim.premises ?? []) {
        if (!known.has(premise.digest)) {
          violations.push({
            code: "premise-altered",
            moduleName: base.moduleName,
            theoremName: name,
            message: `Claim ${name} gained premise ${premise.binder} : ${premise.statement}`,
          });
        }
      }
    }

    let statementVerified = !specChanged;
    let strengthened =
      SURFACE_STATUS_RANK[headClaim.status] >
      SURFACE_STATUS_RANK[baseClaim.status];

    if (Result.isSuccess(baseEv) && Result.isSuccess(headEv)) {
      const bEv = baseEv.success;
      const hEv = headEv.success;
      const baseNonStd = nonStandardAxiomsOf(bEv.axioms, allowedStd);
      const headNonStd = nonStandardAxiomsOf(hEv.axioms, allowedStd);
      for (const ax of headNonStd) {
        if (!baseNonStd.has(ax)) {
          violations.push({
            code: "axiom-added",
            moduleName: base.moduleName,
            theoremName: name,
            message: `Claim ${name} introduced non-standard axiom: ${ax}`,
          });
        }
      }
      if (isStrictSubset(headNonStd, baseNonStd)) strengthened = true;

      if (bEv.statementSignature !== undefined) {
        if (hEv.statementSignature === undefined) {
          violations.push({
            code: "statement-altered",
            moduleName: base.moduleName,
            theoremName: name,
            message: `Head claim ${name} dropped statement signature`,
          });
        } else if (bEv.statementSignature !== hEv.statementSignature) {
          violations.push({
            code: "statement-altered",
            moduleName: base.moduleName,
            theoremName: name,
            message: `Claim ${name} statement signature altered`,
          });
        } else {
          statementVerified = true;
        }
      } else if (hEv.statementSignature !== undefined && specChanged) {
        violations.push({
          code: "statement-altered",
          moduleName: base.moduleName,
          theoremName: name,
          message: `Base claim ${name} lacks statement signature to verify specHash change`,
        });
      }

      if (bEv.closureDigest !== undefined) {
        if (
          hEv.closureDigest === undefined ||
          hEv.closureDigest !== bEv.closureDigest
        ) {
          violations.push({
            code: "closure-altered",
            moduleName: base.moduleName,
            theoremName: name,
            message: `Claim ${name} closure digest altered or dropped`,
          });
        }
      }

      if (
        bEv.nonVacuity !== undefined &&
        hEv.nonVacuity !== undefined &&
        NON_VACUITY_RANK[hEv.nonVacuity] < NON_VACUITY_RANK[bEv.nonVacuity]
      ) {
        violations.push({
          code: "status-downgraded",
          moduleName: base.moduleName,
          theoremName: name,
          message: `Claim ${name} evidence non-vacuity downgraded: ${bEv.nonVacuity} -> ${hEv.nonVacuity}`,
        });
      }
    }

    if (baseReport !== undefined && headReport !== undefined) {
      const bThm = baseReportThms.get(name);
      const hThm = headReportThms.get(name);
      const isAxiomPair =
        isPublicExpectedAxiomClaim(baseClaim) &&
        isPublicExpectedAxiomClaim(headClaim);
      if (isAxiomPair) {
        if (bThm !== undefined || hThm !== undefined) {
          violations.push({
            code: "unmatched-receipt",
            moduleName: base.moduleName,
            theoremName: name,
            message: `Expected axiom claim ${name} unexpectedly appears in statement report`,
          });
        }
      } else if (bThm === undefined || hThm === undefined) {
        violations.push({
          code: bThm === undefined ? "unmatched-receipt" : "theorem-deleted",
          moduleName: base.moduleName,
          theoremName: name,
          message: `Theorem ${name} missing from ${bThm === undefined ? "base" : "head"} statement report`,
        });
      } else {
        for (const ax of bThm.axioms) {
          if (isForbiddenKernelAxiom(ax)) {
            violations.push({
              code: "forbidden-gap",
              moduleName: base.moduleName,
              theoremName: name,
              message: `Base theorem ${name} uses forbidden axiom ${ax}`,
            });
          }
        }
        for (const ax of hThm.axioms) {
          if (isForbiddenKernelAxiom(ax)) {
            violations.push({
              code: "forbidden-gap",
              moduleName: base.moduleName,
              theoremName: name,
              message: `Head theorem ${name} uses forbidden axiom ${ax}`,
            });
          }
        }
        reconcileClaimWithReport({
          side: "base",
          moduleName: base.moduleName,
          claim: baseClaim,
          claimEv: baseEv,
          thm: bThm,
          violations,
        });
        reconcileClaimWithReport({
          side: "head",
          moduleName: head.moduleName,
          claim: headClaim,
          claimEv: headEv,
          thm: hThm,
          violations,
        });
        const sameStmt =
          bThm.statementHash === hThm.statementHash &&
          bThm.rawType === hThm.rawType &&
          bThm.elaboratedType === hThm.elaboratedType &&
          C.canonicalJson([...bThm.levelParams]) ===
            C.canonicalJson([...hThm.levelParams]);
        if (!sameStmt) {
          violations.push({
            code: "statement-altered",
            moduleName: base.moduleName,
            theoremName: name,
            message: `Elaborated statement altered for theorem ${name}`,
          });
        } else {
          const bFp = statementClosureDefinitionFingerprint(baseReport, bThm);
          const hFp = statementClosureDefinitionFingerprint(headReport, hThm);
          if (Result.isFailure(bFp)) {
            violations.push({
              code: "closure-altered",
              moduleName: base.moduleName,
              theoremName: name,
              message: bFp.failure,
            });
          } else if (Result.isFailure(hFp)) {
            violations.push({
              code: "closure-altered",
              moduleName: base.moduleName,
              theoremName: name,
              message: hFp.failure,
            });
          } else if (bFp.success !== hFp.success) {
            violations.push({
              code: "closure-altered",
              moduleName: base.moduleName,
              theoremName: name,
              message: `Referenced statement closure definition altered for theorem ${name}`,
            });
          } else {
            statementVerified = true;
          }
        }
        const bNonStd = nonStandardAxiomsOf(bThm.axioms, allowedStd);
        const hNonStd = nonStandardAxiomsOf(hThm.axioms, allowedStd);
        for (const ax of hNonStd) {
          if (!bNonStd.has(ax)) {
            violations.push({
              code: "axiom-added",
              moduleName: base.moduleName,
              theoremName: name,
              message: `Statement report theorem ${name} introduced non-standard axiom: ${ax}`,
            });
          }
        }
        if (isStrictSubset(hNonStd, bNonStd)) strengthened = true;
      }
    }

    if (baseStmt.kind === "signatures" && headStmt.kind === "signatures") {
      const bSig = baseStmt.byName.get(name);
      const hSig = headStmt.byName.get(name);
      const isAxiomPair =
        isPublicExpectedAxiomClaim(baseClaim) &&
        isPublicExpectedAxiomClaim(headClaim);
      if (isAxiomPair) {
        if (bSig !== undefined || hSig !== undefined) {
          violations.push({
            code: "unmatched-receipt",
            moduleName: base.moduleName,
            theoremName: name,
            message: `Expected axiom claim ${name} unexpectedly appears in theorem signatures`,
          });
        }
      } else if (bSig === undefined || hSig === undefined) {
        violations.push({
          code: bSig === undefined ? "unmatched-receipt" : "theorem-deleted",
          moduleName: base.moduleName,
          theoremName: name,
          message: `Theorem signature missing in ${bSig === undefined ? "base" : "head"} for ${name}`,
        });
      } else {
        if (
          bSig.statementHash !== hSig.statementHash ||
          bSig.statement !== hSig.statement
        ) {
          violations.push({
            code: "statement-altered",
            moduleName: base.moduleName,
            theoremName: name,
            message: `Theorem signature altered for ${name}`,
          });
        } else {
          statementVerified = true;
        }
        reconcileClaimWithSignature({
          side: "base",
          moduleName: base.moduleName,
          claim: baseClaim,
          claimEv: baseEv,
          sig: bSig,
          violations,
        });
        reconcileClaimWithSignature({
          side: "head",
          moduleName: head.moduleName,
          claim: headClaim,
          claimEv: headEv,
          sig: hSig,
          violations,
        });
        const bNonStd = nonStandardAxiomsOf(bSig.allowedAxioms, allowedStd);
        const hNonStd = nonStandardAxiomsOf(hSig.allowedAxioms, allowedStd);
        for (const ax of hNonStd) {
          if (!bNonStd.has(ax)) {
            violations.push({
              code: "axiom-added",
              moduleName: base.moduleName,
              theoremName: name,
              message: `Head signature for ${name} introduced non-standard axiom: ${ax}`,
            });
          }
        }
        if (isStrictSubset(hNonStd, bNonStd)) strengthened = true;
      }
    }

    if (!statementVerified) {
      const reported = Arr.some(
        violations,
        (v) =>
          v.code === "statement-altered" &&
          v.moduleName === base.moduleName &&
          v.theoremName === name
      );
      if (!reported)
        violations.push({
          code: "statement-altered",
          moduleName: base.moduleName,
          theoremName: name,
          message: `specHash changed without verifiable elaborated statement signature for ${name}`,
        });
    }

    (strengthened ? strengthenedTheorems : preservedTheorems).push(qualName);
  }

  for (const [name, headClaim] of headClaims) {
    if (baseClaims.has(name)) continue;
    const qualName = `${head.moduleName}::${name}`;
    if (headClaim.status !== "proven") {
      violations.push({
        code: "forbidden-gap",
        moduleName: head.moduleName,
        theoremName: name,
        message: `Additive theorem ${name} must have status proven, got ${headClaim.status}`,
      });
    }
    const headEv = parseClaimEvidence(headClaim);
    if (Result.isFailure(headEv)) {
      violations.push({
        code: "forbidden-gap",
        moduleName: head.moduleName,
        theoremName: name,
        message: `Additive theorem ${headEv.failure}`,
      });
    } else {
      const addedNonStd = nonStandardAxiomsOf(
        headEv.success.axioms,
        allowedStd
      );
      for (const ax of addedNonStd) {
        violations.push({
          code: "axiom-added",
          moduleName: head.moduleName,
          theoremName: name,
          message: `Additive theorem ${name} introduces non-standard axiom: ${ax}`,
        });
      }
    }
    reconcileAddedClaim({
      moduleName: head.moduleName,
      headClaim,
      headEv,
      baseReportThms,
      headReport,
      headReportThms,
      baseStmt,
      headStmt,
      allowedStd,
      violations,
    });
    addedTheorems.push(qualName);
  }
};
