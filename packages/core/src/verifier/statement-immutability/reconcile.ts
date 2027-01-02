import * as Result from "effect/Result";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import type {
  InspectedTheoremStatement,
  StatementInspectReport,
} from "../statement-inspect.ts";
import { isForbiddenKernelAxiom } from "../verdict-axioms.ts";
import {
  type ParsedClaimEvidence,
  textStatementSignature,
} from "./evidence.ts";
import { type NormalizedStatements, normalizeOps } from "./normalize.ts";
import type { StatementImmutabilityFinding } from "./schema.ts";
import { sortUniqueStrings, verdictOps } from "./verdict.ts";

const { statementClosureDefinitionFingerprint } = normalizeOps;
const { nonStandardAxiomsOf } = verdictOps;

export const reconcileClaimWithReport = (input: {
  readonly side: "base" | "head";
  readonly moduleName: string;
  readonly claim: C.SurfaceClaim;
  readonly claimEv: Result.Result<ParsedClaimEvidence, string>;
  readonly thm: InspectedTheoremStatement;
  readonly violations: Array<StatementImmutabilityFinding>;
}): void => {
  if (Result.isFailure(input.claimEv)) return;
  const ev = input.claimEv.success;
  const evAxioms = sortUniqueStrings(ev.axioms);
  const repAxioms = sortUniqueStrings(input.thm.axioms);
  if (C.canonicalJson(evAxioms) !== C.canonicalJson(repAxioms)) {
    input.violations.push({
      code: "unmatched-receipt",
      moduleName: input.moduleName,
      theoremName: input.claim.name,
      message: `${input.side} receipt axioms for ${input.claim.name} do not match statement report`,
    });
  }
  if (ev.statementSignature !== undefined) {
    if (Str.startsWith("hash:")(ev.statementSignature)) {
      if (ev.statementSignature !== `hash:${input.thm.statementHash}`) {
        input.violations.push({
          code: "unmatched-receipt",
          moduleName: input.moduleName,
          theoremName: input.claim.name,
          message: `${input.side} receipt statement hash for ${input.claim.name} does not match statement report`,
        });
      }
    } else if (
      !Str.startsWith("text:")(ev.statementSignature) ||
      ev.statementSignature !== textStatementSignature(input.thm.elaboratedType)
    ) {
      input.violations.push({
        code: "unmatched-receipt",
        moduleName: input.moduleName,
        theoremName: input.claim.name,
        message: `${input.side} receipt statement text for ${input.claim.name} does not match statement report`,
      });
    }
  }
  if (
    ev.closureDigest !== undefined &&
    ev.closureDigest !== input.thm.transitiveClosureHash
  ) {
    input.violations.push({
      code: "unmatched-receipt",
      moduleName: input.moduleName,
      theoremName: input.claim.name,
      message: `${input.side} receipt closure digest for ${input.claim.name} does not match statement report`,
    });
  }
};

export const reconcileClaimWithSignature = (input: {
  readonly side: "base" | "head";
  readonly moduleName: string;
  readonly claim: C.SurfaceClaim;
  readonly claimEv: Result.Result<ParsedClaimEvidence, string>;
  readonly sig: C.TheoremSignature;
  readonly violations: Array<StatementImmutabilityFinding>;
}): void => {
  for (const ax of input.sig.allowedAxioms) {
    if (isForbiddenKernelAxiom(ax)) {
      input.violations.push({
        code: "forbidden-gap",
        moduleName: input.moduleName,
        theoremName: input.claim.name,
        message: `${input.side} signature for ${input.claim.name} references forbidden axiom ${ax}`,
      });
    }
  }
  if (Result.isFailure(input.claimEv)) return;
  const ev = input.claimEv.success;
  const sigAllowed = new Set<string>(input.sig.allowedAxioms);
  for (const ax of ev.axioms) {
    if (!sigAllowed.has(ax)) {
      input.violations.push({
        code: "unmatched-receipt",
        moduleName: input.moduleName,
        theoremName: input.claim.name,
        message: `${input.side} receipt axiom ${ax} for ${input.claim.name} is not permitted by theorem signature`,
      });
    }
  }
  if (ev.statementSignature !== undefined) {
    if (Str.startsWith("hash:")(ev.statementSignature)) {
      if (ev.statementSignature !== `hash:${input.sig.statementHash}`) {
        input.violations.push({
          code: "unmatched-receipt",
          moduleName: input.moduleName,
          theoremName: input.claim.name,
          message: `${input.side} receipt statement hash for ${input.claim.name} does not match theorem signature`,
        });
      }
    } else if (
      !Str.startsWith("text:")(ev.statementSignature) ||
      ev.statementSignature !== textStatementSignature(input.sig.statement)
    ) {
      input.violations.push({
        code: "unmatched-receipt",
        moduleName: input.moduleName,
        theoremName: input.claim.name,
        message: `${input.side} receipt statement text for ${input.claim.name} does not match theorem signature`,
      });
    }
  }
};

export const reconcileAddedClaim = (input: {
  readonly moduleName: string;
  readonly headClaim: C.SurfaceClaim;
  readonly headEv: Result.Result<ParsedClaimEvidence, string>;
  readonly baseReportThms: ReadonlyMap<string, InspectedTheoremStatement>;
  readonly headReport: StatementInspectReport | undefined;
  readonly headReportThms: ReadonlyMap<string, InspectedTheoremStatement>;
  readonly baseStmt: NormalizedStatements;
  readonly headStmt: NormalizedStatements;
  readonly allowedStd: ReadonlySet<string>;
  readonly violations: Array<StatementImmutabilityFinding>;
}): void => {
  const name = input.headClaim.name;
  if (input.headReport !== undefined) {
    if (input.baseReportThms.has(name)) {
      input.violations.push({
        code: "unmatched-receipt",
        moduleName: input.moduleName,
        theoremName: name,
        message: `Added theorem ${name} unexpectedly present in base statement report`,
      });
    }
    const hThm = input.headReportThms.get(name);
    if (hThm === undefined) {
      input.violations.push({
        code: "unmatched-receipt",
        moduleName: input.moduleName,
        theoremName: name,
        message: `Added theorem ${name} missing from head statement report`,
      });
    } else {
      for (const ax of hThm.axioms) {
        if (isForbiddenKernelAxiom(ax)) {
          input.violations.push({
            code: "forbidden-gap",
            moduleName: input.moduleName,
            theoremName: name,
            message: `Added theorem ${name} statement report uses forbidden axiom ${ax}`,
          });
        }
      }
      for (const ax of nonStandardAxiomsOf(hThm.axioms, input.allowedStd)) {
        input.violations.push({
          code: "axiom-added",
          moduleName: input.moduleName,
          theoremName: name,
          message: `Added theorem ${name} statement report introduces non-standard axiom: ${ax}`,
        });
      }
      const hFp = statementClosureDefinitionFingerprint(input.headReport, hThm);
      if (Result.isFailure(hFp)) {
        input.violations.push({
          code: "closure-altered",
          moduleName: input.moduleName,
          theoremName: name,
          message: hFp.failure,
        });
      }
      reconcileClaimWithReport({
        side: "head",
        moduleName: input.moduleName,
        claim: input.headClaim,
        claimEv: input.headEv,
        thm: hThm,
        violations: input.violations,
      });
    }
  }
  if (
    input.baseStmt.kind === "signatures" &&
    input.headStmt.kind === "signatures"
  ) {
    if (input.baseStmt.byName.has(name)) {
      input.violations.push({
        code: "unmatched-receipt",
        moduleName: input.moduleName,
        theoremName: name,
        message: `Added theorem ${name} unexpectedly present in base theorem signatures`,
      });
    }
    const hSig = input.headStmt.byName.get(name);
    if (hSig === undefined) {
      input.violations.push({
        code: "unmatched-receipt",
        moduleName: input.moduleName,
        theoremName: name,
        message: `Added theorem ${name} missing from head theorem signatures`,
      });
    } else {
      for (const ax of nonStandardAxiomsOf(
        hSig.allowedAxioms,
        input.allowedStd
      )) {
        input.violations.push({
          code: "axiom-added",
          moduleName: input.moduleName,
          theoremName: name,
          message: `Added theorem ${name} signature introduces non-standard axiom: ${ax}`,
        });
      }
      reconcileClaimWithSignature({
        side: "head",
        moduleName: input.moduleName,
        claim: input.headClaim,
        claimEv: input.headEv,
        sig: hSig,
        violations: input.violations,
      });
    }
  }
};
