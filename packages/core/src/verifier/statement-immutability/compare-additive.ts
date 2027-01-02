import * as Arr from "effect/Array";
import * as Result from "effect/Result";

import * as C from "../../contract/index.ts";
import type {
  InspectedTheoremStatement,
  StatementInspectReport,
} from "../statement-inspect.ts";
import { NO_REUSE, parseClaimEvidence, reuseRecords } from "./evidence.ts";
import type { NormalizedStatements } from "./normalize.ts";
import { reconcileAddedClaim } from "./reconcile.ts";
import type {
  StatementImmutabilityFinding,
  StatementImmutabilityPin,
} from "./schema.ts";
import { verdictOps } from "./verdict.ts";

const { nonStandardAxiomsOf } = verdictOps;

export interface CompareAdditiveInput {
  readonly baseReceipts: ReadonlyArray<C.VerificationReceipt>;
  readonly headReceipts: ReadonlyArray<C.VerificationReceipt>;
  readonly baseByMod: ReadonlyMap<string, C.VerificationReceipt>;
  readonly headByMod: ReadonlyMap<string, C.VerificationReceipt>;
  readonly baseStmt: NormalizedStatements;
  readonly headStmt: NormalizedStatements;
  readonly pin: StatementImmutabilityPin | undefined;
  readonly allowedStd: ReadonlySet<string>;
  readonly modulesCompared: Array<string>;
  readonly addedTheorems: Array<string>;
  readonly violations: Array<StatementImmutabilityFinding>;
}

export const compareAdditiveModules = (input: CompareAdditiveInput): void => {
  const {
    baseReceipts,
    headReceipts,
    baseByMod,
    headByMod,
    baseStmt,
    headStmt,
    pin,
    allowedStd,
    modulesCompared,
    addedTheorems,
    violations,
  } = input;

  const largestBudget = Arr.reduce(baseReceipts, 0, (n, r) =>
    Math.max(n, r.deBruijnBudgetLoc)
  );
  const baseReused = new Set([
    NO_REUSE,
    ...Arr.flatMap(baseReceipts, reuseRecords),
  ]);
  for (const head of headReceipts) {
    if (baseByMod.has(head.moduleName)) continue;
    modulesCompared.push(head.moduleName);
    if (head.deBruijnBudgetLoc > largestBudget) {
      violations.push({
        code: "budget-raised",
        moduleName: head.moduleName,
        message: `Additive module closure LOC budget ${String(head.deBruijnBudgetLoc)} exceeds the largest base budget ${String(largestBudget)}`,
      });
    }
    const affording = Arr.filter(
      baseReceipts,
      (base) => head.deBruijnBudgetLoc <= base.deBruijnBudgetLoc
    );
    const weakenings = Arr.map(
      affording.length === 0 ? baseReceipts : affording,
      (base) => C.policyWeakenings({ base: base.policy, head: head.policy })
    );
    if (
      weakenings.length > 0 &&
      Arr.every(weakenings, (found) => found.length > 0)
    ) {
      violations.push({
        code: "policy-weakened",
        moduleName: head.moduleName,
        message: `No single base receipt permits the additive module's whole policy:${Arr.join(weakenings[0] ?? [], "; ")}`,
      });
    }
    const reused = reuseRecords(head);
    if (
      reused.length > 1 ||
      !Arr.every(reused, (record) => baseReused.has(record))
    ) {
      violations.push({
        code: "dependency-altered",
        moduleName: head.moduleName,
        message: `Additive module reuses oleans that no base receipt records: ${Arr.join(reused, " and ")}`,
      });
    }
    if (pin?.toolchain !== undefined && head.toolchain !== pin.toolchain) {
      violations.push({
        code: "unmatched-receipt",
        moduleName: head.moduleName,
        message: `Additive module ${head.moduleName} toolchain ${head.toolchain} != pinned ${pin.toolchain}`,
      });
    }
    for (const hv of head.vacuity ?? []) {
      const failReason = C.nonVacuityFailure(hv, "refute-vacuous");
      if (failReason !== undefined) {
        violations.push({
          code: "forbidden-gap",
          moduleName: head.moduleName,
          theoremName: hv.name,
          message: `Additive module vacuity failure for ${hv.name}: ${failReason}`,
        });
      }
    }
    let headReport: StatementInspectReport | undefined;
    if (baseStmt.kind === "reports" && headStmt.kind === "reports") {
      if (baseStmt.byModule.has(head.moduleName)) {
        violations.push({
          code: "unmatched-receipt",
          moduleName: head.moduleName,
          message: `Additive module ${head.moduleName} unexpectedly present in base statement reports`,
        });
      }
      headReport = headStmt.byModule.get(head.moduleName);
      if (headReport === undefined) {
        violations.push({
          code: "unmatched-receipt",
          moduleName: head.moduleName,
          message: `Missing StatementInspectReport for additive module ${head.moduleName}`,
        });
      } else {
        if (headReport.specHash !== head.specHash) {
          violations.push({
            code: "unmatched-receipt",
            moduleName: head.moduleName,
            message: `Head statement report specHash ${headReport.specHash} != receipt ${head.specHash}`,
          });
        }
        if (headReport.toolchain !== head.toolchain) {
          violations.push({
            code: "unmatched-receipt",
            moduleName: head.moduleName,
            message: `Statement report toolchain does not match receipt for ${head.moduleName}`,
          });
        }
      }
    }
    const headReportThms = new Map(
      Arr.map(headReport?.theorems ?? [], (t) => [t.name, t] as const)
    );
    const emptyBaseReportThms = new Map<string, InspectedTheoremStatement>();
    const headClaimNames = new Set(Arr.map(head.claims, (c) => c.name));
    for (const headClaim of head.claims) {
      const qualName = `${head.moduleName}::${headClaim.name}`;
      if (headClaim.status !== "proven") {
        violations.push({
          code: "forbidden-gap",
          moduleName: head.moduleName,
          theoremName: headClaim.name,
          message: `Additive module claim ${headClaim.name} must be proven, got ${headClaim.status}`,
        });
      }
      const headEv = parseClaimEvidence(headClaim);
      if (Result.isFailure(headEv)) {
        violations.push({
          code: "forbidden-gap",
          moduleName: head.moduleName,
          theoremName: headClaim.name,
          message: `Additive module ${headEv.failure}`,
        });
      } else {
        for (const ax of nonStandardAxiomsOf(
          headEv.success.axioms,
          allowedStd
        )) {
          violations.push({
            code: "axiom-added",
            moduleName: head.moduleName,
            theoremName: headClaim.name,
            message: `Additive module claim ${headClaim.name} introduces non-standard axiom: ${ax}`,
          });
        }
      }
      reconcileAddedClaim({
        moduleName: head.moduleName,
        headClaim,
        headEv,
        baseReportThms: emptyBaseReportThms,
        headReport,
        headReportThms,
        baseStmt,
        headStmt,
        allowedStd,
        violations,
      });
      addedTheorems.push(qualName);
    }
    if (headReport !== undefined) {
      for (const thm of headReport.theorems) {
        if (!headClaimNames.has(thm.name)) {
          violations.push({
            code: "unmatched-receipt",
            moduleName: head.moduleName,
            theoremName: thm.name,
            message: `Additive module statement report theorem ${thm.name} missing from head receipt`,
          });
        }
      }
    }
  }

  if (baseStmt.kind === "reports" && headStmt.kind === "reports") {
    for (const rep of baseStmt.list) {
      if (!baseByMod.has(rep.moduleName)) {
        violations.push({
          code: "unmatched-receipt",
          moduleName: rep.moduleName,
          message: `Base statement report for ${rep.moduleName} has no matching base receipt`,
        });
      }
    }
    for (const rep of headStmt.list) {
      if (!headByMod.has(rep.moduleName)) {
        violations.push({
          code: "unmatched-receipt",
          moduleName: rep.moduleName,
          message: `Head statement report for ${rep.moduleName} has no matching head receipt`,
        });
      }
    }
  }
  if (baseStmt.kind === "signatures" && headStmt.kind === "signatures") {
    const allBaseNames = new Set(
      Arr.flatMap(baseReceipts, (r) => Arr.map(r.claims, (c) => c.name))
    );
    const allHeadNames = new Set(
      Arr.flatMap(headReceipts, (r) => Arr.map(r.claims, (c) => c.name))
    );
    for (const sig of baseStmt.list) {
      if (!allBaseNames.has(sig.name)) {
        violations.push({
          code: "unmatched-receipt",
          moduleName: "<statements>",
          theoremName: sig.name,
          message: `Base theorem signature ${sig.name} missing from base receipts`,
        });
      }
    }
    for (const sig of headStmt.list) {
      if (!allHeadNames.has(sig.name)) {
        violations.push({
          code: "unmatched-receipt",
          moduleName: "<statements>",
          theoremName: sig.name,
          message: `Head theorem signature ${sig.name} missing from head receipts`,
        });
      }
    }
  }
};
