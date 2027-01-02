import * as Arr from "effect/Array";

import * as C from "../../contract/index.ts";
import type { StatementInspectReport } from "../statement-inspect.ts";
import { compareModuleClaims } from "./compare-claims.ts";
import { isPublicExpectedAxiomClaim, reuseRecords } from "./evidence.ts";
import { compareAxiomTypes, type NormalizedStatements } from "./normalize.ts";
import type {
  StatementImmutabilityFinding,
  StatementImmutabilityPin,
} from "./schema.ts";
import { BACKEND_RANK, NON_VACUITY_RANK } from "./verdict.ts";

export interface CompareMatchedModulesInput {
  readonly baseReceipts: ReadonlyArray<C.VerificationReceipt>;
  readonly headByMod: ReadonlyMap<string, C.VerificationReceipt>;
  readonly baseStmt: NormalizedStatements;
  readonly headStmt: NormalizedStatements;
  readonly pin: StatementImmutabilityPin | undefined;
  readonly allowedStd: ReadonlySet<string>;
  readonly modulesCompared: Array<string>;
  readonly preservedTheorems: Array<string>;
  readonly addedTheorems: Array<string>;
  readonly strengthenedTheorems: Array<string>;
  readonly violations: Array<StatementImmutabilityFinding>;
}

export const compareMatchedModules = (
  input: CompareMatchedModulesInput
): void => {
  const {
    baseReceipts,
    headByMod,
    baseStmt,
    headStmt,
    pin,
    allowedStd,
    modulesCompared,
    preservedTheorems,
    addedTheorems,
    strengthenedTheorems,
    violations,
  } = input;

  for (const base of baseReceipts) {
    const head = headByMod.get(base.moduleName);
    if (head === undefined) {
      violations.push({
        code: "missing-receipt",
        moduleName: base.moduleName,
        message: `Base module ${base.moduleName} is missing from head receipts`,
      });
      continue;
    }
    modulesCompared.push(base.moduleName);

    if (pin?.toolchain !== undefined) {
      if (
        base.toolchain !== pin.toolchain ||
        head.toolchain !== pin.toolchain
      ) {
        violations.push({
          code: "unmatched-receipt",
          moduleName: base.moduleName,
          message: `Toolchain pin ${pin.toolchain} violated by base (${base.toolchain}) or head (${head.toolchain})`,
        });
      }
    }

    if (BACKEND_RANK[head.backend] < BACKEND_RANK[base.backend]) {
      violations.push({
        code: "status-downgraded",
        moduleName: base.moduleName,
        message: `Verifier backend downgraded from ${base.backend} to ${head.backend}`,
      });
    }

    if (base.rung !== undefined) {
      if (head.rung === undefined || !C.satisfiesRung(head.rung, base.rung)) {
        violations.push({
          code: "status-downgraded",
          moduleName: base.moduleName,
          message: `Assurance rung downgraded from ${base.rung} to ${head.rung ?? "none"}`,
        });
      }
    }

    if (head.deBruijnBudgetLoc > base.deBruijnBudgetLoc) {
      violations.push({
        code: "budget-raised",
        moduleName: base.moduleName,
        message: `Closure LOC budget raised from ${String(base.deBruijnBudgetLoc)} to ${String(head.deBruijnBudgetLoc)}`,
      });
    }

    const headRecords = reuseRecords(head);
    const [baseReuse, headReuse] = [
      Arr.join(reuseRecords(base), " and "),
      Arr.join(headRecords, " and "),
    ];
    if (baseReuse !== headReuse || headRecords.length > 1) {
      violations.push({
        code: "dependency-altered",
        moduleName: base.moduleName,
        message: `Reused olean set altered or inconsistent: ${baseReuse} -> ${headReuse}`,
      });
    }
    for (const message of C.policyWeakenings({
      base: base.policy,
      head: head.policy,
    })) {
      violations.push({
        code: "policy-weakened",
        moduleName: base.moduleName,
        message,
      });
    }
    const stillForbidden = new Set(head.forbiddenDecls ?? []);
    for (const name of base.forbiddenDecls ?? []) {
      if (!stillForbidden.has(name)) {
        violations.push({
          code: "forbid-dropped",
          moduleName: base.moduleName,
          message: `Head receipt no longer forbids dependencies on ${name}`,
        });
      }
    }

    const baseVacMap = new Map(
      Arr.map(base.vacuity ?? [], (v) => [v.name, v] as const)
    );
    const headVacMap = new Map(
      Arr.map(head.vacuity ?? [], (v) => [v.name, v] as const)
    );
    for (const hv of head.vacuity ?? []) {
      const failReason = C.nonVacuityFailure(hv, "refute-vacuous");
      if (failReason !== undefined) {
        violations.push({
          code: "forbidden-gap",
          moduleName: base.moduleName,
          theoremName: hv.name,
          message: `Head vacuity failure for ${hv.name}: ${failReason}`,
        });
      }
    }
    for (const [name, bv] of baseVacMap) {
      const hv = headVacMap.get(name);
      if (hv === undefined) continue;
      if (NON_VACUITY_RANK[hv.status] < NON_VACUITY_RANK[bv.status]) {
        violations.push({
          code: "status-downgraded",
          moduleName: base.moduleName,
          theoremName: name,
          message: `Non-vacuity status downgraded for ${name}: ${bv.status} -> ${hv.status}`,
        });
      }
    }

    const baseClaims = new Map(
      Arr.map(base.claims, (c) => [c.name, c] as const)
    );
    const headClaims = new Map(
      Arr.map(head.claims, (c) => [c.name, c] as const)
    );

    let baseReport: StatementInspectReport | undefined;
    let headReport: StatementInspectReport | undefined;
    if (baseStmt.kind === "reports" && headStmt.kind === "reports") {
      baseReport = baseStmt.byModule.get(base.moduleName);
      headReport = headStmt.byModule.get(head.moduleName);
      if (baseReport === undefined || headReport === undefined) {
        violations.push({
          code: "unmatched-receipt",
          moduleName: base.moduleName,
          message: `Missing StatementInspectReport for module ${base.moduleName}`,
        });
      } else {
        if (baseReport.specHash !== base.specHash) {
          violations.push({
            code: "unmatched-receipt",
            moduleName: base.moduleName,
            message: `Base statement report specHash ${baseReport.specHash} != receipt ${base.specHash}`,
          });
        }
        if (headReport.specHash !== head.specHash) {
          violations.push({
            code: "unmatched-receipt",
            moduleName: base.moduleName,
            message: `Head statement report specHash ${headReport.specHash} != receipt ${head.specHash}`,
          });
        }
        if (
          baseReport.toolchain !== base.toolchain ||
          headReport.toolchain !== head.toolchain
        ) {
          violations.push({
            code: "unmatched-receipt",
            moduleName: base.moduleName,
            message: `Statement report toolchain does not match receipt for ${base.moduleName}`,
          });
        }
      }
    }

    const baseReportThms = new Map(
      Arr.map(baseReport?.theorems ?? [], (t) => [t.name, t] as const)
    );
    const headReportThms = new Map(
      Arr.map(headReport?.theorems ?? [], (t) => [t.name, t] as const)
    );

    const specChanged = base.specHash !== head.specHash;
    const unclaimed = Arr.every(base.claims, (claim) =>
      isPublicExpectedAxiomClaim(claim)
    );
    if (specChanged && unclaimed) {
      violations.push({
        code: "statement-altered",
        moduleName: base.moduleName,
        message: `specHash changed for ${base.moduleName}, whose base receipt claims no theorem to compare; a new base receipt must be approved`,
      });
    }

    compareAxiomTypes({ base, head, baseReport, headReport, violations });

    compareModuleClaims({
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
    });

    if (baseReport !== undefined) {
      for (const thm of baseReport.theorems) {
        if (!baseClaims.has(thm.name)) {
          violations.push({
            code: "unmatched-receipt",
            moduleName: base.moduleName,
            theoremName: thm.name,
            message: `Base statement report theorem ${thm.name} missing from base receipt`,
          });
        }
      }
    }
    if (headReport !== undefined) {
      for (const thm of headReport.theorems) {
        if (!headClaims.has(thm.name)) {
          violations.push({
            code: "unmatched-receipt",
            moduleName: head.moduleName,
            theoremName: thm.name,
            message: `Head statement report theorem ${thm.name} missing from head receipt`,
          });
        }
      }
    }
  }
};
