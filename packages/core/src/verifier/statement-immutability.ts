import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import * as C from "../contract/index.ts";
import { parseStrictJson } from "../contract/strict-json.ts";
import {
  computeReceiptSetDigest,
  computeStatementsClosureDigest,
  statementImmutabilityOps,
} from "./statement-immutability/helpers.ts";
import {
  ImmutabilityStatementsInput,
  STATEMENT_IMMUTABILITY_SCHEMA_VERSION,
  StatementImmutabilityActualDigests,
  StatementImmutabilityFinding,
  StatementImmutabilityInput,
  StatementImmutabilityPin,
  StatementImmutabilityVerdict,
  StatementImmutabilityViolationCode,
} from "./statement-immutability/schema.ts";
import type {
  InspectedTheoremStatement,
  StatementInspectReport,
} from "./statement-inspect.ts";
import { isForbiddenKernelAxiom } from "./verdict-axioms.ts";

export {
  computeReceiptSetDigest,
  computeStatementsClosureDigest,
  ImmutabilityStatementsInput,
  STATEMENT_IMMUTABILITY_SCHEMA_VERSION,
  StatementImmutabilityActualDigests,
  StatementImmutabilityFinding,
  StatementImmutabilityInput,
  StatementImmutabilityPin,
  StatementImmutabilityVerdict,
  StatementImmutabilityViolationCode,
};

const { Array: A, Union: U } = S;
const STRICT = { onExcessProperty: "error" } as const;

const {
  BACKEND_RANK,
  NO_REUSE,
  NON_VACUITY_RANK,
  SURFACE_STATUS_RANK,
  buildVerdict,
  compareAxiomTypes,
  failSingle,
  isPublicExpectedAxiomClaim,
  isStrictSubset,
  nonStandardAxiomsOf,
  normalizeReceipts,
  normalizeStatements,
  parseClaimEvidence,
  reconcileAddedClaim,
  reconcileClaimWithReport,
  reconcileClaimWithSignature,
  reuseRecords,
  specHashSetDigest,
  statementClosureDefinitionFingerprint,
} = statementImmutabilityOps;

export const compareStatementImmutability = (
  input: StatementImmutabilityInput
): StatementImmutabilityVerdict => {
  const violations: Array<StatementImmutabilityFinding> = [];
  const modulesCompared: Array<string> = [];
  const preservedTheorems: Array<string> = [];
  const addedTheorems: Array<string> = [];
  const strengthenedTheorems: Array<string> = [];

  const allowedList = input.allowedStandardAxioms ?? C.STANDARD_KERNEL_AXIOMS;
  for (const ax of allowedList) {
    if (isForbiddenKernelAxiom(ax)) {
      violations.push({
        code: "forbidden-gap",
        moduleName: "<policy>",
        message: `Forbidden axiom cannot be allowlisted: ${ax}`,
      });
    }
  }
  const allowedStd = new Set<string>(allowedList);

  const baseReceipts = normalizeReceipts(input.baseReceipt, "base", violations);
  const headReceipts = normalizeReceipts(input.headReceipt, "head", violations);
  const baseReceiptDigests = Arr.map(
    Arr.sortWith(baseReceipts, (r) => r.moduleName, Order.String),
    C.receiptDigest
  );
  const headReceiptDigests = Arr.map(
    Arr.sortWith(headReceipts, (r) => r.moduleName, Order.String),
    C.receiptDigest
  );

  const baseStmt = normalizeStatements(
    input.baseStatements,
    "base",
    violations
  );
  const headStmt = normalizeStatements(
    input.headStatements,
    "head",
    violations
  );
  if (
    (baseStmt.kind === "none") !== (headStmt.kind === "none") ||
    baseStmt.kind !== headStmt.kind
  ) {
    violations.push({
      code: "unmatched-receipt",
      moduleName: "<statements>",
      message:
        "Base and head statements must both be omitted or share the same representation",
    });
  }

  const pin = input.pinned;
  if (pin !== undefined) {
    if (pin.baseReceiptDigest !== undefined) {
      if (
        baseReceipts.length === 0 ||
        computeReceiptSetDigest(baseReceipts) !== pin.baseReceiptDigest
      ) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message: "Pinned baseReceiptDigest mismatch",
        });
      }
    }
    if (pin.headReceiptDigest !== undefined) {
      if (
        headReceipts.length === 0 ||
        computeReceiptSetDigest(headReceipts) !== pin.headReceiptDigest
      ) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message: "Pinned headReceiptDigest mismatch",
        });
      }
    }
    if (pin.baseSpecHash !== undefined) {
      if (
        baseReceipts.length === 0 ||
        specHashSetDigest(baseReceipts) !== pin.baseSpecHash
      ) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message: "Pinned baseSpecHash mismatch",
        });
      }
    }
    if (pin.headSpecHash !== undefined) {
      if (
        headReceipts.length === 0 ||
        specHashSetDigest(headReceipts) !== pin.headSpecHash
      ) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message: "Pinned headSpecHash mismatch",
        });
      }
    }
    if (pin.closureDigest !== undefined) {
      const derivedClosure =
        input.actualDigests?.closureDigest ??
        (headStmt.kind === "reports"
          ? computeStatementsClosureDigest(headStmt.list)
          : undefined);
      if (derivedClosure === undefined) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message:
            "Pinned closureDigest requires verifiable actualDigests.closureDigest or head StatementInspectReport",
        });
      } else if (derivedClosure !== pin.closureDigest) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message: `Pinned closureDigest ${pin.closureDigest} != actual ${derivedClosure}`,
        });
      }
    }
    if (pin.patchDigest !== undefined) {
      const actualPatch = input.actualDigests?.patchDigest;
      if (actualPatch === undefined) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message:
            "Pinned patchDigest requires verifiable actualDigests.patchDigest",
        });
      } else if (actualPatch !== pin.patchDigest) {
        violations.push({
          code: "unverified-digest-pin",
          moduleName: "<pin>",
          message: `Pinned patchDigest ${pin.patchDigest} != actual ${actualPatch}`,
        });
      }
    }
  }

  const baseByMod = new Map(
    Arr.map(baseReceipts, (r) => [r.moduleName, r] as const)
  );
  const headByMod = new Map(
    Arr.map(headReceipts, (r) => [r.moduleName, r] as const)
  );

  if (
    baseReceipts.length === 1 &&
    headReceipts.length === 1 &&
    baseReceipts[0] !== undefined &&
    headReceipts[0] !== undefined &&
    baseReceipts[0].moduleName !== headReceipts[0].moduleName
  ) {
    violations.push({
      code: "unmatched-receipt",
      moduleName: headReceipts[0].moduleName,
      message: `Receipt module mismatch: base ${baseReceipts[0].moduleName} != head ${headReceipts[0].moduleName}`,
    });
  } else {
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
              code:
                bThm === undefined ? "unmatched-receipt" : "theorem-deleted",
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
              const bFp = statementClosureDefinitionFingerprint(
                baseReport,
                bThm
              );
              const hFp = statementClosureDefinitionFingerprint(
                headReport,
                hThm
              );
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
              code:
                bSig === undefined ? "unmatched-receipt" : "theorem-deleted",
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

        (strengthened ? strengthenedTheorems : preservedTheorems).push(
          qualName
        );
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
  }

  const axiomsOf = new Map(
    Arr.flatMap(headReceipts, ({ moduleName, claims }) =>
      Arr.map(claims, (claim) => {
        const evidence = parseClaimEvidence(claim);
        return [
          `${moduleName}::${claim.name}`,
          Result.isSuccess(evidence) ? evidence.success.axioms : [],
        ] as const;
      })
    )
  );

  return buildVerdict({
    axiomsOf,
    modulesCompared,
    preservedTheorems,
    addedTheorems,
    strengthenedTheorems,
    violations,
    baseReceiptDigests,
    headReceiptDigests,
  });
};

export const evaluateStatementImmutabilityJson = (
  raw: string
): StatementImmutabilityVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return failSingle("invalid-receipt", "<input>", parsed.failure.message);
  const decoded = S.decodeUnknownResult(StatementImmutabilityInput)(
    parsed.success,
    STRICT
  );
  if (Result.isFailure(decoded))
    return failSingle(
      "invalid-receipt",
      "<input>",
      `Invalid statement immutability input: ${decoded.failure.message}`
    );
  return compareStatementImmutability(decoded.success);
};

const ReceiptOrList = U([C.VerificationReceipt, A(C.VerificationReceipt)]);

export const compareReceiptJsonPair = (input: {
  readonly baseReceiptJson: string;
  readonly headReceiptJson: string;
  readonly baseStatementsJson?: string | undefined;
  readonly headStatementsJson?: string | undefined;
  readonly pinned?: StatementImmutabilityPin | undefined;
  readonly actualDigests?: StatementImmutabilityActualDigests | undefined;
  readonly allowedStandardAxioms?: ReadonlyArray<string> | undefined;
}): StatementImmutabilityVerdict => {
  const bJson = parseStrictJson(input.baseReceiptJson);
  if (Result.isFailure(bJson))
    return failSingle(
      "invalid-receipt",
      "<base-receipt>",
      `Base receipt JSON error: ${bJson.failure.message}`
    );
  const hJson = parseStrictJson(input.headReceiptJson);
  if (Result.isFailure(hJson))
    return failSingle(
      "invalid-receipt",
      "<head-receipt>",
      `Head receipt JSON error: ${hJson.failure.message}`
    );
  const bDec = S.decodeUnknownResult(ReceiptOrList)(bJson.success, STRICT);
  if (Result.isFailure(bDec))
    return failSingle(
      "invalid-receipt",
      "<base-receipt>",
      `Invalid base VerificationReceipt: ${bDec.failure.message}`
    );
  const hDec = S.decodeUnknownResult(ReceiptOrList)(hJson.success, STRICT);
  if (Result.isFailure(hDec))
    return failSingle(
      "invalid-receipt",
      "<head-receipt>",
      `Invalid head VerificationReceipt: ${hDec.failure.message}`
    );

  let baseStatements: ImmutabilityStatementsInput | undefined;
  if (input.baseStatementsJson !== undefined) {
    const sJson = parseStrictJson(input.baseStatementsJson);
    if (Result.isFailure(sJson))
      return failSingle(
        "invalid-receipt",
        "<base-statements>",
        `Base statements JSON error: ${sJson.failure.message}`
      );
    const sDec = S.decodeUnknownResult(ImmutabilityStatementsInput)(
      sJson.success,
      STRICT
    );
    if (Result.isFailure(sDec))
      return failSingle(
        "invalid-receipt",
        "<base-statements>",
        `Invalid base statements: ${sDec.failure.message}`
      );
    baseStatements = sDec.success;
  }

  let headStatements: ImmutabilityStatementsInput | undefined;
  if (input.headStatementsJson !== undefined) {
    const sJson = parseStrictJson(input.headStatementsJson);
    if (Result.isFailure(sJson))
      return failSingle(
        "invalid-receipt",
        "<head-statements>",
        `Head statements JSON error: ${sJson.failure.message}`
      );
    const sDec = S.decodeUnknownResult(ImmutabilityStatementsInput)(
      sJson.success,
      STRICT
    );
    if (Result.isFailure(sDec))
      return failSingle(
        "invalid-receipt",
        "<head-statements>",
        `Invalid head statements: ${sDec.failure.message}`
      );
    headStatements = sDec.success;
  }

  return compareStatementImmutability({
    baseReceipt: bDec.success,
    headReceipt: hDec.success,
    ...(baseStatements === undefined ? {} : { baseStatements }),
    ...(headStatements === undefined ? {} : { headStatements }),
    ...(input.pinned === undefined ? {} : { pinned: input.pinned }),
    ...(input.actualDigests === undefined
      ? {}
      : { actualDigests: input.actualDigests }),
    ...(input.allowedStandardAxioms === undefined
      ? {}
      : { allowedStandardAxioms: input.allowedStandardAxioms }),
  });
};
