import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import * as C from "../../contract/index.ts";
import {
  computeStatementHash,
  computeStatementReportDigest,
  computeTransitiveClosureHash,
  type InspectedTheoremStatement,
  statementClosure,
  StatementInspectReport,
} from "../statement-inspect.ts";
import { isPublicExpectedAxiomClaim, parseClaimEvidence } from "./evidence.ts";
import type {
  ImmutabilityStatementsInput,
  StatementImmutabilityFinding,
  StatementImmutabilityViolationCode,
} from "./schema.ts";
import { sortUniqueStrings } from "./verdict.ts";

const STRICT = { onExcessProperty: "error" } as const;

export type NormalizedStatements =
  | { readonly kind: "none" }
  | {
      readonly kind: "reports";
      readonly byModule: ReadonlyMap<string, StatementInspectReport>;
      readonly list: ReadonlyArray<StatementInspectReport>;
    }
  | {
      readonly kind: "signatures";
      readonly byName: ReadonlyMap<string, C.TheoremSignature>;
      readonly list: ReadonlyArray<C.TheoremSignature>;
    };

const isStatementInspectReport = S.is(StatementInspectReport);
const isTheoremSignature = S.is(C.TheoremSignature);

const checkAxiomRows = (input: {
  readonly report: StatementInspectReport;
  readonly side: "base" | "head";
  readonly seen: ReadonlySet<string>;
  readonly violations: Array<StatementImmutabilityFinding>;
}): void => {
  const { report, side } = input;
  const seen = new Set(input.seen);
  const byName = new Map(Arr.map(report.closure, (d) => [d.name, d] as const));
  for (const axiom of report.expectedAxioms ?? []) {
    const { name, levelParams, rawType, axioms } = axiom;
    const closure = statementClosure({
      directRefs: axiom.directReferences,
      byName,
    });
    const consistent =
      !seen.has(name) &&
      Result.isSuccess(closure) &&
      C.canonicalJson(Arr.map(closure.success, (d) => d.name)) ===
        C.canonicalJson([...axiom.closureNames]) &&
      axiom.statementHash ===
        computeStatementHash({ name, levelParams, rawType }) &&
      axiom.transitiveClosureHash ===
        computeTransitiveClosureHash({
          toolchain: report.toolchain,
          name,
          levelParams,
          rawType,
          axioms,
          definitions: closure.success,
        });
    if (!consistent) {
      input.violations.push({
        code: "invalid-receipt",
        moduleName: report.moduleName,
        theoremName: name,
        message: `${side} statement report entry for expected axiom ${name} is duplicated or contradicts its hashes`,
      });
    }
    seen.add(name);
  }
};

const normalizeStatements = (
  raw: ImmutabilityStatementsInput | undefined,
  side: "base" | "head",
  violations: Array<StatementImmutabilityFinding>
): NormalizedStatements => {
  if (raw === undefined) return { kind: "none" };
  const items = Arr.isArray(raw) ? raw : [raw];
  if (items.length === 0) {
    violations.push({
      code: "invalid-receipt",
      moduleName: "<statements>",
      message: `${side} statements collection must not be empty`,
    });
    return { kind: "none" };
  }
  if (Arr.every(items, isStatementInspectReport)) {
    const byModule = new Map<string, StatementInspectReport>();
    for (const report of items) {
      if (byModule.has(report.moduleName)) {
        violations.push({
          code: "invalid-receipt",
          moduleName: report.moduleName,
          message: `Duplicate ${side} StatementInspectReport for module ${report.moduleName}`,
        });
        continue;
      }
      const expectedReportDigest = computeStatementReportDigest({
        moduleName: report.moduleName,
        specHash: report.specHash,
        toolchain: report.toolchain,
        theorems: report.theorems,
        importedTheorems: report.importedTheorems,
        expectedAxioms: report.expectedAxioms,
        closure: report.closure,
      });
      if (report.reportDigest !== expectedReportDigest) {
        violations.push({
          code: "invalid-receipt",
          moduleName: report.moduleName,
          message: `${side} StatementInspectReport digest mismatch for ${report.moduleName}`,
        });
      }
      const seenThms = new Set<string>();
      const theorems = [...report.theorems, ...(report.importedTheorems ?? [])];
      if (theorems.length === 0) {
        violations.push({
          code: "invalid-receipt",
          moduleName: report.moduleName,
          message: `${side} StatementInspectReport for ${report.moduleName} states no theorem`,
        });
      }
      for (const thm of theorems) {
        if (seenThms.has(thm.name)) {
          violations.push({
            code: "invalid-receipt",
            moduleName: report.moduleName,
            theoremName: thm.name,
            message: `Duplicate theorem ${thm.name} in ${side} statement report`,
          });
        }
        seenThms.add(thm.name);
        const expectedStmtHash = computeStatementHash({
          name: thm.name,
          levelParams: thm.levelParams,
          rawType: thm.rawType,
        });
        if (thm.statementHash !== expectedStmtHash) {
          violations.push({
            code: "invalid-receipt",
            moduleName: report.moduleName,
            theoremName: thm.name,
            message: `${side} statementHash mismatch for theorem ${thm.name}`,
          });
        }
      }
      checkAxiomRows({ report, side, seen: seenThms, violations });
      byModule.set(report.moduleName, { ...report, theorems });
    }
    return { kind: "reports", byModule, list: items };
  }
  if (Arr.every(items, isTheoremSignature)) {
    const byName = new Map<string, C.TheoremSignature>();
    for (const sig of items) {
      if (byName.has(sig.name)) {
        violations.push({
          code: "invalid-receipt",
          moduleName: "<statements>",
          theoremName: sig.name,
          message: `Duplicate ${side} theorem signature for ${sig.name}`,
        });
        continue;
      }
      byName.set(sig.name, sig);
    }
    return { kind: "signatures", byName, list: items };
  }
  violations.push({
    code: "invalid-receipt",
    moduleName: "<statements>",
    message: `Unsupported or mixed ${side} statements payload`,
  });
  return { kind: "none" };
};

const statementClosureDefinitionFingerprint = (
  report: StatementInspectReport,
  thm: InspectedTheoremStatement
): Result.Result<C.Sha256Digest, string> => {
  const byName = new Map(Arr.map(report.closure, (d) => [d.name, d] as const));
  const entries: Array<S.Json> = [];
  for (const depName of sortUniqueStrings(thm.closureNames)) {
    const def = byName.get(depName);
    if (def === undefined)
      return Result.fail(
        `Missing closure entry ${depName} for theorem ${thm.name}`
      );
    entries.push([
      def.name,
      def.module,
      def.kind,
      [...def.levelParams],
      def.rawType,
      def.rawValue,
      sortUniqueStrings(def.references),
    ]);
  }
  return Result.succeed(
    C.digestOf("statement-closure-defs/1", [
      thm.name,
      [...thm.levelParams],
      thm.rawType,
      entries,
    ])
  );
};

const KERNEL_AXIOMS: ReadonlySet<string> = new Set(C.STANDARD_KERNEL_AXIOMS);

const assumedAxioms = (
  receipt: C.VerificationReceipt,
  report: StatementInspectReport | undefined
): ReadonlyArray<string> =>
  Arr.filter(
    sortUniqueStrings([
      ...Arr.flatMap(
        Arr.getSuccesses(Arr.map(receipt.claims, parseClaimEvidence)),
        (evidence) => evidence.axioms
      ),
      ...Arr.flatMap(report?.theorems ?? [], (t) => t.axioms),
    ]),
    (name) => !KERNEL_AXIOMS.has(name)
  );

export const compareAxiomTypes = (input: {
  readonly base: C.VerificationReceipt;
  readonly head: C.VerificationReceipt;
  readonly baseReport: StatementInspectReport | undefined;
  readonly headReport: StatementInspectReport | undefined;
  readonly violations: Array<StatementImmutabilityFinding>;
}): void => {
  const { base, head, baseReport, headReport } = input;
  const kept = new Set(assumedAxioms(head, headReport));
  const refuse = (
    code: StatementImmutabilityViolationCode,
    theoremName: string,
    message: string
  ) =>
    input.violations.push({
      code,
      moduleName: base.moduleName,
      theoremName,
      message,
    });
  for (const name of assumedAxioms(base, baseReport)) {
    if (!kept.has(name)) continue;
    const [before, after] = Arr.map([baseReport, headReport], (report) => {
      const row = Arr.findFirst(
        report?.expectedAxioms ?? [],
        (axiom) => axiom.name === name
      );
      return report === undefined || row._tag === "None"
        ? undefined
        : { report, row: row.value };
    });
    if (before === undefined || after === undefined) {
      if (base.specHash !== head.specHash) {
        refuse(
          "statement-altered",
          name,
          `specHash changed without a type for expected axiom ${name} in the ${before === undefined ? "base" : "head"} statement report`
        );
      }
      continue;
    }
    if (
      before.row.statementHash !== after.row.statementHash ||
      before.row.elaboratedType !== after.row.elaboratedType
    ) {
      refuse(
        "statement-altered",
        name,
        `Type of expected axiom ${name} altered: ${before.row.elaboratedType} -> ${after.row.elaboratedType}`
      );
      continue;
    }
    const [was, now] = [
      statementClosureDefinitionFingerprint(before.report, before.row),
      statementClosureDefinitionFingerprint(after.report, after.row),
    ];
    if (
      Result.isFailure(was) ||
      Result.isFailure(now) ||
      was.success !== now.success
    ) {
      refuse(
        "closure-altered",
        name,
        `Definition behind the type of expected axiom ${name} altered`
      );
    }
  }
};

const normalizeReceipts = (
  raw: C.VerificationReceipt | ReadonlyArray<C.VerificationReceipt>,
  side: "base" | "head",
  violations: Array<StatementImmutabilityFinding>
): ReadonlyArray<C.VerificationReceipt> => {
  const list = Arr.isArray(raw) ? raw : [raw];
  if (list.length === 0) {
    violations.push({
      code: "missing-receipt",
      moduleName: "<receipt>",
      message: `Missing ${side} verification receipt`,
    });
    return [];
  }
  const seen = new Set<string>();
  const out: Array<C.VerificationReceipt> = [];
  for (const item of list) {
    const decoded = S.decodeUnknownResult(C.VerificationReceipt)(item, STRICT);
    if (Result.isFailure(decoded)) {
      violations.push({
        code: "invalid-receipt",
        moduleName: "<receipt>",
        message: `Invalid ${side} VerificationReceipt: ${decoded.failure.message}`,
      });
      continue;
    }
    const receipt = decoded.success;
    if (seen.has(receipt.moduleName)) {
      violations.push({
        code: "invalid-receipt",
        moduleName: receipt.moduleName,
        message: `Duplicate ${side} receipt for module ${receipt.moduleName}`,
      });
      continue;
    }
    seen.add(receipt.moduleName);
    const theoremClaimCount = Arr.filter(
      receipt.claims,
      (c) => !isPublicExpectedAxiomClaim(c)
    ).length;
    if (theoremClaimCount !== receipt.theoremCount) {
      violations.push({
        code: "invalid-receipt",
        moduleName: receipt.moduleName,
        message: `${side} receipt theorem claim count ${String(theoremClaimCount)} != theoremCount ${String(receipt.theoremCount)}`,
      });
    }
    if (
      new Set(Arr.map(receipt.claims, (c) => c.name)).size !==
      receipt.claims.length
    ) {
      violations.push({
        code: "invalid-receipt",
        moduleName: receipt.moduleName,
        message: `${side} receipt contains duplicate theorem claims`,
      });
    }
    if (side === "head") {
      if (receipt.mode === "diagnostic") {
        violations.push({
          code: "invalid-receipt",
          moduleName: receipt.moduleName,
          message: "Head receipt must not be in diagnostic mode",
        });
      }
      if (receipt.theoremCount < 1) {
        violations.push({
          code: "invalid-receipt",
          moduleName: receipt.moduleName,
          message: "Head receipt must verify at least one theorem",
        });
      }
      if (!C.withinAuditBudget(receipt)) {
        violations.push({
          code: "invalid-receipt",
          moduleName: receipt.moduleName,
          message: `Head receipt TCB LOC ${String(receipt.tcbLoc)} exceeds budget ${String(receipt.deBruijnBudgetLoc)}`,
        });
      }
    }
    out.push(receipt);
  }
  return out;
};

export const normalizeOps = {
  normalizeReceipts,
  normalizeStatements,
  statementClosureDefinitionFingerprint,
};
