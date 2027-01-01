import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import {
  computeStatementHash,
  computeStatementReportDigest,
  computeTransitiveClosureHash,
  type InspectedTheoremStatement,
  statementClosure,
  StatementInspectReport,
} from "../statement-inspect.ts";
import { isForbiddenKernelAxiom } from "../verdict-axioms.ts";
import {
  type ImmutabilityStatementsInput,
  STATEMENT_IMMUTABILITY_SCHEMA_VERSION,
  type StatementImmutabilityFinding,
  type StatementImmutabilityVerdict,
  type StatementImmutabilityViolationCode,
} from "./schema.ts";

const H = C.Sha256Digest;
const STRICT = { onExcessProperty: "error" } as const;

const FORBIDDEN_EVIDENCE_TOKEN_RE =
  /(?:^|[^A-Za-z0-9_'.])(?:sorryAx|sorry|native_decide|admit|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler)(?:$|[^A-Za-z0-9_'.])|(?:^|\.)_native(?:\.|$)/u;

const AXIOM_NAME_RE = /^[\p{L}_][\p{L}\p{N}_'!?]*(?:\.[\p{L}\p{N}_'!?]+)*$/u;

const NON_VACUITY_RANK: Readonly<Record<C.VacuityStatus, number>> = {
  vacuous: 0,
  unwitnessed: 1,
  witnessed: 2,
  unconditioned: 3,
};

const SURFACE_STATUS_RANK: Readonly<Record<C.SurfaceStatus, number>> = {
  inconclusive: 0,
  unverified: 1,
  assumed: 2,
  proven: 3,
};

const BACKEND_RANK: Readonly<Record<C.VerifierBackendKind, number>> = {
  lean4: 1,
  "independent-kernel": 2,
};

const sortUniqueStrings = (xs: ReadonlyArray<string>): Array<string> =>
  Arr.dedupe(Arr.sort(xs, Order.String));

const findingOrder: Order.Order<StatementImmutabilityFinding> = Order.mapInput(
  Order.Tuple([Order.String, Order.String, Order.String, Order.String]),
  (f: StatementImmutabilityFinding) =>
    [f.moduleName, f.theoremName ?? "", f.code, f.message] as const
);

const sameSubject = (
  a: StatementImmutabilityFinding,
  b: StatementImmutabilityFinding
): boolean =>
  a.code === b.code &&
  a.moduleName === b.moduleName &&
  a.theoremName === b.theoremName;

const mergeFindings = (
  sorted: ReadonlyArray<StatementImmutabilityFinding>
): ReadonlyArray<StatementImmutabilityFinding> => {
  const merged: Array<StatementImmutabilityFinding> = [];
  for (const finding of sorted) {
    const last = merged.at(-1);
    if (
      last === undefined ||
      finding.theoremName === undefined ||
      !sameSubject(last, finding)
    )
      merged.push(finding);
    else
      merged[merged.length - 1] = {
        ...last,
        message: `${last.message}; ${finding.message}`,
      };
  }
  return merged;
};

const UNSCOPED_STATEMENTS = "<statements>";

const UNREADABLE_INPUT: ReadonlySet<StatementImmutabilityViolationCode> =
  new Set(["invalid-receipt", "missing-receipt", "unmatched-receipt"]);

const refusedTheorems = (input: {
  readonly violations: ReadonlyArray<StatementImmutabilityFinding>;
  readonly axiomsOf: ReadonlyMap<string, ReadonlyArray<string>>;
}): ((qualifiedName: string) => boolean) => {
  const { violations, axiomsOf } = input;
  const named = new Set<string>();
  const subjects = new Set<string>();
  const anywhere = new Set<string>();
  const modules = new Set<string>();
  for (const { code, moduleName, theoremName } of violations) {
    if (theoremName === undefined) {
      if (UNREADABLE_INPUT.has(code)) modules.add(moduleName);
      continue;
    }
    subjects.add(theoremName);
    if (moduleName === UNSCOPED_STATEMENTS) anywhere.add(theoremName);
    else named.add(`${moduleName}::${theoremName}`);
  }
  const unscoped = Arr.some([...modules], Str.startsWith("<"));
  return (qualifiedName) => {
    const [moduleName, ...theorem] = Str.split("::")(qualifiedName);
    return (
      unscoped ||
      modules.has(moduleName) ||
      named.has(qualifiedName) ||
      anywhere.has(Arr.join(theorem, "::")) ||
      Arr.some(axiomsOf.get(qualifiedName) ?? [], (axiom) =>
        subjects.has(axiom)
      )
    );
  };
};

const buildVerdict = (input: {
  readonly modulesCompared: ReadonlyArray<string>;
  readonly preservedTheorems: ReadonlyArray<string>;
  readonly addedTheorems: ReadonlyArray<string>;
  readonly strengthenedTheorems: ReadonlyArray<string>;
  readonly violations: ReadonlyArray<StatementImmutabilityFinding>;
  readonly axiomsOf: ReadonlyMap<string, ReadonlyArray<string>>;
  readonly baseReceiptDigests: ReadonlyArray<C.Sha256Digest>;
  readonly headReceiptDigests: ReadonlyArray<C.Sha256Digest>;
}): StatementImmutabilityVerdict => {
  const modulesCompared = sortUniqueStrings(input.modulesCompared);
  const refused = refusedTheorems(input);
  const vouched = (names: ReadonlyArray<string>) =>
    Arr.filter(sortUniqueStrings(names), (name) => !refused(name));
  const preservedTheorems = vouched(input.preservedTheorems);
  const addedTheorems = vouched(input.addedTheorems);
  const strengthenedTheorems = vouched(input.strengthenedTheorems);
  const violations = mergeFindings(
    Arr.dedupeWith(
      Arr.sort(input.violations, findingOrder),
      (a: StatementImmutabilityFinding, b: StatementImmutabilityFinding) =>
        sameSubject(a, b) && a.message === b.message
    )
  );
  const baseReceiptDigests = [...input.baseReceiptDigests];
  const headReceiptDigests = [...input.headReceiptDigests];
  const accepted = violations.length === 0;
  const verdictDigest = C.digestOf("statement-immutability-verdict/1", [
    STATEMENT_IMMUTABILITY_SCHEMA_VERSION,
    accepted,
    modulesCompared,
    preservedTheorems,
    addedTheorems,
    strengthenedTheorems,
    Arr.map(violations, (v) => [
      v.code,
      v.moduleName,
      v.theoremName ?? "",
      v.message,
    ]),
    baseReceiptDigests,
    headReceiptDigests,
  ]);
  return {
    schemaVersion: STATEMENT_IMMUTABILITY_SCHEMA_VERSION,
    accepted,
    modulesCompared,
    preservedTheorems,
    addedTheorems,
    strengthenedTheorems,
    violations,
    baseReceiptDigests,
    headReceiptDigests,
    verdictDigest,
  };
};

const failSingle = (
  code: StatementImmutabilityViolationCode,
  moduleName: string,
  message: string,
  theoremName?: string
): StatementImmutabilityVerdict =>
  buildVerdict({
    modulesCompared: [],
    preservedTheorems: [],
    addedTheorems: [],
    strengthenedTheorems: [],
    violations: [
      {
        code,
        moduleName,
        ...(theoremName === undefined ? {} : { theoremName }),
        message,
      },
    ],
    axiomsOf: new Map(),
    baseReceiptDigests: [],
    headReceiptDigests: [],
  });

export const computeReceiptSetDigest = (
  receipts: ReadonlyArray<C.VerificationReceipt>
): C.Sha256Digest => {
  const first = receipts[0];
  if (receipts.length === 1 && first !== undefined)
    return C.receiptDigest(first);
  const sorted = Arr.sortWith(receipts, (r) => r.moduleName, Order.String);
  return C.digestOf("verification-receipt-set/1", [
    Arr.map(sorted, (r) => [r.moduleName, C.receiptDigest(r)]),
  ]);
};

export const computeStatementsClosureDigest = (
  reports: ReadonlyArray<StatementInspectReport>
): C.Sha256Digest => {
  const sorted = Arr.sortWith(reports, (r) => r.moduleName, Order.String);
  return C.digestOf("statement-closure-set/1", [
    Arr.map(sorted, (r) => [r.moduleName, r.specHash, r.reportDigest]),
  ]);
};

interface ParsedClaimEvidence {
  readonly axioms: ReadonlyArray<string>;
  readonly statementSignature: string | undefined;
  readonly closureDigest: string | undefined;
  readonly nonVacuity: C.VacuityStatus | undefined;
  readonly reused: string | undefined;
}

const REUSED_RE = /^reused-oleans=[1-9]\d*\(sha256:[0-9a-f]{64}\)$/u;
const REUSED_LOC = "reused-loc=unmeasured";
const META_DEPS_RE =
  /^meta-deps=[A-Za-z_][A-Za-z0-9_']*\(sha256:[0-9a-f]{64}\)(?:,[A-Za-z_][A-Za-z0-9_']*\(sha256:[0-9a-f]{64}\))*$/u;

const KNOWN_KV_PREFIXES = [
  "mem=",
  "sandbox=",
  "quorum=",
  "families=",
  "export=",
  "compare=",
  "tcbLoc=",
  "checkerNominalLoc=",
  "prefilter=",
] as const;

const isPublicExpectedAxiomClaim = (claim: C.SurfaceClaim): boolean => {
  if (claim.status !== "assumed") return false;
  const segments = Arr.map(Str.split(";")(claim.evidence), Str.trim);
  if (segments[0] !== "expected axiom") return false;
  for (let i = 1; i < segments.length; i += 1) {
    const seg = segments[i] ?? "";
    if (
      seg === "" ||
      !Arr.some(KNOWN_KV_PREFIXES, (p) => Str.startsWith(p)(seg))
    )
      return false;
  }
  return !isForbiddenKernelAxiom(claim.name);
};

const textStatementSignature = (text: string): string =>
  `text:${C.sha256Digest(Str.trim(text))}`;

const parseClaimEvidence = (
  claim: C.SurfaceClaim
): Result.Result<ParsedClaimEvidence, string> => {
  const raw = claim.evidence;
  if (FORBIDDEN_EVIDENCE_TOKEN_RE.test(raw))
    return Result.fail(
      `Claim ${claim.name} evidence contains forbidden proof gap or axiom token`
    );
  if (Str.startsWith("proofseam:rust-equiv/1:")(raw)) {
    const parsed = C.parseRealizationEvidence(raw);
    if (Result.isFailure(parsed))
      return Result.fail(
        `Claim ${claim.name} has malformed realization evidence binding`
      );
    for (const ax of parsed.success.axioms) {
      if (isForbiddenKernelAxiom(ax))
        return Result.fail(
          `Claim ${claim.name} references forbidden axiom ${ax}`
        );
    }
    return Result.succeed({
      axioms: sortUniqueStrings(parsed.success.axioms),
      statementSignature: `hash:${parsed.success.theoremDigest}`,
      closureDigest: undefined,
      nonVacuity: undefined,
      reused: undefined,
    });
  }
  const segments = Arr.map(Str.split(";")(raw), Str.trim);
  const head = segments[0];
  if (head === "expected axiom") {
    if (claim.status !== "assumed")
      return Result.fail(
        `Claim ${claim.name} uses expected axiom evidence with status ${claim.status}`
      );
    if (isForbiddenKernelAxiom(claim.name))
      return Result.fail(`Claim ${claim.name} declares forbidden axiom`);
    for (let i = 1; i < segments.length; i += 1) {
      const seg = segments[i] ?? "";
      if (seg === "")
        return Result.fail(`Claim ${claim.name} has empty evidence segment`);
      if (Arr.some(KNOWN_KV_PREFIXES, (p) => Str.startsWith(p)(seg))) continue;
      return Result.fail(
        `Claim ${claim.name} has unrecognized evidence segment: ${seg}`
      );
    }
    return Result.succeed({
      axioms: [claim.name],
      statementSignature: `expected-axiom:${claim.name}`,
      closureDigest: undefined,
      nonVacuity: undefined,
      reused: undefined,
    });
  }
  let expectAxioms = false;
  if (head === "lean4 kernel: axiom-free proof") {
    expectAxioms = false;
  } else if (head === "lean4 kernel proof") {
    expectAxioms = true;
  } else {
    return Result.fail(
      `Claim ${claim.name} has unrecognized kernel evidence header`
    );
  }
  let sawAxioms = false;
  const axioms: Array<string> = [];
  let statementSignature: string | undefined;
  let closureDigest: string | undefined;
  let nonVacuity: C.VacuityStatus | undefined;
  let reused: string | undefined;

  for (let i = 1; i < segments.length; i += 1) {
    const seg = segments[i] ?? "";
    if (seg === "")
      return Result.fail(`Claim ${claim.name} has empty evidence segment`);
    if (Str.startsWith("axioms:")(seg)) {
      if (sawAxioms || !expectAxioms)
        return Result.fail(
          `Claim ${claim.name} has duplicate or unexpected axioms segment`
        );
      sawAxioms = true;
      const body = Str.trim(Str.slice("axioms:".length)(seg));
      if (body === "")
        return Result.fail(`Claim ${claim.name} has empty axioms list`);
      for (const item of Str.split(",")(body)) {
        const ax = Str.trim(item);
        if (!AXIOM_NAME_RE.test(ax))
          return Result.fail(
            `Claim ${claim.name} has malformed axiom identifier: ${ax}`
          );
        if (isForbiddenKernelAxiom(ax))
          return Result.fail(
            `Claim ${claim.name} depends on forbidden axiom ${ax}`
          );
        axioms.push(ax);
      }
      continue;
    }
    if (
      Str.startsWith("stmt=")(seg) ||
      Str.startsWith("statementHash=")(seg) ||
      Str.startsWith("signature=")(seg)
    ) {
      const eq = Str.indexOf("=")(seg);
      const val = eq._tag === "Some" ? Str.slice(eq.value + 1)(seg) : "";
      if (!S.is(H)(val))
        return Result.fail(
          `Claim ${claim.name} has invalid statement hash digest`
        );
      const sig = `hash:${val}`;
      if (statementSignature !== undefined && statementSignature !== sig)
        return Result.fail(
          `Claim ${claim.name} has conflicting statement hash entries`
        );
      statementSignature = sig;
      continue;
    }
    if (Str.startsWith("statement=")(seg)) {
      const val = Str.trim(Str.slice("statement=".length)(seg));
      if (val === "")
        return Result.fail(`Claim ${claim.name} has empty statement signature`);
      const sig = textStatementSignature(val);
      if (statementSignature !== undefined && statementSignature !== sig)
        return Result.fail(
          `Claim ${claim.name} has conflicting statement signatures`
        );
      statementSignature = sig;
      continue;
    }
    if (Str.startsWith("closure=")(seg)) {
      const val = Str.slice("closure=".length)(seg);
      if (!S.is(H)(val))
        return Result.fail(
          `Claim ${claim.name} has invalid closure hash digest`
        );
      if (closureDigest !== undefined && closureDigest !== val)
        return Result.fail(
          `Claim ${claim.name} has conflicting closure hash entries`
        );
      closureDigest = val;
      continue;
    }
    if (Str.startsWith("non-vacuity=")(seg)) {
      const val = Str.slice("non-vacuity=".length)(seg);
      if (!S.is(C.VacuityStatus)(val))
        return Result.fail(
          `Claim ${claim.name} has invalid non-vacuity status: ${val}`
        );
      if (nonVacuity !== undefined && nonVacuity !== val)
        return Result.fail(
          `Claim ${claim.name} has conflicting non-vacuity entries`
        );
      nonVacuity = val;
      continue;
    }
    if (REUSED_RE.test(seg)) {
      i += 1;
      if (reused !== undefined || segments[i] !== REUSED_LOC)
        return Result.fail(
          `Claim ${claim.name} has a malformed reused olean record`
        );
      reused = seg;
      const next = segments[i + 1] ?? "";
      if (META_DEPS_RE.test(next)) {
        i += 1;
        reused = `${seg}; ${next}`;
      }
      continue;
    }
    if (
      claim.premises !== undefined &&
      seg === C.premisesEvidence(claim.premises)
    )
      continue;
    if (Arr.some(KNOWN_KV_PREFIXES, (p) => Str.startsWith(p)(seg))) continue;
    return Result.fail(
      `Claim ${claim.name} has unrecognized evidence segment: ${seg}`
    );
  }

  if (expectAxioms && !sawAxioms)
    return Result.fail(
      `Claim ${claim.name} missing axioms list in kernel proof evidence`
    );
  if (nonVacuity === "vacuous")
    return Result.fail(`Claim ${claim.name} evidence reports vacuous theorem`);

  return Result.succeed({
    axioms: sortUniqueStrings(axioms),
    statementSignature,
    closureDigest,
    nonVacuity,
    reused,
  });
};

const NO_REUSE = "no reused oleans";

const reuseRecords = (
  receipt: C.VerificationReceipt
): ReadonlyArray<string> => {
  const parsed = Arr.getSuccesses(
    Arr.map(
      Arr.filter(receipt.claims, (claim) => !isPublicExpectedAxiomClaim(claim)),
      parseClaimEvidence
    )
  );
  const reused = sortUniqueStrings([
    ...Arr.map(parsed, (e) => e.reused ?? NO_REUSE),
    ...(receipt.reusedOleans === undefined
      ? []
      : [C.reusedOleansEvidence(receipt.reusedOleans)]),
  ]);
  return reused.length === 0 ? [NO_REUSE] : reused;
};

type NormalizedStatements =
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

const compareAxiomTypes = (input: {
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

const nonStandardAxiomsOf = (
  axioms: ReadonlyArray<string>,
  allowedStd: ReadonlySet<string>
): ReadonlySet<string> =>
  new Set(Arr.filter(axioms, (ax) => !allowedStd.has(ax)));

const isStrictSubset = (
  smaller: ReadonlySet<string>,
  larger: ReadonlySet<string>
): boolean => {
  if (smaller.size >= larger.size) return false;
  for (const item of smaller) if (!larger.has(item)) return false;
  return true;
};

const specHashSetDigest = (
  receipts: ReadonlyArray<C.VerificationReceipt>
): string => {
  const first = receipts[0];
  if (receipts.length === 1 && first !== undefined) return first.specHash;
  const sorted = Arr.sortWith(receipts, (r) => r.moduleName, Order.String);
  return C.digestOf("spec-hash-set/1", [
    Arr.map(sorted, (r) => [r.moduleName, r.specHash]),
  ]);
};

const reconcileClaimWithReport = (input: {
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

const reconcileClaimWithSignature = (input: {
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

const reconcileAddedClaim = (input: {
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

export const statementImmutabilityOps = {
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
};
