import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { parseStrictJson } from "../contract/strict-json.ts";
import {
  computeStatementHash,
  computeStatementReportDigest,
  computeTransitiveClosureHash,
  type InspectedTheoremStatement,
  statementClosure,
  StatementInspectReport,
} from "./statement-inspect.ts";
import { isForbiddenKernelAxiom } from "./verdict-axioms.ts";

export const STATEMENT_IMMUTABILITY_SCHEMA_VERSION =
  "statement-immutability/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Union: U, Boolean: B } = S;
const NE = C.WellFormedString;
const H = C.Sha256Digest;
const STRICT = { onExcessProperty: "error" } as const;

export const StatementImmutabilityViolationCode = Lit([
  "invalid-receipt",
  "missing-receipt",
  "unmatched-receipt",
  "theorem-deleted",
  "statement-altered",
  "closure-altered",
  "status-downgraded",
  "axiom-added",
  "forbidden-gap",
  "unverified-digest-pin",
  "budget-raised",
  "dependency-altered",
  "premise-altered",
  "forbid-dropped",
  "policy-weakened",
]);
export type StatementImmutabilityViolationCode =
  typeof StatementImmutabilityViolationCode.Type;

export const StatementImmutabilityFinding = St({
  code: StatementImmutabilityViolationCode,
  moduleName: NE,
  theoremName: Opt(NE),
  message: NE,
});
export type StatementImmutabilityFinding =
  typeof StatementImmutabilityFinding.Type;

export const StatementImmutabilityPin = St({
  closureDigest: Opt(H),
  patchDigest: Opt(H),
  baseReceiptDigest: Opt(H),
  headReceiptDigest: Opt(H),
  baseSpecHash: Opt(H),
  headSpecHash: Opt(H),
  toolchain: Opt(NE),
});
export type StatementImmutabilityPin = typeof StatementImmutabilityPin.Type;

export const StatementImmutabilityActualDigests = St({
  closureDigest: Opt(H),
  patchDigest: Opt(H),
});
export type StatementImmutabilityActualDigests =
  typeof StatementImmutabilityActualDigests.Type;

export const ImmutabilityStatementsInput = U([
  StatementInspectReport,
  A(StatementInspectReport),
  A(C.TheoremSignature),
]);
export type ImmutabilityStatementsInput =
  typeof ImmutabilityStatementsInput.Type;

export const StatementImmutabilityInput = St({
  schemaVersion: Opt(L(STATEMENT_IMMUTABILITY_SCHEMA_VERSION)),
  baseReceipt: U([C.VerificationReceipt, A(C.VerificationReceipt)]),
  headReceipt: U([C.VerificationReceipt, A(C.VerificationReceipt)]),
  baseStatements: Opt(ImmutabilityStatementsInput),
  headStatements: Opt(ImmutabilityStatementsInput),
  pinned: Opt(StatementImmutabilityPin),
  actualDigests: Opt(StatementImmutabilityActualDigests),
  allowedStandardAxioms: Opt(A(NE)),
});
export type StatementImmutabilityInput = typeof StatementImmutabilityInput.Type;

export const StatementImmutabilityVerdict = St({
  schemaVersion: L(STATEMENT_IMMUTABILITY_SCHEMA_VERSION),
  accepted: B,
  modulesCompared: A(NE),
  preservedTheorems: A(NE),
  addedTheorems: A(NE),
  strengthenedTheorems: A(NE),
  violations: A(StatementImmutabilityFinding),
  baseReceiptDigests: A(H),
  headReceiptDigests: A(H),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type StatementImmutabilityVerdict =
  typeof StatementImmutabilityVerdict.Type;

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
