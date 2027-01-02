import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import type { StatementInspectReport } from "../statement-inspect.ts";
import {
  STATEMENT_IMMUTABILITY_SCHEMA_VERSION,
  type StatementImmutabilityFinding,
  type StatementImmutabilityVerdict,
  type StatementImmutabilityViolationCode,
} from "./schema.ts";

export const NON_VACUITY_RANK: Readonly<Record<C.VacuityStatus, number>> = {
  vacuous: 0,
  unwitnessed: 1,
  witnessed: 2,
  unconditioned: 3,
};

export const SURFACE_STATUS_RANK: Readonly<Record<C.SurfaceStatus, number>> = {
  inconclusive: 0,
  unverified: 1,
  assumed: 2,
  proven: 3,
};

export const BACKEND_RANK: Readonly<Record<C.VerifierBackendKind, number>> = {
  lean4: 1,
  "independent-kernel": 2,
};

export const sortUniqueStrings = (xs: ReadonlyArray<string>): Array<string> =>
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

export const buildVerdict = (input: {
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

export const specHashSetDigest = (
  receipts: ReadonlyArray<C.VerificationReceipt>
): string => {
  const first = receipts[0];
  if (receipts.length === 1 && first !== undefined) return first.specHash;
  const sorted = Arr.sortWith(receipts, (r) => r.moduleName, Order.String);
  return C.digestOf("spec-hash-set/1", [
    Arr.map(sorted, (r) => [r.moduleName, r.specHash]),
  ]);
};

export const verdictOps = {
  failSingle,
  isStrictSubset,
  nonStandardAxiomsOf,
};
