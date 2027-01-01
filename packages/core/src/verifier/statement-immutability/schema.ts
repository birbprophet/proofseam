import * as S from "effect/Schema";

import * as C from "../../contract/index.ts";
import { StatementInspectReport } from "../statement-inspect.ts";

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

