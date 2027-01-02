import * as S from "effect/Schema";

export const DEFAULT_ALLOWED_AXIOMS = [
  "propext",
  "Classical.choice",
  "Quot.sound",
] as const;

export const LeanRootAuditErrorCode = S.Literals([
  "missing-proof-root",
  "empty-proof-root",
  "missing-lakefile",
  "symlink-rejected",
  "invalid-utf8",
  "forbidden-token",
  "lake-build-failed",
  "lake-warning",
  "print-axioms-failed",
  "forbidden-axiom",
  "disallowed-axiom",
  "missing-theorem",
  "non-local-theorem",
  "not-a-theorem",
  "protocol-error",
  "timeout",
]);
export type LeanRootAuditErrorCode = typeof LeanRootAuditErrorCode.Type;

export const LeanSourceFinding = S.Struct({
  path: S.String,
  line: S.Int,
  token: S.String,
});
export type LeanSourceFinding = typeof LeanSourceFinding.Type;

export const TheoremAxiomsEntry = S.Struct({
  theorem: S.String,
  axioms: S.Array(S.String),
});
export type TheoremAxiomsEntry = typeof TheoremAxiomsEntry.Type;

export const LeanProofRootAuditReport = S.Struct({
  ok: S.Boolean,
  rootDir: S.String,
  aeneasImports: S.Array(S.String),
  scannedFiles: S.Int,
  buildArgs: S.Array(S.String),
  theoremAxioms: S.Array(TheoremAxiomsEntry),
  findings: S.Array(LeanSourceFinding),
  errorCode: S.optionalKey(LeanRootAuditErrorCode),
  error: S.optionalKey(S.String),
});
export type LeanProofRootAuditReport = typeof LeanProofRootAuditReport.Type;

export const LEAN_IDENT_RE =
  /^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/u;
