import * as S from "effect/Schema";

const NON_NEG_DEC_RE = /^(?:0|[1-9]\d*)$/u;
const NonNegDecimal = S.NonEmptyString.check(S.isPattern(NON_NEG_DEC_RE));

export const ArithDiffOp = S.Literals([
  "add",
  "sub",
  "mul",
  "div",
  "ceil_div",
  "bps_floor",
  "bps_ceil",
  "bps_round",
]);
export type ArithDiffOp = typeof ArithDiffOp.Type;

export const ArithDiffMode = S.Literals(["wrap", "sat", "chk", "panic"]);
export type ArithDiffMode = typeof ArithDiffMode.Type;

export const ArithDiffWidth = S.Literals([2, 4, 64]);
export type ArithDiffWidth = typeof ArithDiffWidth.Type;

export const ArithDiffSemantic = S.Literals(["bounded", "unbounded-nat"]);
export type ArithDiffSemantic = typeof ArithDiffSemantic.Type;

export const ArithDiffVector = S.Struct({
  op: ArithDiffOp,
  mode: ArithDiffMode,
  width: ArithDiffWidth,
  a: NonNegDecimal,
  b: NonNegDecimal,
});
export type ArithDiffVector = typeof ArithDiffVector.Type;

export const ArithDiffMismatchKind = S.Literals([
  "overflow-nat-vs-u64",
  "underflow-nat-vs-u64",
  "div-by-zero-mismatch",
  "tolerance-exceeded",
  "value-mismatch",
  "none-vs-some",
  "panic-mismatch",
]);
export type ArithDiffMismatchKind = typeof ArithDiffMismatchKind.Type;

export const ArithDiffMismatch = S.Struct({
  index: S.Int,
  vector: ArithDiffVector,
  leanValue: S.String,
  rustValue: S.String,
  kind: ArithDiffMismatchKind,
  delta: S.optionalKey(S.String),
});
export type ArithDiffMismatch = typeof ArithDiffMismatch.Type;

export const LeanRustArithDiffReport = S.Struct({
  ok: S.Boolean,
  totalVectors: S.Int,
  matchedVectors: S.Int,
  toleranceUnits: S.Int,
  overflowDivergences: S.Int,
  mismatches: S.Array(ArithDiffMismatch),
  error: S.optionalKey(S.String),
});
export type LeanRustArithDiffReport = typeof LeanRustArithDiffReport.Type;

export const MAX_U64 = (1n << 64n) - 1n;

export const maxForWidth = (width: ArithDiffWidth): bigint => {
  if (width === 2) return 3n;
  if (width === 4) return 15n;
  return MAX_U64;
};

export const isValidArithToken = (token: string): boolean =>
  token === "none" || token === "panic" || NON_NEG_DEC_RE.test(token);

export const isDecimal = (token: string): boolean => NON_NEG_DEC_RE.test(token);
