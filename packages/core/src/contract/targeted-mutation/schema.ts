import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  isNonBlankWellFormed,
  NonBlankWellFormedString as NB,
} from "../seam-value.ts";
import { isConfinedPath } from "../source-glob.ts";
import { Nat, Sha256Digest as H, WellFormedText as Txt } from "../text.ts";

export const TARGETED_MUTATION_SCHEMA_VERSION = "targeted-mutation/1" as const;

export const MAX_TARGETED_MUTATION_SOURCE_CHARS = 1_048_576;
export const MAX_TARGETED_MUTATION_MUTANTS = 256;
export const MAX_TARGETED_MUTATION_DIAGNOSTICS = 128;
export const MAX_TARGETED_MUTATION_OUTPUT_CHARS = 262_144;
export const MAX_TARGETED_MUTATION_SYMBOL_LENGTH = 256;
export const MAX_TARGETED_MUTATION_ID_LENGTH = 128;
export const MAX_TARGETED_MUTATION_PATH_LENGTH = 1024;
export const MAX_TARGETED_MUTATION_JSON_CHARS =
  MAX_TARGETED_MUTATION_SOURCE_CHARS * 4;

export const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
const ID_RE = /^[A-Za-z0-9][A-Za-z0-9_.:/#-]*$/u;
const SYMBOL_RE =
  /^[A-Za-z_$][A-Za-z0-9_$]*(?:(?:\.|#|::)[A-Za-z_$][A-Za-z0-9_$]*)?$/u;
const ATTRIBUTION_RE = /^[A-Za-z0-9][A-Za-z0-9_.:/#-]*$/u;
const NUMERIC_LITERAL_STR_RE =
  /^-?(?:0[xX][0-9a-fA-F_]+|0[bB][01_]+|0[oO][0-7_]+|(?:0|[1-9][0-9_]*)(?:\.[0-9_]+)?(?:[eE][+-]?[0-9_]+)?)(?:n|[iu](?:8|16|32|64|128|size)|f(?:32|64))?$/u;

const isAsciiCtrl = Num.between({ minimum: 0x0000, maximum: 0x001f });
const isZeroWidth = Num.between({ minimum: 0x200b, maximum: 0x200f });
const isBidiCtrl = Num.between({ minimum: 0x202a, maximum: 0x202e });
const isInvisibleOp = Num.between({ minimum: 0x2060, maximum: 0x206f });

const hasInvisibleOrControl = (text: string): boolean => {
  for (let i = 0; i < text.length; i += 1) {
    const code = Option.getOrElse(Str.charCodeAt(i)(text), () => -1);
    if (
      isAsciiCtrl(code) ||
      code === 0x007f ||
      isZeroWidth(code) ||
      isBidiCtrl(code) ||
      isInvisibleOp(code) ||
      code === 0xfeff
    )
      return true;
  }
  return false;
};

export const isAttributionToken = (value: unknown): value is string =>
  isNonBlankWellFormed(value) &&
  value.length <= MAX_TARGETED_MUTATION_ID_LENGTH &&
  !hasInvisibleOrControl(value) &&
  Str.trim(value) === value &&
  ATTRIBUTION_RE.test(value);

export const isValidNumericLiteralString = (value: unknown): value is string =>
  isNonBlankWellFormed(value) &&
  Str.trim(value) === value &&
  NUMERIC_LITERAL_STR_RE.test(value);

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B, Union: U } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

const StrictInt = S.Int.check(
  S.makeFilter(
    (n: number) =>
      (Number.isSafeInteger(n) && !Object.is(n, -0)) ||
      "exitCode must be a safe integer (not -0)"
  )
);

export const MutationRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (p.length <= MAX_TARGETED_MUTATION_PATH_LENGTH &&
        !hasInvisibleOrControl(p) &&
        isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type MutationRepoPath = typeof MutationRepoPath.Type;

export const MutationId = NB.check(
  S.makeFilter(
    (id: string) =>
      (id.length <= MAX_TARGETED_MUTATION_ID_LENGTH &&
        !hasInvisibleOrControl(id) &&
        Str.trim(id) === id &&
        ID_RE.test(id)) ||
      "id must be a non-blank identifier without whitespace or wildcards"
  )
);
export type MutationId = typeof MutationId.Type;

export const MutationSymbol = NB.check(
  S.makeFilter(
    (sym: string) =>
      (sym.length <= MAX_TARGETED_MUTATION_SYMBOL_LENGTH &&
        !hasInvisibleOrControl(sym) &&
        Str.trim(sym) === sym &&
        SYMBOL_RE.test(sym)) ||
      "symbol must be a valid function or qualified method name"
  )
);
export type MutationSymbol = typeof MutationSymbol.Type;

export const MutationAttributionToken = NB.check(
  S.makeFilter(
    (tok: string) =>
      isAttributionToken(tok) ||
      "expectedInvariantId/expectedErrorCode must be a non-blank token without whitespace, control chars, or wildcards"
  )
);
export type MutationAttributionToken = typeof MutationAttributionToken.Type;

export const MutationLanguage = Lit([
  "typescript",
  "javascript",
  "rust",
  "auto",
]);
export type MutationLanguage = typeof MutationLanguage.Type;

export const MutationKind = Lit([
  "findReplace",
  "mutateFnBody",
  "flipGuard",
  "replaceNumericLiteral",
]);
export type MutationKind = typeof MutationKind.Type;

export const FlipGuardMode = Lit(["auto", "operator", "negate"]);
export type FlipGuardMode = typeof FlipGuardMode.Type;

export const NumericLiteralInput = U([
  S.Finite.check(
    S.makeFilter(
      (n: number) =>
        (Number.isFinite(n) && !Object.is(n, -0)) ||
        "numeric literal must be finite (use string for -0 or bigint)"
    )
  ),
  NB.check(
    S.makeFilter(
      (s: string) =>
        isValidNumericLiteralString(s) || "numeric literal string is malformed"
    )
  ),
]);
export type NumericLiteralInput = typeof NumericLiteralInput.Type;

const SafeText = Txt.check(
  S.makeFilter((s: string) => !Str.includes("\0")(s) || "NUL byte disallowed")
);

const NonBlankBody = NB.check(
  S.makeFilter((s: string) => !Str.includes("\0")(s) || "NUL byte disallowed")
);

const commonMutantFields = {
  id: MutationId,
  file: MutationRepoPath,
  language: Opt(MutationLanguage),
  expectCompileError: Opt(B),
  expectedInvariantId: Opt(MutationAttributionToken),
  expectedErrorCode: Opt(MutationAttributionToken),
};

export const MutateFnBodyEntry = St({
  ...commonMutantFields,
  kind: L("mutateFnBody"),
  symbol: MutationSymbol,
  body: NonBlankBody,
});
export type MutateFnBodyEntry = typeof MutateFnBodyEntry.Type;

export const FlipGuardEntry = St({
  ...commonMutantFields,
  kind: L("flipGuard"),
  symbol: MutationSymbol,
  occurrence: Opt(StrictNat),
  mode: Opt(FlipGuardMode),
});
export type FlipGuardEntry = typeof FlipGuardEntry.Type;

export const ReplaceNumericLiteralEntry = St({
  ...commonMutantFields,
  kind: L("replaceNumericLiteral"),
  symbol: MutationSymbol,
  from: NumericLiteralInput,
  to: NumericLiteralInput,
  occurrence: Opt(StrictNat),
});
export type ReplaceNumericLiteralEntry = typeof ReplaceNumericLiteralEntry.Type;

export const FindReplaceEntry = St({
  ...commonMutantFields,
  kind: Opt(L("findReplace")),
  find: S.NonEmptyString.check(
    S.makeFilter((s: string) => !Str.includes("\0")(s) || "NUL byte disallowed")
  ),
  replace: SafeText,
});
export type FindReplaceEntry = typeof FindReplaceEntry.Type;

export const TargetedMutationEntry = U([
  MutateFnBodyEntry,
  FlipGuardEntry,
  ReplaceNumericLiteralEntry,
  FindReplaceEntry,
]);
export type TargetedMutationEntry = typeof TargetedMutationEntry.Type;

export const TargetedMutationSource = St({
  path: MutationRepoPath,
  content: S.NullOr(S.String),
});
export type TargetedMutationSource = typeof TargetedMutationSource.Type;

export const MutationKillObservation = St({
  id: MutationId,
  exitCode: StrictInt,
  output: Opt(S.String),
  observedInvariantIds: Opt(A(MutationAttributionToken)),
  observedErrorCodes: Opt(A(MutationAttributionToken)),
  compileError: Opt(B),
  setupError: Opt(B),
  timedOut: Opt(B),
});
export type MutationKillObservation = typeof MutationKillObservation.Type;

export const TargetedMutationInput = St({
  schemaVersion: L(TARGETED_MUTATION_SCHEMA_VERSION),
  mutants: A(TargetedMutationEntry),
  sources: Opt(A(TargetedMutationSource)),
  observations: Opt(A(MutationKillObservation)),
});
export type TargetedMutationInput = typeof TargetedMutationInput.Type;

export const MutationKillStatus = Lit([
  "KILLED",
  "SURVIVED",
  "WRONG_KILL",
  "MASKED_KILL",
  "TIMED_OUT",
  "COMPILE_OR_SETUP_ERROR",
  "UNRUN",
]);
export type MutationKillStatus = typeof MutationKillStatus.Type;

export const TargetedMutationViolationCode = Lit([
  "invalid-input",
  "prototype-pollution",
  "oversized-input",
  "duplicate-id",
  "empty-mutants",
  "invalid-attribution-spec",
  "unresolved-source",
  "unsupported-language",
  "source-parse-error",
  "target-missing",
  "target-ambiguous",
  "target-not-function",
  "occurrence-out-of-range",
  "noop-mutation",
  "mutation-parse-error",
  "mutant-survived",
  "wrong-kill",
  "masked-kill",
  "compile-or-setup-error",
  "timed-out",
  "generic-shared-crash",
  "duplicate-observation",
  "unmatched-observation",
  "mutant-unrun",
  "duplicate-source-path",
]);
export type TargetedMutationViolationCode =
  typeof TargetedMutationViolationCode.Type;

export const ReplacementSpan = St({
  start: StrictNat,
  end: StrictNat,
});
export type ReplacementSpan = typeof ReplacementSpan.Type;

export const AppliedMutationResult = St({
  id: MutationId,
  file: MutationRepoPath,
  kind: MutationKind,
  symbol: Opt(S.String),
  applied: B,
  language: MutationLanguage,
  mutatedSource: Opt(S.String),
  replacementSpan: Opt(ReplacementSpan),
  errorCode: Opt(TargetedMutationViolationCode),
  errorMessage: Opt(S.String),
});
export type AppliedMutationResult = typeof AppliedMutationResult.Type;

export const KillAttributionResult = St({
  id: MutationId,
  status: MutationKillStatus,
  killed: B,
  expectedInvariantId: Opt(S.String),
  expectedErrorCode: Opt(S.String),
  observedInvariantIds: A(S.String),
  observedErrorCodes: A(S.String),
  reason: S.String,
});
export type KillAttributionResult = typeof KillAttributionResult.Type;

export const TargetedMutationFinding = St({
  code: TargetedMutationViolationCode,
  target: S.String,
  file: Opt(S.String),
  message: S.String,
});
export type TargetedMutationFinding = typeof TargetedMutationFinding.Type;

export const TargetedMutationTotals = St({
  mutants: StrictNat,
  applied: StrictNat,
  killed: StrictNat,
  survived: StrictNat,
  wrongKills: StrictNat,
  maskedKills: StrictNat,
  compileOrSetupErrors: StrictNat,
  timedOut: StrictNat,
  unrun: StrictNat,
});
export type TargetedMutationTotals = typeof TargetedMutationTotals.Type;

export const TargetedMutationVerdict = St({
  schemaVersion: L(TARGETED_MUTATION_SCHEMA_VERSION),
  accepted: B,
  totals: TargetedMutationTotals,
  mutations: A(AppliedMutationResult),
  attributions: A(KillAttributionResult),
  violations: A(TargetedMutationFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type TargetedMutationVerdict = typeof TargetedMutationVerdict.Type;

const sortedUnique = (xs: Iterable<string>): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe([...xs]), Order.String);

const resolveLanguage = (
  file: string,
  declared?: MutationLanguage
): "typescript" | "javascript" | "rust" | undefined => {
  if (declared !== undefined && declared !== "auto") return declared;
  const lower = Str.toLowerCase(file);
  if (Str.endsWith(".rs")(lower)) return "rust";
  if (/\.[cm]?tsx?$/u.test(lower)) return "typescript";
  if (/\.[cm]?jsx?$/u.test(lower)) return "javascript";
  return undefined;
};

const entryKindOf = (entry: TargetedMutationEntry): MutationKind =>
  entry.kind ?? "findReplace";

export interface NormalizedNumeric {
  readonly kind: "int" | "bigint" | "float";
  readonly intValue?: bigint;
  readonly floatValue?: number;
  readonly suffix: string;
  readonly raw: string;
}

export interface ReplacementEdit {
  readonly span: ReplacementSpan;
  readonly text: string;
}

const RUST_NUM_SUFFIX_RE =
  /^(.*?)(?:([iu](?:8|16|32|64|128|size)|f(?:32|64)))$/u;

const RUST_INT_SUFFIX_RE = /^(.*?)([iu](?:8|16|32|64|128|size))$/u;

const parseNormalizedNumeric = (
  input: NumericLiteralInput,
  language?: "typescript" | "javascript" | "rust"
): NormalizedNumeric | undefined => {
  if (typeof input === "number") {
    if (!Number.isFinite(input) || Object.is(input, -0)) return undefined;
    if (Number.isSafeInteger(input))
      return {
        kind: "int",
        intValue: BigInt(input),
        suffix: "",
        raw: String(input),
      };
    return {
      kind: "float",
      floatValue: input,
      suffix: "",
      raw: String(input),
    };
  }
  const raw = Str.trim(input);
  if (!NUMERIC_LITERAL_STR_RE.test(raw)) return undefined;
  const negative = Str.startsWith("-")(raw);
  const unsigned = negative ? Str.slice(1)(raw) : raw;
  const isJs = language === "javascript" || language === "typescript";

  if (Str.endsWith("n")(unsigned)) {
    if (language === "rust") return undefined;
    const body = Str.replaceAll("_", "")(Str.slice(0, -1)(unsigned));
    try {
      const mag = BigInt(body);
      return {
        kind: "bigint",
        intValue: negative ? -mag : mag,
        suffix: "n",
        raw,
      };
    } catch {
      return undefined;
    }
  }

  if (/^0[xXbBoO]/u.test(unsigned)) {
    const intMatch = isJs ? null : RUST_INT_SUFFIX_RE.exec(unsigned);
    const suffix = intMatch?.[2] ?? "";
    const core = Str.replaceAll("_", "")(intMatch?.[1] ?? unsigned);
    try {
      const mag = BigInt(core);
      return {
        kind: "int",
        intValue: negative ? -mag : mag,
        suffix,
        raw,
      };
    } catch {
      return undefined;
    }
  }

  const rustMatch = isJs ? null : RUST_NUM_SUFFIX_RE.exec(unsigned);
  if (isJs && /[iuf]/u.test(Str.replace(/[eE][+-]?[0-9_]+$/u, "")(unsigned)))
    return undefined;
  const suffix = rustMatch?.[2] ?? "";
  const core = Str.replaceAll("_", "")(rustMatch?.[1] ?? unsigned);
  const isFloat =
    Str.includes(".")(core) ||
    Str.includes("e")(core) ||
    Str.includes("E")(core) ||
    Str.startsWith("f")(suffix);
  if (isFloat) {
    const num = Number(negative ? `-${core}` : core);
    if (!Number.isFinite(num)) return undefined;
    return {
      kind: "float",
      floatValue: num,
      suffix,
      raw,
    };
  }
  try {
    const mag = BigInt(core);
    return {
      kind: "int",
      intValue: negative ? -mag : mag,
      suffix,
      raw,
    };
  } catch {
    return undefined;
  }
};

const spliceSpan = (
  source: string,
  span: ReplacementSpan,
  text: string
): string =>
  `${Str.slice(0, span.start)(source)}${text}${Str.slice(span.end)(source)}`;

const makeFailedApply = (
  entry: TargetedMutationEntry,
  language: MutationLanguage,
  errorCode: TargetedMutationViolationCode,
  errorMessage: string
): AppliedMutationResult => ({
  id: entry.id,
  file: entry.file,
  kind: entryKindOf(entry),
  ...("symbol" in entry ? { symbol: entry.symbol } : {}),
  applied: false,
  language,
  errorCode,
  errorMessage,
});

export const schemaOps = {
  entryKindOf,
  makeFailedApply,
  parseNormalizedNumeric,
  resolveLanguage,
  sortedUnique,
  spliceSpan,
};
