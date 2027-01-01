import { parse, type ParserOptions, type ParserPlugin } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  isNonBlankWellFormed,
  isPlainRecord,
  NonBlankWellFormedString as NB,
  type SeamRec,
} from "./seam-value.ts";
import { isConfinedPath } from "./source-glob.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  strict,
  WellFormedText as Txt,
} from "./text.ts";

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

const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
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

const findingSortKey = (f: TargetedMutationFinding): string =>
  canonicalJson([f.code, f.target, f.file ?? "", f.message]);

const collectForbiddenKeys = (
  value: unknown,
  out: Set<string>,
  depth = 0
): void => {
  if (depth > 64 || value === null || typeof value !== "object") return;
  if (Arr.isArray(value)) {
    for (const item of value) {
      collectForbiddenKeys(item, out, depth + 1);
    }
    return;
  }
  if (!isPlainRecord(value)) return;
  const keys = Arr.sort(Rec.keys(value), Order.String);
  for (const key of keys) {
    if (FORBIDDEN_KEYS.has(key)) out.add(key);
    collectForbiddenKeys(value[key], out, depth + 1);
  }
};

const findForbiddenKeysSorted = (value: unknown): ReadonlyArray<string> => {
  const found = new Set<string>();
  collectForbiddenKeys(value, found, 0);
  return sortedUnique(found);
};

const canonicalizeObjectKeys = (value: unknown, depth = 0): unknown => {
  if (depth > 64 || value === null || typeof value !== "object") return value;
  if (Arr.isArray(value))
    return Arr.map(value, (item) => canonicalizeObjectKeys(item, depth + 1));
  if (!isPlainRecord(value)) return value;
  const out: SeamRec = {};
  const keys = Arr.sort(Rec.keys(value), Order.String);
  for (const key of keys) {
    Object.defineProperty(out, key, {
      value: canonicalizeObjectKeys(value[key], depth + 1),
      enumerable: true,
      configurable: true,
      writable: true,
    });
  }
  return out;
};

const EMPTY_TOTALS: TargetedMutationTotals = {
  mutants: 0,
  applied: 0,
  killed: 0,
  survived: 0,
  wrongKills: 0,
  maskedKills: 0,
  compileOrSetupErrors: 0,
  timedOut: 0,
  unrun: 0,
};

const buildVerdict = (input: {
  readonly totals: TargetedMutationTotals;
  readonly mutations: ReadonlyArray<AppliedMutationResult>;
  readonly attributions: ReadonlyArray<KillAttributionResult>;
  readonly violations: ReadonlyArray<TargetedMutationFinding>;
}): TargetedMutationVerdict => {
  const mutations = kit.sortBy(input.mutations, (m) => m.id);
  const attributions = kit.sortBy(input.attributions, (a) => a.id);
  const violations = Arr.take(
    kit.sortBy(input.violations, findingSortKey),
    MAX_TARGETED_MUTATION_DIAGNOSTICS
  );
  const accepted = violations.length === 0;
  return {
    schemaVersion: TARGETED_MUTATION_SCHEMA_VERSION,
    accepted,
    totals: input.totals,
    mutations,
    attributions,
    violations,
    verdictDigest: digestOf("targeted-mutation-verdict/1", [
      TARGETED_MUTATION_SCHEMA_VERSION,
      accepted,
      canonicalJson({ ...input.totals }),
      Arr.map(mutations, (m) => [
        m.id,
        m.file,
        m.kind,
        m.symbol ?? null,
        m.applied,
        m.language,
        m.mutatedSource ?? null,
        m.replacementSpan === undefined
          ? null
          : [m.replacementSpan.start, m.replacementSpan.end],
        m.errorCode ?? null,
        m.errorMessage ?? null,
      ]),
      Arr.map(attributions, (a) => [
        a.id,
        a.status,
        a.killed,
        a.expectedInvariantId ?? null,
        a.expectedErrorCode ?? null,
        [...a.observedInvariantIds],
        [...a.observedErrorCodes],
        a.reason,
      ]),
      Arr.map(violations, (f) => [f.code, f.target, f.file ?? null, f.message]),
    ]),
  };
};

export const refuseTargetedMutationWithCode = (input: {
  readonly message: string;
  readonly code: TargetedMutationViolationCode;
}): TargetedMutationVerdict =>
  buildVerdict({
    totals: EMPTY_TOTALS,
    mutations: [],
    attributions: [],
    violations: [
      { code: input.code, target: "<input>", message: input.message },
    ],
  });

export const refuseTargetedMutation = (
  message: string
): TargetedMutationVerdict =>
  refuseTargetedMutationWithCode({ message, code: "invalid-input" });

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

interface NormalizedNumeric {
  readonly kind: "int" | "bigint" | "float";
  readonly intValue?: bigint;
  readonly floatValue?: number;
  readonly suffix: string;
  readonly raw: string;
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

const numericsMatch = (a: NormalizedNumeric, b: NormalizedNumeric): boolean => {
  if (a.kind === "bigint" || b.kind === "bigint")
    return a.kind === b.kind && a.intValue === b.intValue;
  if (a.kind === "int" && b.kind === "int") return a.intValue === b.intValue;
  const fa = a.kind === "float" ? a.floatValue : Number(a.intValue);
  const fb = b.kind === "float" ? b.floatValue : Number(b.intValue);
  if (fa === undefined || fb === undefined) return false;
  return Object.is(fa, fb) || fa === fb;
};

const literalMatchesFrom = (
  lit: NormalizedNumeric,
  from: NormalizedNumeric
): boolean =>
  (from.suffix === "" || lit.suffix === from.suffix) &&
  numericsMatch(lit, from);

const FLIP_OP = new Map<string, string>([
  ["<", ">="],
  [">=", "<"],
  ["<=", ">"],
  [">", "<="],
  ["===", "!=="],
  ["!==", "==="],
  ["==", "!="],
  ["!=", "=="],
  ["&&", "||"],
  ["||", "&&"],
]);

const isJsWs = (ch: string): boolean =>
  ch === " " ||
  ch === "\t" ||
  ch === "\n" ||
  ch === "\r" ||
  ch === "\f" ||
  ch === "\v" ||
  ch === "\u00a0" ||
  ch === "\ufeff";

const skipJsTrivia = (src: string, start: number, limit: number): number => {
  let i = start;
  while (i < limit) {
    const ch = src[i] ?? "";
    if (isJsWs(ch)) {
      i += 1;
      continue;
    }
    const two = Str.slice(i, i + 2)(src);
    if (two === "//") {
      i += 2;
      while (i < limit && src[i] !== "\n" && src[i] !== "\r") i += 1;
      continue;
    }
    if (two === "/*") {
      i += 2;
      while (i + 1 < limit && Str.slice(i, i + 2)(src) !== "*/") i += 1;
      i = i + 1 < limit ? i + 2 : limit;
      continue;
    }
    break;
  }
  return i;
};

const findOperatorSpan = (
  src: string,
  leftEnd: number,
  rightStart: number,
  op: string
): ReplacementSpan | undefined => {
  let i = leftEnd;
  while (i < rightStart) {
    i = skipJsTrivia(src, i, rightStart);
    if (i >= rightStart) return undefined;
    if (Str.startsWith(op, i)(src)) return { start: i, end: i + op.length };
    i += 1;
  }
  return undefined;
};

const jsParserOptions = (
  file: string,
  language: "typescript" | "javascript"
): ParserOptions => {
  const lower = Str.toLowerCase(file);
  const isJsx = Str.endsWith(".jsx")(lower) || Str.endsWith(".tsx")(lower);
  const isCjs = Str.endsWith(".cjs")(lower) || Str.endsWith(".cts")(lower);
  const plugins: Array<ParserPlugin> = ["decorators-legacy"];
  if (isJsx) plugins.push("jsx");
  if (language === "typescript") plugins.push("typescript");
  return {
    sourceType: isCjs ? "commonjs" : "module",
    errorRecovery: true,
    createParenthesizedExpressions: true,
    attachComment: false,
    plugins,
  };
};

type JsAstVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | RegExp
  | ReadonlyArray<JsAstVal>
  | { readonly [key: string]: JsAstVal };

interface JsAstNode {
  readonly type: string;
  readonly start?: number | null;
  readonly end?: number | null;
  readonly [key: string]: JsAstVal;
}

const bySpanStart = Order.mapInput(
  Order.Number,
  (e: ReplacementEdit) => e.span.start
);

const isJsNode = (v: unknown): v is JsAstNode =>
  typeof v === "object" &&
  v !== null &&
  !Arr.isArray(v) &&
  "type" in v &&
  typeof v.type === "string";

const nodeSpan = (node: JsAstNode): ReplacementSpan | undefined =>
  typeof node.start === "number" && typeof node.end === "number"
    ? { start: node.start, end: node.end }
    : undefined;

const unwrapExpr = (node: unknown): JsAstNode | undefined => {
  let cur = isJsNode(node) ? node : undefined;
  while (
    cur !== undefined &&
    (cur.type === "ParenthesizedExpression" ||
      cur.type === "TSAsExpression" ||
      cur.type === "TSSatisfiesExpression" ||
      cur.type === "TSNonNullExpression" ||
      cur.type === "TSTypeAssertion")
  ) {
    const inner = cur["expression"];
    cur = isJsNode(inner) ? inner : undefined;
  }
  return cur;
};

const isFunctionNode = (node: JsAstNode | undefined): node is JsAstNode =>
  node !== undefined &&
  (node.type === "FunctionDeclaration" ||
    node.type === "FunctionExpression" ||
    node.type === "ArrowFunctionExpression" ||
    node.type === "ObjectMethod" ||
    node.type === "ClassMethod" ||
    node.type === "ClassPrivateMethod");

const keyNameOf = (key: unknown): string | undefined => {
  if (!isJsNode(key)) return undefined;
  if (key.type === "Identifier" && typeof key["name"] === "string")
    return key["name"];
  if (key.type === "StringLiteral" && typeof key["value"] === "string")
    return key["value"];
  return undefined;
};

const SKIP_JS_KEYS = new Set([
  "loc",
  "start",
  "end",
  "extra",
  "leadingComments",
  "trailingComments",
  "innerComments",
  "typeAnnotation",
  "typeParameters",
  "returnType",
  "superTypeParameters",
  "typeArguments",
  "implements",
]);

const SKIP_JS_TYPE_NODES = new Set([
  "TSTypeAliasDeclaration",
  "TSInterfaceDeclaration",
  "TSTypeAnnotation",
  "TSTypeParameterDeclaration",
  "TSTypeParameterInstantiation",
  "TSTypeReference",
  "TSDeclareFunction",
  "TSMethodSignature",
  "TSPropertySignature",
  "TSTypeLiteral",
  "TSAsExpression",
]);

const parseSymbolSelector = (
  symbol: string
): { readonly owner?: string; readonly name: string } => {
  for (const sep of ["::", ".", "#"] as const) {
    const idx = Str.indexOf(sep)(symbol);
    if (Option.isSome(idx)) {
      return {
        owner: Str.slice(0, idx.value)(symbol),
        name: Str.slice(idx.value + sep.length)(symbol),
      };
    }
  }
  return { name: symbol };
};

interface JsFnTarget {
  readonly fnNode: JsAstNode;
  readonly bodyNode: JsAstNode;
  readonly isConciseArrow: boolean;
}

const resolvedKeyNameOf = (node: JsAstNode): string | undefined => {
  const key = node["key"];
  if (node["computed"] === true) {
    if (
      isJsNode(key) &&
      key.type === "StringLiteral" &&
      typeof key["value"] === "string"
    )
      return key["value"];
    return undefined;
  }
  return keyNameOf(key);
};

const NESTED_JS_SCOPE_NODES = new Set([
  "FunctionDeclaration",
  "FunctionExpression",
  "ArrowFunctionExpression",
  "ObjectMethod",
  "ClassMethod",
  "ClassPrivateMethod",
  "StaticBlock",
]);

const FLIP_OP_PREC: ReadonlyMap<string, number> = new Map([
  ["||", 1],
  ["&&", 2],
  ["==", 3],
  ["!=", 3],
  ["===", 3],
  ["!==", 3],
  ["<", 4],
  ["<=", 4],
  [">", 4],
  [">=", 4],
]);

const OP_PREC: ReadonlyMap<string, number> = new Map([
  ["??", 0],
  ["||", 1],
  ["&&", 2],
  ["|", 2.1],
  ["^", 2.2],
  ["&", 2.3],
  ["==", 3],
  ["!=", 3],
  ["===", 3],
  ["!==", 3],
  ["<", 4],
  ["<=", 4],
  [">", 4],
  [">=", 4],
  ["in", 4],
  ["instanceof", 4],
  ["<<", 5],
  [">>", 5],
  [">>>", 5],
  ["+", 6],
  ["-", 6],
  ["*", 7],
  ["/", 7],
  ["%", 7],
  ["**", 8],
]);

const needsFlipParens = (
  parent: JsAstNode | undefined,
  flippedOp: string
): boolean => {
  if (parent === undefined || parent.type === "ParenthesizedExpression")
    return false;
  if (
    parent.type === "UnaryExpression" ||
    parent.type === "MemberExpression" ||
    parent.type === "OptionalMemberExpression" ||
    parent.type === "CallExpression" ||
    parent.type === "OptionalCallExpression" ||
    parent.type === "NewExpression" ||
    parent.type === "AwaitExpression" ||
    parent.type === "TaggedTemplateExpression"
  )
    return true;
  if (
    parent.type === "BinaryExpression" ||
    parent.type === "LogicalExpression"
  ) {
    const pOp =
      typeof parent["operator"] === "string" ? parent["operator"] : "";
    if (pOp === "??" && (flippedOp === "&&" || flippedOp === "||")) return true;
    const fPrec = FLIP_OP_PREC.get(flippedOp);
    const pPrec = OP_PREC.get(pOp);
    if (fPrec !== undefined && pPrec !== undefined && fPrec < pPrec)
      return true;
  }
  return false;
};

const jsNodeKeys = (node: JsAstNode): ReadonlyArray<string> =>
  Arr.map(Rec.toEntries(node), ([k]) => k);

const findNodePath = (
  root: unknown,
  target: JsAstNode,
  path: Array<string | number> = []
): ReadonlyArray<string | number> | undefined => {
  if (root === target) return path;
  if (Arr.isArray(root)) {
    for (let i = 0; i < root.length; i += 1) {
      const hit = findNodePath(root[i], target, [...path, i]);
      if (hit !== undefined) return hit;
    }
    return undefined;
  }
  if (!isJsNode(root)) return undefined;
  for (const k of Arr.sort(jsNodeKeys(root), Order.String)) {
    if (SKIP_JS_KEYS.has(k)) continue;
    const hit = findNodePath(root[k], target, [...path, k]);
    if (hit !== undefined) return hit;
  }
  return undefined;
};

const astMatchesOutsidePath = (
  orig: unknown,
  mut: unknown,
  targetPath: ReadonlyArray<string | number>,
  depth = 0
): boolean => {
  if (depth === targetPath.length) return true;
  if (orig === mut) return true;
  if (Arr.isArray(orig) || Arr.isArray(mut)) {
    if (!Arr.isArray(orig) || !Arr.isArray(mut)) return false;
    if (orig.length !== mut.length) return false;
    const nextIdx = targetPath[depth];
    for (let i = 0; i < orig.length; i += 1) {
      if (i === nextIdx) {
        if (!astMatchesOutsidePath(orig[i], mut[i], targetPath, depth + 1))
          return false;
      } else if (!astEqual(orig[i], mut[i])) {
        return false;
      }
    }
    return true;
  }
  if (isJsNode(orig) && isJsNode(mut)) {
    if (orig.type !== mut.type) return false;
    const keysA = Arr.sort(
      Arr.filter(jsNodeKeys(orig), (k) => !SKIP_JS_KEYS.has(k)),
      Order.String
    );
    const keysB = Arr.sort(
      Arr.filter(jsNodeKeys(mut), (k) => !SKIP_JS_KEYS.has(k)),
      Order.String
    );
    if (keysA.length !== keysB.length) return false;
    const nextKey = targetPath[depth];
    for (let i = 0; i < keysA.length; i += 1) {
      const k = keysA[i];
      if (k === undefined || k !== keysB[i]) return false;
      if (k === nextKey) {
        if (!astMatchesOutsidePath(orig[k], mut[k], targetPath, depth + 1))
          return false;
      } else if (!astEqual(orig[k], mut[k])) {
        return false;
      }
    }
    return true;
  }
  return Object.is(orig, mut);
};

const astEqual = (a: unknown, b: unknown): boolean => {
  if (a === b) return true;
  if (Arr.isArray(a) || Arr.isArray(b)) {
    if (!Arr.isArray(a) || !Arr.isArray(b) || a.length !== b.length)
      return false;
    for (let i = 0; i < a.length; i += 1) {
      if (!astEqual(a[i], b[i])) return false;
    }
    return true;
  }
  if (isJsNode(a) && isJsNode(b)) {
    if (a.type !== b.type) return false;
    const keysA = Arr.sort(
      Arr.filter(jsNodeKeys(a), (k) => !SKIP_JS_KEYS.has(k)),
      Order.String
    );
    const keysB = Arr.sort(
      Arr.filter(jsNodeKeys(b), (k) => !SKIP_JS_KEYS.has(k)),
      Order.String
    );
    if (keysA.length !== keysB.length) return false;
    for (let i = 0; i < keysA.length; i += 1) {
      const k = keysA[i];
      if (k === undefined || k !== keysB[i]) return false;
      if (!astEqual(a[k], b[k])) return false;
    }
    return true;
  }
  return Object.is(a, b);
};

const findJsTargets = (
  program: JsAstNode,
  symbol: string
): {
  readonly matches: ReadonlyArray<JsFnTarget>;
  readonly nonFunctionHits: number;
} => {
  const selector = parseSymbolSelector(symbol);
  const matches: Array<JsFnTarget> = [];
  let nonFunctionHits = 0;

  const recordFn = (fn: JsAstNode) => {
    const body = isJsNode(fn["body"]) ? fn["body"] : undefined;
    if (body === undefined) return;
    matches.push({
      fnNode: fn,
      bodyNode: body,
      isConciseArrow:
        fn.type === "ArrowFunctionExpression" && body.type !== "BlockStatement",
    });
  };

  const nameMatches = (owner: string | undefined, name: string | undefined) => {
    if (name !== selector.name) return false;
    if (selector.owner !== undefined) return owner === selector.owner;
    return true;
  };

  const walk = (node: unknown, owner: string | undefined): void => {
    if (Arr.isArray(node)) {
      for (const child of node) walk(child, owner);
      return;
    }
    if (!isJsNode(node)) return;
    if (
      node.type === "TSTypeAliasDeclaration" ||
      node.type === "TSInterfaceDeclaration" ||
      node.type === "TSDeclareFunction"
    )
      return;

    if (node.type === "FunctionDeclaration") {
      const fnName = keyNameOf(node["id"]);
      if (selector.owner === undefined && nameMatches(owner, fnName)) {
        recordFn(node);
      }
      walk(node["body"], fnName ?? owner);
      return;
    }

    if (node.type === "ClassDeclaration" || node.type === "ClassExpression") {
      const className = keyNameOf(node["id"]);
      if (selector.owner === undefined && nameMatches(owner, className)) {
        nonFunctionHits += 1;
      }
      walk(node["body"], className ?? owner);
      return;
    }

    if (
      node.type === "ClassMethod" ||
      node.type === "ClassPrivateMethod" ||
      node.type === "ObjectMethod"
    ) {
      const mName = resolvedKeyNameOf(node);
      if (nameMatches(owner, mName)) recordFn(node);
      walk(node["body"], owner);
      return;
    }

    if (node.type === "ClassProperty" || node.type === "PropertyDefinition") {
      const pName = resolvedKeyNameOf(node);
      const init = unwrapExpr(node["value"]);
      if (nameMatches(owner, pName)) {
        if (isFunctionNode(init)) recordFn(init);
        else nonFunctionHits += 1;
      }
      if (init !== undefined) walk(init, owner);
      return;
    }

    if (node.type === "VariableDeclarator") {
      const vName = keyNameOf(node["id"]);
      const init = unwrapExpr(node["init"]);
      if (init !== undefined && init.type === "ObjectExpression") {
        if (selector.owner === undefined && nameMatches(owner, vName))
          nonFunctionHits += 1;
        walk(init, vName ?? owner);
        return;
      }
      if (nameMatches(owner, vName)) {
        if (isFunctionNode(init)) recordFn(init);
        else nonFunctionHits += 1;
      }
      if (init !== undefined) walk(init, vName ?? owner);
      return;
    }

    if (node.type === "ObjectProperty") {
      const pName = resolvedKeyNameOf(node);
      const val = unwrapExpr(node["value"]);
      if (nameMatches(owner, pName)) {
        if (isFunctionNode(val)) recordFn(val);
        else nonFunctionHits += 1;
      }
      if (val !== undefined) walk(val, owner);
      return;
    }

    if (node.type === "TSEnumDeclaration") {
      const enumName = keyNameOf(node["id"]);
      if (selector.owner === undefined && nameMatches(owner, enumName))
        nonFunctionHits += 1;
      return;
    }

    for (const [k, v] of Rec.toEntries(node)) {
      if (SKIP_JS_KEYS.has(k)) continue;
      walk(v, owner);
    }
  };

  walk(program, undefined);
  return { matches, nonFunctionHits };
};

interface ReplacementEdit {
  readonly span: ReplacementSpan;
  readonly text: string;
}

const collectJsGuardEdits = (
  source: string,
  body: JsAstNode,
  mode: FlipGuardMode
): ReadonlyArray<ReplacementEdit> => {
  const edits: Array<ReplacementEdit> = [];

  const isFlippableOp = (node: JsAstNode | undefined): boolean =>
    node !== undefined &&
    (node.type === "BinaryExpression" || node.type === "LogicalExpression") &&
    typeof node["operator"] === "string" &&
    FLIP_OP.has(node["operator"]);

  const negateEditFor = (testRaw: unknown): ReplacementEdit | undefined => {
    const test = unwrapExpr(testRaw);
    if (test === undefined) return undefined;
    const span = nodeSpan(isJsNode(testRaw) ? testRaw : test);
    if (span === undefined) return undefined;
    if (test.type === "UnaryExpression" && test["operator"] === "!") {
      const arg = test["argument"];
      const argSpan = isJsNode(arg) ? nodeSpan(arg) : undefined;
      if (argSpan === undefined) return undefined;
      return { span, text: Str.slice(argSpan.start, argSpan.end)(source) };
    }
    const rawText = Str.slice(span.start, span.end)(source);
    return { span, text: `!(${rawText})` };
  };

  const walk = (node: unknown, parent: JsAstNode | undefined): void => {
    if (Arr.isArray(node)) {
      for (const c of node) walk(c, parent);
      return;
    }
    if (!isJsNode(node)) return;
    if (NESTED_JS_SCOPE_NODES.has(node.type)) return;
    if (SKIP_JS_TYPE_NODES.has(node.type)) {
      if (node.type === "TSAsExpression") walk(node["expression"], node);
      return;
    }
    if (
      node.type === "IfStatement" ||
      node.type === "ConditionalExpression" ||
      node.type === "WhileStatement"
    ) {
      const testRaw = node["test"];
      const unwrapped = unwrapExpr(testRaw);
      if (mode === "negate") {
        const edit = negateEditFor(testRaw);
        if (edit !== undefined) edits.push(edit);
      } else if (mode === "auto" && !isFlippableOp(unwrapped)) {
        const edit = negateEditFor(testRaw);
        if (edit !== undefined) edits.push(edit);
      }
    }
    if (
      mode !== "negate" &&
      (node.type === "BinaryExpression" || node.type === "LogicalExpression") &&
      typeof node["operator"] === "string"
    ) {
      const flipped = FLIP_OP.get(node["operator"]);
      const left = isJsNode(node["left"]) ? nodeSpan(node["left"]) : undefined;
      const right = isJsNode(node["right"])
        ? nodeSpan(node["right"])
        : undefined;
      if (flipped !== undefined && left !== undefined && right !== undefined) {
        const opSpan = findOperatorSpan(
          source,
          left.end,
          right.start,
          node["operator"]
        );
        if (opSpan !== undefined) {
          const fullSpan = nodeSpan(node);
          if (fullSpan !== undefined && needsFlipParens(parent, flipped)) {
            const inner = `${Str.slice(fullSpan.start, opSpan.start)(source)}${flipped}${Str.slice(opSpan.end, fullSpan.end)(source)}`;
            edits.push({ span: fullSpan, text: `(${inner})` });
          } else {
            edits.push({ span: opSpan, text: flipped });
          }
        }
      }
    }
    for (const [k, v] of Rec.toEntries(node)) {
      if (SKIP_JS_KEYS.has(k)) continue;
      walk(v, node);
    }
  };

  walk(body, undefined);
  return Arr.sort(edits, bySpanStart);
};

const collectJsNumericEdits = (
  source: string,
  body: JsAstNode,
  fromNorm: NormalizedNumeric,
  toRaw: string,
  language: "typescript" | "javascript"
): ReadonlyArray<ReplacementEdit> => {
  const edits: Array<ReplacementEdit> = [];
  const toNegative = Str.startsWith("-")(toRaw);

  const walk = (node: unknown, parentType: string | undefined): void => {
    if (Arr.isArray(node)) {
      for (const c of node) walk(c, parentType);
      return;
    }
    if (!isJsNode(node)) return;
    if (NESTED_JS_SCOPE_NODES.has(node.type)) return;
    if (SKIP_JS_TYPE_NODES.has(node.type)) {
      if (node.type === "TSAsExpression") walk(node["expression"], node.type);
      return;
    }
    if (
      (node.type === "ObjectProperty" ||
        node.type === "ClassProperty" ||
        node.type === "PropertyDefinition") &&
      node["computed"] !== true
    ) {
      walk(node["value"], node.type);
      return;
    }
    if (
      (node.type === "ObjectMethod" || node.type === "ClassMethod") &&
      node["computed"] !== true
    ) {
      walk(node["params"], node.type);
      walk(node["body"], node.type);
      return;
    }
    if (
      node.type === "UnaryExpression" &&
      node["operator"] === "-" &&
      node["prefix"] === true
    ) {
      const arg = node["argument"];
      if (
        isJsNode(arg) &&
        (arg.type === "NumericLiteral" || arg.type === "BigIntLiteral")
      ) {
        const span = nodeSpan(node);
        const rawText =
          span === undefined ? "" : Str.slice(span.start, span.end)(source);
        const litNorm = parseNormalizedNumeric(
          Str.replace(/\s+/gu, "")(rawText),
          language
        );
        if (
          span !== undefined &&
          litNorm !== undefined &&
          literalMatchesFrom(litNorm, fromNorm)
        ) {
          edits.push({ span, text: toRaw });
        }
        return;
      }
    }
    if (node.type === "NumericLiteral" || node.type === "BigIntLiteral") {
      const span = nodeSpan(node);
      const rawText =
        span === undefined ? "" : Str.slice(span.start, span.end)(source);
      const litNorm = parseNormalizedNumeric(rawText, language);
      if (
        span !== undefined &&
        litNorm !== undefined &&
        literalMatchesFrom(litNorm, fromNorm)
      ) {
        const needsParens =
          toNegative &&
          (parentType === "BinaryExpression" ||
            parentType === "UnaryExpression");
        edits.push({ span, text: needsParens ? `(${toRaw})` : toRaw });
      }
      return;
    }
    for (const [k, v] of Rec.toEntries(node)) {
      if (SKIP_JS_KEYS.has(k)) continue;
      walk(v, node.type);
    }
  };

  walk(body, undefined);
  return Arr.sort(edits, bySpanStart);
};

interface RustToken {
  readonly kind: "ident" | "number" | "punct" | "string" | "char" | "comment";
  readonly text: string;
  readonly start: number;
  readonly end: number;
}

const isRustIdentStart = (ch: string): boolean => /[A-Za-z_]/u.test(ch);
const isRustIdentPart = (ch: string): boolean => /[A-Za-z0-9_]/u.test(ch);
const isRustDigit = (ch: string): boolean => /[0-9]/u.test(ch);

const RUST_MULTI_PUNCT: ReadonlyArray<string> = [
  "..=",
  "<<=",
  ">>=",
  "...",
  "..",
  "::",
  "->",
  "=>",
  "<=",
  ">=",
  "==",
  "!=",
  "&&",
  "||",
  "<<",
  ">>",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "&=",
  "|=",
  "^=",
];

const scanRustTokens = (
  source: string
): Result.Result<ReadonlyArray<RustToken>, string> => {
  const tokens: Array<RustToken> = [];
  const len = source.length;
  let i = 0;

  while (i < len) {
    const ch = source[i] ?? "";
    if (isJsWs(ch)) {
      i += 1;
      continue;
    }
    const two = Str.slice(i, i + 2)(source);
    if (two === "//") {
      const start = i;
      i += 2;
      while (i < len && source[i] !== "\n") i += 1;
      tokens.push({
        kind: "comment",
        text: Str.slice(start, i)(source),
        start,
        end: i,
      });
      continue;
    }
    if (two === "/*") {
      const start = i;
      let depth = 1;
      i += 2;
      while (i < len && depth > 0) {
        const pair = Str.slice(i, i + 2)(source);
        if (pair === "/*") {
          depth += 1;
          i += 2;
        } else if (pair === "*/") {
          depth -= 1;
          i += 2;
        } else i += 1;
      }
      if (depth !== 0) return Result.fail("Unterminated Rust block comment");
      tokens.push({
        kind: "comment",
        text: Str.slice(start, i)(source),
        start,
        end: i,
      });
      continue;
    }
    if (
      (ch === "r" || (ch === "b" && source[i + 1] === "r")) &&
      (source[i + (ch === "b" ? 2 : 1)] === "#" ||
        source[i + (ch === "b" ? 2 : 1)] === '"')
    ) {
      const start = i;
      i += ch === "b" ? 2 : 1;
      let hashes = 0;
      while (source[i] === "#") {
        hashes += 1;
        i += 1;
      }
      if (source[i] !== '"') {
        i = start;
      } else {
        i += 1;
        const closing = `"${Str.repeat(hashes)("#")}`;
        const closeIdx = Str.indexOf(closing, i)(source);
        if (Option.isNone(closeIdx))
          return Result.fail("Unterminated Rust raw string literal");
        i = closeIdx.value + closing.length;
        tokens.push({
          kind: "string",
          text: Str.slice(start, i)(source),
          start,
          end: i,
        });
        continue;
      }
    }
    if (ch === '"' || (ch === "b" && source[i + 1] === '"')) {
      const start = i;
      i += ch === "b" ? 2 : 1;
      let closed = false;
      while (i < len) {
        if (source[i] === "\\") {
          i += 2;
          continue;
        }
        if (source[i] === '"') {
          i += 1;
          closed = true;
          break;
        }
        i += 1;
      }
      if (!closed) return Result.fail("Unterminated Rust string literal");
      tokens.push({
        kind: "string",
        text: Str.slice(start, i)(source),
        start,
        end: i,
      });
      continue;
    }
    if (ch === "'" || (ch === "b" && source[i + 1] === "'")) {
      const start = i;
      const offset = ch === "b" ? 2 : 1;
      if (source[i + offset] === "\\") {
        let j = i + offset + 1;
        if (source[j] === "u" && source[j + 1] === "{") {
          j += 2;
          while (j < len && source[j] !== "}" && source[j] !== "\n") j += 1;
          if (source[j] === "}") j += 1;
        } else if (source[j] === "x") {
          j += 3;
        } else {
          j += 1;
        }
        if (source[j] === "'") {
          i = j + 1;
          tokens.push({
            kind: "char",
            text: Str.slice(start, i)(source),
            start,
            end: i,
          });
          continue;
        }
      } else if (source[i + offset + 1] === "'") {
        i = i + offset + 2;
        tokens.push({
          kind: "char",
          text: Str.slice(start, i)(source),
          start,
          end: i,
        });
        continue;
      }
      tokens.push({ kind: "punct", text: ch, start, end: start + 1 });
      i += 1;
      continue;
    }
    if (isRustDigit(ch)) {
      const start = i;
      if (
        ch === "0" &&
        (source[i + 1] === "x" ||
          source[i + 1] === "X" ||
          source[i + 1] === "b" ||
          source[i + 1] === "B" ||
          source[i + 1] === "o" ||
          source[i + 1] === "O")
      ) {
        i += 2;
        while (i < len && /[0-9a-fA-F_]/u.test(source[i] ?? "")) i += 1;
      } else {
        while (i < len && (isRustDigit(source[i] ?? "") || source[i] === "_"))
          i += 1;
        if (source[i] === "." && isRustDigit(source[i + 1] ?? "")) {
          i += 1;
          while (i < len && (isRustDigit(source[i] ?? "") || source[i] === "_"))
            i += 1;
        }
        if (source[i] === "e" || source[i] === "E") {
          let j = i + 1;
          if (source[j] === "+" || source[j] === "-") j += 1;
          if (isRustDigit(source[j] ?? "")) {
            i = j;
            while (
              i < len &&
              (isRustDigit(source[i] ?? "") || source[i] === "_")
            )
              i += 1;
          }
        }
      }
      if (isRustIdentStart(source[i] ?? "")) {
        while (i < len && isRustIdentPart(source[i] ?? "")) i += 1;
      }
      tokens.push({
        kind: "number",
        text: Str.slice(start, i)(source),
        start,
        end: i,
      });
      continue;
    }
    if (isRustIdentStart(ch)) {
      const start = i;
      i += 1;
      while (i < len && isRustIdentPart(source[i] ?? "")) i += 1;
      tokens.push({
        kind: "ident",
        text: Str.slice(start, i)(source),
        start,
        end: i,
      });
      continue;
    }
    let matchedMulti: string | undefined;
    for (const op of RUST_MULTI_PUNCT) {
      if (Str.startsWith(op, i)(source)) {
        matchedMulti = op;
        break;
      }
    }
    if (matchedMulti !== undefined) {
      tokens.push({
        kind: "punct",
        text: matchedMulti,
        start: i,
        end: i + matchedMulti.length,
      });
      i += matchedMulti.length;
      continue;
    }
    tokens.push({ kind: "punct", text: ch, start: i, end: i + 1 });
    i += 1;
  }

  return Result.succeed(tokens);
};

const codeTokensOf = (
  tokens: ReadonlyArray<RustToken>
): ReadonlyArray<RustToken> => Arr.filter(tokens, (t) => t.kind !== "comment");

const checkRustBalancedDelims = (code: ReadonlyArray<RustToken>): boolean => {
  const stack: Array<string> = [];
  for (const t of code) {
    if (t.kind !== "punct") continue;
    if (t.text === "{" || t.text === "(" || t.text === "[") stack.push(t.text);
    else if (t.text === "}" || t.text === ")" || t.text === "]") {
      const top = stack.pop();
      if (
        (t.text === "}" && top !== "{") ||
        (t.text === ")" && top !== "(") ||
        (t.text === "]" && top !== "[")
      )
        return false;
    }
  }
  return stack.length === 0;
};

interface RustFnTarget {
  readonly openBraceIdx: number;
  readonly closeBraceIdx: number;
  readonly bodySpan: ReplacementSpan;
}

const findMatchingDelim = (
  code: ReadonlyArray<RustToken>,
  openIdx: number,
  open: string,
  close: string
): number => {
  let depth = 0;
  for (let i = openIdx; i < code.length; i += 1) {
    const t = code[i];
    if (t?.kind !== "punct") continue;
    if (t.text === open) depth += 1;
    else if (t.text === close) {
      depth -= 1;
      if (depth === 0) return i;
    }
  }
  return -1;
};

const findMatchingBrace = (
  code: ReadonlyArray<RustToken>,
  openIdx: number
): number => findMatchingDelim(code, openIdx, "{", "}");

const skipRustGenericArgs = (
  code: ReadonlyArray<RustToken>,
  openIdx: number,
  end: number
): number => {
  let depth = 1;
  let i = openIdx + 1;
  while (i < end && depth > 0) {
    const t = code[i];
    if (t?.kind === "punct") {
      if (t.text === "<") depth += 1;
      else if (t.text === ">") depth -= 1;
      else if (t.text === ">>") depth = Math.max(0, depth - 2);
    }
    i += 1;
  }
  return i;
};

const skipDelimAt = (
  code: ReadonlyArray<RustToken>,
  idx: number
): number | undefined => {
  const t = code[idx];
  if (t?.kind !== "punct") return undefined;
  if (t.text === "(") {
    const c = findMatchingDelim(code, idx, "(", ")");
    return c >= idx ? c : undefined;
  }
  if (t.text === "[") {
    const c = findMatchingDelim(code, idx, "[", "]");
    return c >= idx ? c : undefined;
  }
  if (t.text === "{") {
    const c = findMatchingDelim(code, idx, "{", "}");
    return c >= idx ? c : undefined;
  }
  return undefined;
};

const findRustTargets = (
  code: ReadonlyArray<RustToken>,
  symbol: string
): {
  readonly matches: ReadonlyArray<RustFnTarget>;
  readonly nonFunctionHits: number;
} => {
  const selector = parseSymbolSelector(symbol);
  const matches: Array<RustFnTarget> = [];
  let nonFunctionHits = 0;
  const implOwnerByDepth = new Map<number, string>();
  let braceDepth = 0;
  const pendingImplCloseDepths: Array<number> = [];

  for (let i = 0; i < code.length; i += 1) {
    const tok = code[i];
    if (tok === undefined) continue;
    if (
      tok.kind === "ident" &&
      tok.text === "macro_rules" &&
      code[i + 1]?.kind === "punct" &&
      code[i + 1]?.text === "!"
    ) {
      let j = i + 2;
      if (code[j]?.kind === "ident") j += 1;
      const closeIdx = skipDelimAt(code, j);
      if (closeIdx !== undefined) {
        i = closeIdx;
        continue;
      }
    }
    if (
      tok.kind === "ident" &&
      tok.text === "macro" &&
      code[i + 1]?.kind === "ident"
    ) {
      let j = i + 2;
      if (code[j]?.kind === "punct" && code[j]?.text === "(") {
        const pClose = findMatchingDelim(code, j, "(", ")");
        if (pClose >= j) j = pClose + 1;
      }
      const closeIdx = skipDelimAt(code, j);
      if (closeIdx !== undefined) {
        i = closeIdx;
        continue;
      }
    }
    if (
      tok.kind === "ident" &&
      code[i + 1]?.kind === "punct" &&
      code[i + 1]?.text === "!"
    ) {
      const closeIdx = skipDelimAt(code, i + 2);
      if (closeIdx !== undefined) {
        i = closeIdx;
        continue;
      }
    }
    if (tok.kind === "punct" && tok.text === "{") {
      braceDepth += 1;
      continue;
    }
    if (tok.kind === "punct" && tok.text === "}") {
      if (
        pendingImplCloseDepths.length > 0 &&
        pendingImplCloseDepths[pendingImplCloseDepths.length - 1] === braceDepth
      ) {
        pendingImplCloseDepths.pop();
        implOwnerByDepth.delete(braceDepth);
      }
      braceDepth = Math.max(0, braceDepth - 1);
      continue;
    }
    if (tok.kind === "ident" && tok.text === "impl") {
      let j = i + 1;
      if (code[j]?.kind === "punct" && code[j]?.text === "<") {
        j = skipRustGenericArgs(code, j, code.length);
      }
      let ownerName: string | undefined;
      while (j < code.length) {
        const cur = code[j];
        if (cur === undefined) break;
        if (cur.kind === "punct" && cur.text === "{") {
          if (ownerName !== undefined) {
            implOwnerByDepth.set(braceDepth + 1, ownerName);
            pendingImplCloseDepths.push(braceDepth + 1);
          }
          break;
        }
        if (cur.kind === "punct" && cur.text === "<") {
          j = skipRustGenericArgs(code, j, code.length);
          continue;
        }
        if (cur.kind === "ident" && cur.text === "for") {
          ownerName = undefined;
          j += 1;
          if (code[j]?.kind === "ident") ownerName = code[j]?.text;
          j += 1;
          continue;
        }
        if (cur.kind === "ident" && cur.text === "where") {
          while (
            j < code.length &&
            !(code[j]?.kind === "punct" && code[j]?.text === "{")
          )
            j += 1;
          continue;
        }
        if (cur.kind === "ident" && ownerName === undefined) {
          ownerName = cur.text;
        }
        j += 1;
      }
      continue;
    }

    if (
      tok.kind === "ident" &&
      (tok.text === "const" ||
        tok.text === "static" ||
        tok.text === "struct" ||
        tok.text === "enum" ||
        tok.text === "type")
    ) {
      const next = code[i + 1];
      if (
        selector.owner === undefined &&
        next?.kind === "ident" &&
        next.text === selector.name
      ) {
        nonFunctionHits += 1;
      }
      continue;
    }

    if (tok.kind === "ident" && tok.text === "fn") {
      const nameTok = code[i + 1];
      if (nameTok?.kind !== "ident") continue;
      let currentOwner: string | undefined;
      if (pendingImplCloseDepths.length > 0) {
        const topDepth =
          pendingImplCloseDepths[pendingImplCloseDepths.length - 1];
        if (topDepth !== undefined)
          currentOwner = implOwnerByDepth.get(topDepth);
      }
      const matchesName = nameTok.text === selector.name;
      const matchesOwner =
        selector.owner === undefined || currentOwner === selector.owner;
      if (!matchesName || !matchesOwner) continue;
      let j = i + 2;
      let parenDepth = 0;
      let bracketDepth = 0;
      let angleDepth = 0;
      while (j < code.length) {
        const t = code[j];
        if (t === undefined) break;
        if (t.kind === "punct") {
          if (t.text === "(") parenDepth += 1;
          else if (t.text === ")") parenDepth = Math.max(0, parenDepth - 1);
          else if (t.text === "[") bracketDepth += 1;
          else if (t.text === "]") bracketDepth = Math.max(0, bracketDepth - 1);
          else if (t.text === "<" && parenDepth === 0 && bracketDepth === 0)
            angleDepth += 1;
          else if (
            t.text === ">" &&
            parenDepth === 0 &&
            bracketDepth === 0 &&
            angleDepth > 0
          )
            angleDepth -= 1;
          else if (
            t.text === ">>" &&
            parenDepth === 0 &&
            bracketDepth === 0 &&
            angleDepth > 0
          )
            angleDepth = Math.max(0, angleDepth - 2);
          else if (
            t.text === ";" &&
            parenDepth === 0 &&
            bracketDepth === 0 &&
            angleDepth === 0
          )
            break;
          else if (
            t.text === "{" &&
            parenDepth === 0 &&
            bracketDepth === 0 &&
            angleDepth === 0
          ) {
            const closeIdx = findMatchingBrace(code, j);
            if (closeIdx > j) {
              const closeTok = code[closeIdx];
              if (closeTok !== undefined) {
                matches.push({
                  openBraceIdx: j,
                  closeBraceIdx: closeIdx,
                  bodySpan: { start: t.start, end: closeTok.end },
                });
              }
            }
            break;
          }
        }
        j += 1;
      }
    }
  }

  return { matches, nonFunctionHits };
};

const RUST_EXPR_START_PUNCT = new Set([
  "(",
  "[",
  "{",
  ",",
  ";",
  "=",
  "=>",
  ":",
  "->",
  "..",
  "..=",
  "==",
  "!=",
  "<",
  "<=",
  ">",
  ">=",
  "+",
  "-",
  "*",
  "/",
  "%",
  "&",
  "|",
  "^",
  "&&",
  "||",
  "<<",
  ">>",
  "!",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "&=",
  "|=",
  "^=",
  "<<=",
  ">>=",
]);

const RUST_EXPR_START_KEYWORDS = new Set([
  "return",
  "let",
  "yield",
  "break",
  "match",
  "if",
  "while",
  "in",
  "else",
  "move",
  "loop",
  "async",
  "static",
]);

const isRustExprStartAfter = (prev: RustToken | undefined): boolean =>
  prev === undefined ||
  (prev.kind === "punct" && RUST_EXPR_START_PUNCT.has(prev.text)) ||
  (prev.kind === "ident" && RUST_EXPR_START_KEYWORDS.has(prev.text));

const skipRustNestedClosureBody = (
  code: ReadonlyArray<RustToken>,
  startIdx: number,
  end: number
): number => {
  let k = startIdx;
  if (code[k]?.kind === "punct" && code[k]?.text === "->") {
    k += 1;
    let d = 0;
    while (k < end) {
      const c = code[k];
      if (c === undefined) break;
      if (c.kind === "punct") {
        if (c.text === "(" || c.text === "[") d += 1;
        else if (c.text === ")" || c.text === "]") d = Math.max(0, d - 1);
        else if (c.text === "<") {
          k = skipRustGenericArgs(code, k, end);
          continue;
        } else if (c.text === "{" && d === 0) break;
      }
      k += 1;
    }
  }
  if (code[k]?.kind === "punct" && code[k]?.text === "{") {
    const closeIdx = findMatchingBrace(code, k);
    return closeIdx >= k && closeIdx < end ? closeIdx : end - 1;
  }
  let pDepth = 0;
  let bDepth = 0;
  let brDepth = 0;
  while (k < end) {
    const c = code[k];
    if (c === undefined) break;
    if (c.kind === "punct") {
      if (c.text === "(") pDepth += 1;
      else if (c.text === ")") {
        if (pDepth === 0 && bDepth === 0 && brDepth === 0) return k - 1;
        pDepth -= 1;
      } else if (c.text === "[") bDepth += 1;
      else if (c.text === "]") {
        if (pDepth === 0 && bDepth === 0 && brDepth === 0) return k - 1;
        bDepth -= 1;
      } else if (c.text === "{") brDepth += 1;
      else if (c.text === "}") {
        if (pDepth === 0 && bDepth === 0 && brDepth === 0) return k - 1;
        brDepth -= 1;
      } else if (
        (c.text === ";" || c.text === ",") &&
        pDepth === 0 &&
        bDepth === 0 &&
        brDepth === 0
      ) {
        return k - 1;
      }
    }
    k += 1;
  }
  return end - 1;
};

const RUST_NESTED_ITEM_KEYWORDS = new Set([
  "mod",
  "impl",
  "trait",
  "struct",
  "enum",
  "union",
  "extern",
]);

const RUST_NON_MACRO_KEYWORDS = new Set([
  "if",
  "while",
  "match",
  "return",
  "else",
  "in",
  "yield",
  "break",
  "loop",
  "move",
  "let",
  "ref",
  "mut",
  "const",
  "static",
  "async",
  "await",
  "unsafe",
  "for",
  "where",
  "as",
  "type",
  "fn",
  "struct",
  "enum",
  "union",
  "trait",
  "impl",
  "mod",
  "extern",
  "pub",
  "use",
  "crate",
  "super",
  "self",
  "Self",
]);

const trySkipRustNestedScope = (
  code: ReadonlyArray<RustToken>,
  idx: number,
  bodyStart: number,
  end: number
): number | undefined => {
  const tok = code[idx];
  if (tok === undefined) return undefined;
  if (tok.kind === "ident" && tok.text === "macro_rules") {
    if (
      code[idx + 1]?.kind === "punct" &&
      code[idx + 1]?.text === "!" &&
      code[idx + 2]?.kind === "ident"
    ) {
      const closeIdx = skipDelimAt(code, idx + 3);
      if (closeIdx !== undefined && closeIdx < end) return closeIdx;
    }
  }
  if (
    tok.kind === "ident" &&
    !RUST_NON_MACRO_KEYWORDS.has(tok.text) &&
    code[idx + 1]?.kind === "punct" &&
    code[idx + 1]?.text === "!"
  ) {
    const closeIdx = skipDelimAt(code, idx + 2);
    if (closeIdx !== undefined && closeIdx < end) return closeIdx;
  }
  if (tok.kind === "ident" && tok.text === "fn") {
    let j = idx + 1;
    let pDepth = 0;
    let bDepth = 0;
    let aDepth = 0;
    while (j < end) {
      const c = code[j];
      if (c === undefined) break;
      if (c.kind === "punct") {
        if (c.text === "(") pDepth += 1;
        else if (c.text === ")") pDepth = Math.max(0, pDepth - 1);
        else if (c.text === "[") bDepth += 1;
        else if (c.text === "]") bDepth = Math.max(0, bDepth - 1);
        else if (c.text === "<" && pDepth === 0 && bDepth === 0) aDepth += 1;
        else if (c.text === ">" && pDepth === 0 && bDepth === 0 && aDepth > 0)
          aDepth -= 1;
        else if (c.text === ">>" && pDepth === 0 && bDepth === 0 && aDepth > 0)
          aDepth = Math.max(0, aDepth - 2);
        else if (c.text === ";" && pDepth === 0 && bDepth === 0 && aDepth === 0)
          return j;
        else if (
          c.text === "{" &&
          pDepth === 0 &&
          bDepth === 0 &&
          aDepth === 0
        ) {
          const closeIdx = findMatchingBrace(code, j);
          return closeIdx >= j && closeIdx < end ? closeIdx : end - 1;
        }
      }
      j += 1;
    }
    return undefined;
  }
  if (tok.kind === "ident" && RUST_NESTED_ITEM_KEYWORDS.has(tok.text)) {
    let j = idx + 1;
    let pDepth = 0;
    let bDepth = 0;
    let aDepth = 0;
    while (j < end) {
      const c = code[j];
      if (c === undefined) break;
      if (c.kind === "punct") {
        if (c.text === "(") pDepth += 1;
        else if (c.text === ")") pDepth = Math.max(0, pDepth - 1);
        else if (c.text === "[") bDepth += 1;
        else if (c.text === "]") bDepth = Math.max(0, bDepth - 1);
        else if (c.text === "<" && pDepth === 0 && bDepth === 0) aDepth += 1;
        else if (c.text === ">" && pDepth === 0 && bDepth === 0 && aDepth > 0)
          aDepth -= 1;
        else if (c.text === ">>" && pDepth === 0 && bDepth === 0 && aDepth > 0)
          aDepth = Math.max(0, aDepth - 2);
        else if (
          (c.text === "=" || c.text === "}") &&
          pDepth === 0 &&
          bDepth === 0 &&
          aDepth === 0
        )
          return undefined;
        else if (c.text === ";" && pDepth === 0 && bDepth === 0 && aDepth === 0)
          return j;
        else if (
          c.text === "{" &&
          pDepth === 0 &&
          bDepth === 0 &&
          aDepth === 0
        ) {
          const closeIdx = findMatchingBrace(code, j);
          return closeIdx >= j && closeIdx < end ? closeIdx : end - 1;
        }
      }
      j += 1;
    }
    return undefined;
  }

  const prev = idx > bodyStart ? code[idx - 1] : undefined;
  if (tok.kind === "punct" && tok.text === "||" && isRustExprStartAfter(prev)) {
    return skipRustNestedClosureBody(code, idx + 1, end);
  }
  if (tok.kind === "punct" && tok.text === "|" && isRustExprStartAfter(prev)) {
    let j = idx + 1;
    let pDepth = 0;
    let bDepth = 0;
    while (j < end) {
      const c = code[j];
      if (c === undefined) break;
      if (c.kind === "punct") {
        if (c.text === "(") pDepth += 1;
        else if (c.text === ")") pDepth = Math.max(0, pDepth - 1);
        else if (c.text === "[") bDepth += 1;
        else if (c.text === "]") bDepth = Math.max(0, bDepth - 1);
        else if (
          (c.text === "{" || c.text === "}" || c.text === ";") &&
          pDepth === 0 &&
          bDepth === 0
        )
          return undefined;
        else if (c.text === "|" && pDepth === 0 && bDepth === 0) {
          return skipRustNestedClosureBody(code, j + 1, end);
        }
      }
      j += 1;
    }
  }
  return undefined;
};

const RUST_BINARY_OPS = new Set([
  "&&",
  "||",
  "==",
  "!=",
  "<",
  "<=",
  ">",
  ">=",
  "+",
  "-",
  "*",
  "/",
  "%",
  "&",
  "|",
  "^",
  "<<",
  ">>",
  "..",
  "..=",
  "=",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "&=",
  "|=",
  "^=",
  "<<=",
  ">>=",
]);

const hasTopLevelLet = (tokens: ReadonlyArray<RustToken>): boolean => {
  let p = 0;
  let b = 0;
  let br = 0;
  for (const t of tokens) {
    if (t.kind === "punct") {
      if (t.text === "(") p += 1;
      else if (t.text === ")") p = Math.max(0, p - 1);
      else if (t.text === "[") b += 1;
      else if (t.text === "]") b = Math.max(0, b - 1);
      else if (t.text === "{") br += 1;
      else if (t.text === "}") br = Math.max(0, br - 1);
    } else if (
      t.kind === "ident" &&
      t.text === "let" &&
      p === 0 &&
      b === 0 &&
      br === 0
    ) {
      return true;
    }
  }
  return false;
};

const isTopLevelNegation = (tokens: ReadonlyArray<RustToken>): boolean => {
  if (tokens.length < 2) return false;
  const first = tokens[0];
  if (first?.kind !== "punct" || first.text !== "!") return false;
  const second = tokens[1];
  if (second?.kind === "punct" && second.text === "(") {
    const closeIdx = findMatchingDelim(tokens, 1, "(", ")");
    return closeIdx === tokens.length - 1;
  }
  let p = 0;
  let b = 0;
  let br = 0;
  for (let i = 1; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined) break;
    if (t.kind === "punct") {
      if (t.text === "(") p += 1;
      else if (t.text === ")") p = Math.max(0, p - 1);
      else if (t.text === "[") b += 1;
      else if (t.text === "]") b = Math.max(0, b - 1);
      else if (t.text === "{") br += 1;
      else if (t.text === "}") br = Math.max(0, br - 1);
      else if (p === 0 && b === 0 && br === 0 && RUST_BINARY_OPS.has(t.text))
        return false;
    } else if (
      t.kind === "ident" &&
      t.text === "as" &&
      p === 0 &&
      b === 0 &&
      br === 0
    ) {
      return false;
    }
  }
  return true;
};

const RUST_LOGIC_LEFT_STOP_PUNCT = new Set([
  ";",
  ",",
  "=>",
  "=",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "&=",
  "|=",
  "^=",
  "<<=",
  ">>=",
  ":",
  "..",
  "..=",
]);

const RUST_LOGIC_LEFT_STOP_KW = new Set([
  "if",
  "while",
  "match",
  "return",
  "let",
  "else",
  "in",
  "yield",
  "break",
  "loop",
  "move",
]);

const RUST_LOGIC_RIGHT_STOP_PUNCT = new Set([
  ";",
  ",",
  "=>",
  "=",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "&=",
  "|=",
  "^=",
  "<<=",
  ">>=",
  "..",
  "..=",
]);

const findMatchingOpenDelimBack = (
  code: ReadonlyArray<RustToken>,
  closeIdx: number,
  open: string,
  close: string,
  minIdx: number
): number => {
  let depth = 0;
  for (let i = closeIdx; i >= minIdx; i -= 1) {
    const t = code[i];
    if (t?.kind !== "punct") continue;
    if (t.text === close) depth += 1;
    else if (t.text === open) {
      depth -= 1;
      if (depth === 0) return i;
    }
  }
  return -1;
};

const rustLogicalFlipEdit = (
  source: string,
  code: ReadonlyArray<RustToken>,
  opIdx: number,
  opText: "&&" | "||",
  flipped: "&&" | "||",
  minIdx: number,
  maxIdx: number,
  inCond: boolean
): Result.Result<ReplacementEdit, string> => {
  const opTok = code[opIdx];
  if (opTok === undefined)
    return Result.fail("Missing logical operator token for Rust flipGuard");

  let leftStart = opIdx;
  let hasLeftSame = false;
  let l = opIdx - 1;
  while (l >= minIdx) {
    const c = code[l];
    if (c === undefined) break;
    if (c.kind === "punct") {
      if (c.text === ")") {
        const o = findMatchingOpenDelimBack(code, l, "(", ")", minIdx);
        if (o < minIdx)
          return Result.fail(
            "Cannot determine left operand boundary for flipGuard"
          );
        leftStart = o;
        l = o - 1;
        continue;
      }
      if (c.text === "]") {
        const o = findMatchingOpenDelimBack(code, l, "[", "]", minIdx);
        if (o < minIdx)
          return Result.fail(
            "Cannot determine left operand boundary for flipGuard"
          );
        leftStart = o;
        l = o - 1;
        continue;
      }
      if (c.text === "}") {
        const o = findMatchingOpenDelimBack(code, l, "{", "}", minIdx);
        if (o < minIdx)
          return Result.fail(
            "Cannot determine left operand boundary for flipGuard"
          );
        leftStart = o;
        l = o - 1;
        continue;
      }
      if (c.text === "(" || c.text === "[" || c.text === "{") break;
      if (RUST_LOGIC_LEFT_STOP_PUNCT.has(c.text)) break;
      if (opText === "&&" && c.text === "||") break;
      if (c.text === opText) hasLeftSame = true;
    } else if (c.kind === "ident" && RUST_LOGIC_LEFT_STOP_KW.has(c.text)) {
      break;
    }
    leftStart = l;
    l -= 1;
  }

  let rightEnd = opIdx;
  let hasRightSame = false;
  let r = opIdx + 1;
  while (r < maxIdx) {
    const c = code[r];
    if (c === undefined) break;
    if (c.kind === "punct") {
      if (c.text === "(" || c.text === "[") {
        const closeIdx = skipDelimAt(code, r);
        if (closeIdx === undefined || closeIdx >= maxIdx)
          return Result.fail(
            "Cannot determine right operand boundary for flipGuard"
          );
        rightEnd = closeIdx;
        r = closeIdx + 1;
        continue;
      }
      if (c.text === "{") {
        if (inCond) break;
        const prev = code[r - 1];
        const isStructLit =
          prev !== undefined &&
          prev.kind === "ident" &&
          /^[A-Z]/u.test(prev.text);
        if (!isStructLit) break;
        const closeIdx = findMatchingBrace(code, r);
        if (closeIdx < r || closeIdx >= maxIdx)
          return Result.fail(
            "Cannot determine right operand boundary for flipGuard"
          );
        rightEnd = closeIdx;
        r = closeIdx + 1;
        continue;
      }
      if (c.text === ")" || c.text === "]" || c.text === "}") break;
      if (RUST_LOGIC_RIGHT_STOP_PUNCT.has(c.text)) break;
      if (opText === "&&" && c.text === "||") break;
      if (c.text === opText) {
        hasRightSame = true;
        break;
      }
      if (opText === "||" && c.text === "&&") break;
    }
    rightEnd = r;
    r += 1;
  }

  if (leftStart >= opIdx || rightEnd <= opIdx)
    return Result.fail(
      `Cannot cleanly determine operand boundaries for Rust '${opText}' flipGuard`
    );

  const leftTok = code[leftStart];
  const rightTok = code[rightEnd];
  if (leftTok === undefined || rightTok === undefined)
    return Result.fail(
      `Cannot cleanly determine operand boundaries for Rust '${opText}' flipGuard`
    );

  if (opText === "&&" && hasRightSame) {
    const inner = `${Str.slice(leftTok.start, opTok.start)(source)}${flipped}${Str.slice(opTok.end, rightTok.end)(source)}`;
    return Result.succeed({
      span: { start: leftTok.start, end: rightTok.end },
      text: `(${inner})`,
    });
  }
  if (opText === "||" && hasLeftSame) {
    const prevOpEnd = opTok.start;
    let prevLeftEnd = opIdx - 1;
    while (prevLeftEnd >= leftStart && code[prevLeftEnd] === undefined)
      prevLeftEnd -= 1;
    const prevEndTok = code[prevLeftEnd];
    if (prevEndTok === undefined || prevEndTok.end > prevOpEnd)
      return Result.fail(
        "Cannot cleanly determine left operand boundary for Rust '||' flipGuard"
      );
    const leftInner = Str.trim(
      Str.slice(leftTok.start, prevEndTok.end)(source)
    );
    const sep = Str.slice(prevEndTok.end, opTok.start)(source);
    return Result.succeed({
      span: { start: leftTok.start, end: opTok.end },
      text: `(${leftInner})${sep}${flipped}`,
    });
  }
  return Result.succeed({
    span: { start: opTok.start, end: opTok.end },
    text: flipped,
  });
};

const collectRustGuardEdits = (
  source: string,
  code: ReadonlyArray<RustToken>,
  target: RustFnTarget,
  mode: FlipGuardMode
): Result.Result<ReadonlyArray<ReplacementEdit>, string> => {
  const edits: Array<ReplacementEdit> = [];
  const start = target.openBraceIdx + 1;
  const end = target.closeBraceIdx;
  let condEndIdx = -1;

  for (let i = start; i < end; i += 1) {
    const tok = code[i];
    if (tok === undefined) continue;

    const skipped = trySkipRustNestedScope(code, i, start, end);
    if (skipped !== undefined) {
      i = skipped;
      continue;
    }

    if (tok.kind === "ident" && (tok.text === "if" || tok.text === "while")) {
      const condStartIdx = i + 1;
      let j = condStartIdx;
      let hasOp = false;
      let paren = 0;
      let bracket = 0;
      const condStart = code[j]?.start;
      let condEnd: number | undefined;
      while (j < end) {
        const c = code[j];
        if (c === undefined) break;
        if (c.kind === "punct" && c.text === "(") paren += 1;
        else if (c.kind === "punct" && c.text === ")") paren -= 1;
        else if (c.kind === "punct" && c.text === "[") bracket += 1;
        else if (c.kind === "punct" && c.text === "]") bracket -= 1;
        else if (
          c.kind === "punct" &&
          c.text === "{" &&
          paren === 0 &&
          bracket === 0
        )
          break;
        else if (c.kind === "punct" && c.text === "<") {
          const prev = code[j - 1];
          const isGeneric =
            prev !== undefined &&
            ((prev.kind === "punct" && prev.text === "::") ||
              (prev.kind === "ident" && /^[A-Z]/u.test(prev.text)));
          if (isGeneric) {
            j = skipRustGenericArgs(code, j, end);
            condEnd = code[j - 1]?.end;
            continue;
          }
          hasOp = true;
        } else if (c.kind === "punct" && FLIP_OP.has(c.text)) hasOp = true;
        condEnd = c.end;
        j += 1;
      }
      condEndIdx = j;
      const condTokens = code.slice(condStartIdx, j);
      if (hasTopLevelLet(condTokens)) {
        i = j - 1;
        continue;
      }
      if (
        condStart !== undefined &&
        condEnd !== undefined &&
        condEnd > condStart &&
        (mode === "negate" || (mode === "auto" && !hasOp))
      ) {
        const condText = Str.trim(Str.slice(condStart, condEnd)(source));
        const flippedText = isTopLevelNegation(condTokens)
          ? Str.trim(Str.slice(1)(condText))
          : `!(${condText})`;
        edits.push({
          span: { start: condStart, end: condEnd },
          text: flippedText,
        });
      }
      continue;
    }

    if (mode !== "negate" && tok.kind === "punct") {
      if (tok.text === "<") {
        const prev = code[i - 1];
        const isGeneric =
          prev !== undefined &&
          ((prev.kind === "punct" && prev.text === "::") ||
            (prev.kind === "ident" && /^[A-Z]/u.test(prev.text)));
        if (isGeneric) {
          i = skipRustGenericArgs(code, i, end) - 1;
          continue;
        }
      }
      const flipped = FLIP_OP.get(tok.text);
      if (flipped !== undefined) {
        if (
          (tok.text === "&&" || tok.text === "||") &&
          (flipped === "&&" || flipped === "||")
        ) {
          const inCond = i < condEndIdx;
          const logicalEdit = rustLogicalFlipEdit(
            source,
            code,
            i,
            tok.text,
            flipped,
            start,
            inCond ? condEndIdx : end,
            inCond
          );
          if (Result.isFailure(logicalEdit))
            return Result.fail(logicalEdit.failure);
          edits.push(logicalEdit.success);
          continue;
        }
        edits.push({
          span: { start: tok.start, end: tok.end },
          text: flipped,
        });
        continue;
      }
    }
  }

  return Result.succeed(Arr.sort(edits, bySpanStart));
};

const RUST_UNARY_MINUS_PREV_PUNCT = new Set([
  "(",
  "[",
  "{",
  ",",
  ";",
  ":",
  "=",
  "=>",
  "..",
  "..=",
  "==",
  "!=",
  "<",
  "<=",
  ">",
  ">=",
  "+",
  "-",
  "*",
  "/",
  "%",
  "&",
  "|",
  "^",
  "&&",
  "||",
  "<<",
  ">>",
  "!",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "&=",
  "|=",
  "^=",
  "<<=",
  ">>=",
]);

const RUST_UNARY_MINUS_PREV_KEYWORDS = new Set([
  "return",
  "let",
  "yield",
  "break",
  "match",
  "if",
  "while",
  "in",
  "else",
  "move",
  "loop",
]);

const collectRustNumericEdits = (
  code: ReadonlyArray<RustToken>,
  target: RustFnTarget,
  fromNorm: NormalizedNumeric,
  toRaw: string,
  toNorm: NormalizedNumeric
): ReadonlyArray<ReplacementEdit> => {
  const edits: Array<ReplacementEdit> = [];
  const start = target.openBraceIdx + 1;
  const end = target.closeBraceIdx;

  for (let i = start; i < end; i += 1) {
    const tok = code[i];
    if (tok === undefined) continue;
    const skipped = trySkipRustNestedScope(code, i, start, end);
    if (skipped !== undefined) {
      i = skipped;
      continue;
    }
    if (tok.kind !== "number") continue;
    const prev = i > start ? code[i - 1] : undefined;
    if (prev !== undefined && prev.kind === "punct" && prev.text === ".")
      continue;
    const prevPrev = i - 1 > start ? code[i - 2] : undefined;
    const isUnaryMinus =
      prev !== undefined &&
      prev.kind === "punct" &&
      prev.text === "-" &&
      (prevPrev === undefined ||
        (prevPrev.kind === "punct" &&
          RUST_UNARY_MINUS_PREV_PUNCT.has(prevPrev.text)) ||
        (prevPrev.kind === "ident" &&
          RUST_UNARY_MINUS_PREV_KEYWORDS.has(prevPrev.text)));
    const span: ReplacementSpan = isUnaryMinus
      ? { start: prev.start, end: tok.end }
      : { start: tok.start, end: tok.end };
    const fullText = isUnaryMinus ? `-${tok.text}` : tok.text;
    const litNorm = parseNormalizedNumeric(fullText, "rust");
    if (litNorm !== undefined && literalMatchesFrom(litNorm, fromNorm)) {
      const replacement =
        toNorm.suffix === "" && litNorm.suffix !== ""
          ? `${toRaw}${litNorm.suffix}`
          : toRaw;
      edits.push({ span, text: replacement });
    }
  }

  return Arr.sort(edits, bySpanStart);
};

const RUST_BODY_BINARY_OPS = new Set([
  "+",
  "-",
  "*",
  "/",
  "%",
  "&",
  "|",
  "^",
  "<<",
  ">>",
  "&&",
  "||",
  "==",
  "!=",
  "<",
  "<=",
  ">",
  ">=",
  "..",
  "..=",
  "=",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "&=",
  "|=",
  "^=",
  "<<=",
  ">>=",
]);

const RUST_BODY_INVALID_PRIMARY_KW = new Set([
  "let",
  "fn",
  "else",
  "where",
  "impl",
  "trait",
  "struct",
  "enum",
  "union",
  "mod",
  "extern",
  "in",
  "pub",
  "use",
]);

const RUST_BODY_BLOCK_KW = new Set(["if", "while", "for", "loop", "match"]);

const RUST_BODY_LITERAL_KW = new Set([
  "true",
  "false",
  "self",
  "Self",
  "super",
  "crate",
  "_",
]);

const RUST_BODY_UNARY_PREFIX_PUNCT = new Set(["!", "-", "*", "&", "..", "..="]);

const RUST_BODY_EXPR_STOP_PUNCT = new Set([";", ",", ")", "]", "}", "=>"]);

const validateRustBodyTokens = (
  bodyCode: ReadonlyArray<RustToken>
): string | undefined => {
  const firstTok = bodyCode[0];
  const lastTok = bodyCode[bodyCode.length - 1];
  if (
    bodyCode.length < 2 ||
    firstTok?.kind !== "punct" ||
    firstTok.text !== "{" ||
    lastTok?.kind !== "punct" ||
    lastTok.text !== "}"
  ) {
    return "Rust replacement body must be a single braced block";
  }
  if (!checkRustBalancedDelims(bodyCode))
    return "Rust replacement body has unbalanced delimiters";
  const closeIdx = findMatchingBrace(bodyCode, 0);
  if (closeIdx !== bodyCode.length - 1)
    return "Rust replacement body breaks out of the function block";

  const inner = bodyCode.slice(1, bodyCode.length - 1);
  for (const t of inner) {
    if (
      t.kind === "punct" &&
      (t.text === "`" || t.text === "$" || t.text === "~")
    )
      return `Rust replacement body contains invalid token '${t.text}'`;
  }

  let pos = 0;
  let depth = 0;
  const MAX_DEPTH = 64;

  const peek = (offset = 0): RustToken | undefined => inner[pos + offset];
  const isPunct = (text: string, offset = 0): boolean => {
    const t = peek(offset);
    return t?.kind === "punct" && t.text === text;
  };
  const isKw = (text: string, offset = 0): boolean => {
    const t = peek(offset);
    return t?.kind === "ident" && t.text === text;
  };
  const atEnd = (): boolean => pos >= inner.length;

  const skipDelim = (): string | undefined => {
    const close = skipDelimAt(inner, pos);
    if (close === undefined) return "Unmatched delimiter in Rust body";
    pos = close + 1;
    return undefined;
  };

  const skipGenericArgsAtPos = (): string | undefined => {
    if (!isPunct("<")) return undefined;
    const nextIdx = skipRustGenericArgs(inner, pos, inner.length);
    if (nextIdx <= pos) return "Malformed generic arguments in Rust body";
    pos = nextIdx;
    return undefined;
  };

  const skipType = (stopAt: ReadonlySet<string>): string | undefined => {
    const startPos = pos;
    let p = 0;
    let b = 0;
    let a = 0;
    while (pos < inner.length) {
      const t = peek();
      if (t === undefined) break;
      if (t.kind === "punct") {
        if (t.text === "(") p += 1;
        else if (t.text === ")") {
          if (p === 0 && b === 0 && a === 0) break;
          p -= 1;
        } else if (t.text === "[") b += 1;
        else if (t.text === "]") {
          if (p === 0 && b === 0 && a === 0) break;
          b -= 1;
        } else if (t.text === "<" && p === 0 && b === 0) a += 1;
        else if (t.text === ">" && p === 0 && b === 0 && a > 0) a -= 1;
        else if (t.text === ">>" && p === 0 && b === 0 && a > 0)
          a = Math.max(0, a - 2);
        else if (p === 0 && b === 0 && a === 0 && stopAt.has(t.text)) break;
        else if (
          p === 0 &&
          b === 0 &&
          a === 0 &&
          t.text === "{" &&
          stopAt.has("{")
        )
          break;
      } else if (p === 0 && b === 0 && a === 0 && stopAt.has(t.text)) {
        break;
      }
      pos += 1;
    }
    return pos === startPos
      ? "Expected type annotation in Rust body"
      : undefined;
  };

  const parseBlock = (): string | undefined => {
    if (!isPunct("{")) return "Expected '{' in Rust body";
    if (depth >= MAX_DEPTH) return "Rust body nesting exceeds maximum depth";
    const closeIdxBlock = findMatchingBrace(inner, pos);
    if (closeIdxBlock < pos) return "Unmatched '{' in Rust body";
    const savedInnerEnd = closeIdxBlock;
    pos += 1;
    depth += 1;
    const err = parseBlockContent(savedInnerEnd, true);
    depth -= 1;
    if (err !== undefined) return err;
    if (pos !== savedInnerEnd || !isPunct("}"))
      return "Unexpected tokens inside Rust block";
    pos += 1;
    return undefined;
  };

  const parseLetStmt = (end: number): string | undefined => {
    pos += 1;
    if (pos >= end) return "Rust let statement is incomplete";
    if (isKw("mut")) pos += 1;
    const patStart = pos;
    let p = 0;
    let b = 0;
    let br = 0;
    while (pos < end) {
      const t = peek();
      if (t === undefined) break;
      if (t.kind === "punct") {
        if (t.text === "(") p += 1;
        else if (t.text === ")") p = Math.max(0, p - 1);
        else if (t.text === "[") b += 1;
        else if (t.text === "]") b = Math.max(0, b - 1);
        else if (t.text === "{") br += 1;
        else if (t.text === "}") br = Math.max(0, br - 1);
        else if (
          p === 0 &&
          b === 0 &&
          br === 0 &&
          (t.text === ":" || t.text === "=" || t.text === ";")
        )
          break;
      }
      pos += 1;
    }
    if (pos === patStart) return "Rust let binding is missing a pattern";
    if (pos < end && isPunct(":")) {
      pos += 1;
      const typeErr = skipType(new Set(["=", ";"]));
      if (typeErr !== undefined)
        return "Rust let binding is missing a type annotation";
    }
    if (pos < end && isPunct("=")) {
      pos += 1;
      if (pos >= end || isPunct(";"))
        return "Rust let binding is missing an initializer expression";
      const initErr = parseExpr(end, false);
      if (initErr !== undefined) return initErr;
      if (pos < end && isKw("else")) {
        pos += 1;
        const elseErr = parseBlock();
        if (elseErr !== undefined) return elseErr;
      }
    }
    if (pos >= end || !isPunct(";"))
      return "Rust let statement must end with ';'";
    pos += 1;
    return undefined;
  };

  const parseIfExpr = (end: number): string | undefined => {
    pos += 1;
    if (pos >= end || isPunct("{"))
      return "Rust if expression is missing a condition";
    if (isKw("let")) {
      pos += 1;
      const patStart = pos;
      let p = 0;
      let b = 0;
      while (pos < end) {
        const t = peek();
        if (t === undefined) break;
        if (t.kind === "punct") {
          if (t.text === "(") p += 1;
          else if (t.text === ")") p = Math.max(0, p - 1);
          else if (t.text === "[") b += 1;
          else if (t.text === "]") b = Math.max(0, b - 1);
          else if (p === 0 && b === 0 && t.text === "=") break;
          else if (p === 0 && b === 0 && t.text === "{")
            return "Rust if let expression is missing '='";
        }
        pos += 1;
      }
      if (pos === patStart || !isPunct("="))
        return "Rust if let expression is malformed";
      pos += 1;
      if (pos >= end || isPunct("{"))
        return "Rust if let expression is missing a scrutinee";
      const err = parseExpr(end, true);
      if (err !== undefined) return err;
    } else {
      const err = parseExpr(end, true);
      if (err !== undefined) return err;
    }
    const thenErr = parseBlock();
    if (thenErr !== undefined) return thenErr;
    if (pos < end && isKw("else")) {
      pos += 1;
      if (pos < end && isKw("if")) return parseIfExpr(end);
      return parseBlock();
    }
    return undefined;
  };

  const parseWhileExpr = (end: number): string | undefined => {
    pos += 1;
    if (pos >= end || isPunct("{"))
      return "Rust while expression is missing a condition";
    if (isKw("let")) {
      pos += 1;
      const patStart = pos;
      let p = 0;
      let b = 0;
      while (pos < end) {
        const t = peek();
        if (t === undefined) break;
        if (t.kind === "punct") {
          if (t.text === "(") p += 1;
          else if (t.text === ")") p = Math.max(0, p - 1);
          else if (t.text === "[") b += 1;
          else if (t.text === "]") b = Math.max(0, b - 1);
          else if (p === 0 && b === 0 && t.text === "=") break;
          else if (p === 0 && b === 0 && t.text === "{")
            return "Rust while let expression is missing '='";
        }
        pos += 1;
      }
      if (pos === patStart || !isPunct("="))
        return "Rust while let expression is malformed";
      pos += 1;
      if (pos >= end || isPunct("{"))
        return "Rust while let expression is missing a scrutinee";
      const err = parseExpr(end, true);
      if (err !== undefined) return err;
    } else {
      const err = parseExpr(end, true);
      if (err !== undefined) return err;
    }
    return parseBlock();
  };

  const parseForExpr = (end: number): string | undefined => {
    pos += 1;
    const patStart = pos;
    let p = 0;
    let b = 0;
    while (pos < end) {
      const t = peek();
      if (t === undefined) break;
      if (t.kind === "punct") {
        if (t.text === "(") p += 1;
        else if (t.text === ")") p = Math.max(0, p - 1);
        else if (t.text === "[") b += 1;
        else if (t.text === "]") b = Math.max(0, b - 1);
        else if (p === 0 && b === 0 && t.text === "{")
          return "Rust for loop is missing 'in'";
      } else if (t.kind === "ident" && t.text === "in" && p === 0 && b === 0) {
        break;
      }
      pos += 1;
    }
    if (pos === patStart || !isKw("in"))
      return "Rust for loop is missing pattern or 'in'";
    pos += 1;
    if (pos >= end || isPunct("{"))
      return "Rust for loop is missing iterator expression";
    const err = parseExpr(end, true);
    if (err !== undefined) return err;
    return parseBlock();
  };

  const parseMatchExpr = (end: number): string | undefined => {
    pos += 1;
    if (pos >= end || isPunct("{"))
      return "Rust match expression is missing a scrutinee";
    const scrErr = parseExpr(end, true);
    if (scrErr !== undefined) return scrErr;
    if (!isPunct("{")) return "Rust match expression is missing '{'";
    const closeMatch = findMatchingBrace(inner, pos);
    if (closeMatch < pos) return "Unmatched '{' in Rust match expression";
    pos += 1;
    while (pos < closeMatch) {
      const patStart = pos;
      let p = 0;
      let b = 0;
      let br = 0;
      while (pos < closeMatch) {
        const t = peek();
        if (t === undefined) break;
        if (t.kind === "punct") {
          if (t.text === "(") p += 1;
          else if (t.text === ")") p = Math.max(0, p - 1);
          else if (t.text === "[") b += 1;
          else if (t.text === "]") b = Math.max(0, b - 1);
          else if (t.text === "{") br += 1;
          else if (t.text === "}") br = Math.max(0, br - 1);
          else if (p === 0 && b === 0 && br === 0 && t.text === "=>") break;
        }
        pos += 1;
      }
      if (pos === patStart || pos >= closeMatch || !isPunct("=>"))
        return "Malformed Rust match arm";
      pos += 1;
      if (pos >= closeMatch) return "Missing Rust match arm body";
      const armStartTok = peek();
      const isBlockArm =
        armStartTok !== undefined &&
        ((armStartTok.kind === "punct" && armStartTok.text === "{") ||
          (armStartTok.kind === "ident" &&
            RUST_BODY_BLOCK_KW.has(armStartTok.text)));
      const armErr = parseExpr(closeMatch, false);
      if (armErr !== undefined) return armErr;
      if (pos < closeMatch) {
        if (isPunct(",")) pos += 1;
        else if (!isBlockArm) return "Expected ',' after Rust match arm";
      }
    }
    if (pos !== closeMatch || !isPunct("}"))
      return "Malformed Rust match block";
    pos += 1;
    return undefined;
  };

  const parseAtomExpr = (
    end: number,
    stopBeforeBrace: boolean
  ): Result.Result<boolean, string> => {
    if (pos >= end) return Result.fail("Unexpected end of Rust expression");
    if (depth >= MAX_DEPTH)
      return Result.fail("Rust expression nesting exceeds maximum depth");

    let sawReturnLike = false;
    while (pos < end) {
      const t = peek();
      if (t === undefined) break;
      if (t.kind === "punct" && RUST_BODY_UNARY_PREFIX_PUNCT.has(t.text)) {
        const op = t.text;
        pos += 1;
        if (op === "&" && pos < end && isKw("mut")) pos += 1;
        if (
          (op === ".." || op === "..=") &&
          (pos >= end ||
            (peek()?.kind === "punct" &&
              RUST_BODY_EXPR_STOP_PUNCT.has(peek()?.text ?? "")) ||
            (stopBeforeBrace && isPunct("{")))
        ) {
          return Result.succeed(false);
        }
        continue;
      }
      if (
        t.kind === "ident" &&
        (t.text === "return" || t.text === "break" || t.text === "continue")
      ) {
        sawReturnLike = true;
        pos += 1;
        if (
          pos >= end ||
          (peek()?.kind === "punct" &&
            RUST_BODY_EXPR_STOP_PUNCT.has(peek()?.text ?? "")) ||
          (stopBeforeBrace && isPunct("{"))
        ) {
          return Result.succeed(false);
        }
        continue;
      }
      if (
        t.kind === "ident" &&
        (t.text === "move" || t.text === "async" || t.text === "const")
      ) {
        if ((t.text === "async" || t.text === "const") && isPunct("{", 1)) {
          pos += 1;
          const bErr = parseBlock();
          if (bErr !== undefined) return Result.fail(bErr);
          return Result.succeed(true);
        }
        if (t.text === "move" || t.text === "async") {
          pos += 1;
          continue;
        }
      }
      break;
    }

    if (pos >= end)
      return sawReturnLike
        ? Result.succeed(false)
        : Result.fail("Incomplete Rust expression after prefix operator");

    const tok = peek();
    if (tok === undefined)
      return Result.fail("Unexpected end of Rust expression");

    let endedWithBlock = false;

    if (tok.kind === "number" || tok.kind === "string" || tok.kind === "char") {
      pos += 1;
    } else if (tok.kind === "ident" && RUST_BODY_LITERAL_KW.has(tok.text)) {
      pos += 1;
    } else if (tok.kind === "punct" && tok.text === "||") {
      pos += 1;
      if (pos < end && isPunct("->")) {
        pos += 1;
        const tErr = skipType(new Set(["{"]));
        if (tErr !== undefined) return Result.fail(tErr);
      }
      const bErr = parseExpr(end, stopBeforeBrace);
      if (bErr !== undefined) return Result.fail(bErr);
      return Result.succeed(false);
    } else if (tok.kind === "punct" && tok.text === "|") {
      pos += 1;
      while (pos < end && !isPunct("|")) {
        if (isPunct("(") || isPunct("[") || isPunct("{")) {
          const sErr = skipDelim();
          if (sErr !== undefined) return Result.fail(sErr);
        } else {
          pos += 1;
        }
      }
      if (pos >= end || !isPunct("|"))
        return Result.fail("Unterminated Rust closure parameter list");
      pos += 1;
      if (pos < end && isPunct("->")) {
        pos += 1;
        const tErr = skipType(new Set(["{"]));
        if (tErr !== undefined) return Result.fail(tErr);
      }
      const bErr = parseExpr(end, stopBeforeBrace);
      if (bErr !== undefined) return Result.fail(bErr);
      return Result.succeed(false);
    } else if (tok.kind === "punct" && tok.text === "(") {
      const closeP = findMatchingDelim(inner, pos, "(", ")");
      if (closeP < pos) return Result.fail("Unmatched '(' in Rust body");
      pos += 1;
      depth += 1;
      while (pos < closeP) {
        const eErr = parseExpr(closeP, false);
        if (eErr !== undefined) {
          depth -= 1;
          return Result.fail(eErr);
        }
        if (pos < closeP) {
          if (!isPunct(",")) {
            depth -= 1;
            return Result.fail("Expected ',' in Rust tuple or group");
          }
          pos += 1;
        }
      }
      depth -= 1;
      pos = closeP + 1;
    } else if (tok.kind === "punct" && tok.text === "[") {
      const closeB = findMatchingDelim(inner, pos, "[", "]");
      if (closeB < pos) return Result.fail("Unmatched '[' in Rust body");
      pos += 1;
      depth += 1;
      if (pos < closeB) {
        const firstErr = parseExpr(closeB, false);
        if (firstErr !== undefined) {
          depth -= 1;
          return Result.fail(firstErr);
        }
        if (pos < closeB && isPunct(";")) {
          pos += 1;
          const countErr = parseExpr(closeB, false);
          if (countErr !== undefined) {
            depth -= 1;
            return Result.fail(countErr);
          }
        } else {
          while (pos < closeB) {
            if (!isPunct(",")) {
              depth -= 1;
              return Result.fail("Expected ',' in Rust array literal");
            }
            pos += 1;
            if (pos >= closeB) break;
            const elemErr = parseExpr(closeB, false);
            if (elemErr !== undefined) {
              depth -= 1;
              return Result.fail(elemErr);
            }
          }
        }
      }
      depth -= 1;
      pos = closeB + 1;
    } else if (tok.kind === "punct" && tok.text === "{") {
      const bErr = parseBlock();
      if (bErr !== undefined) return Result.fail(bErr);
      endedWithBlock = true;
    } else if (
      tok.kind === "ident" &&
      tok.text === "unsafe" &&
      isPunct("{", 1)
    ) {
      pos += 1;
      const bErr = parseBlock();
      if (bErr !== undefined) return Result.fail(bErr);
      endedWithBlock = true;
    } else if (tok.kind === "ident" && tok.text === "if") {
      const iErr = parseIfExpr(end);
      if (iErr !== undefined) return Result.fail(iErr);
      endedWithBlock = true;
    } else if (tok.kind === "ident" && tok.text === "while") {
      const wErr = parseWhileExpr(end);
      if (wErr !== undefined) return Result.fail(wErr);
      endedWithBlock = true;
    } else if (tok.kind === "ident" && tok.text === "for") {
      const fErr = parseForExpr(end);
      if (fErr !== undefined) return Result.fail(fErr);
      endedWithBlock = true;
    } else if (tok.kind === "ident" && tok.text === "loop") {
      pos += 1;
      const lErr = parseBlock();
      if (lErr !== undefined) return Result.fail(lErr);
      endedWithBlock = true;
    } else if (tok.kind === "ident" && tok.text === "match") {
      const mErr = parseMatchExpr(end);
      if (mErr !== undefined) return Result.fail(mErr);
      endedWithBlock = true;
    } else if (
      (tok.kind === "ident" && !RUST_BODY_INVALID_PRIMARY_KW.has(tok.text)) ||
      (tok.kind === "punct" && tok.text === "::")
    ) {
      if (isPunct("::")) pos += 1;
      if (peek()?.kind !== "ident")
        return Result.fail("Expected identifier in Rust path");
      pos += 1;
      while (pos < end && isPunct("::")) {
        pos += 1;
        if (pos < end && isPunct("<")) {
          const gErr = skipGenericArgsAtPos();
          if (gErr !== undefined) return Result.fail(gErr);
          continue;
        }
        if (peek()?.kind !== "ident")
          return Result.fail("Expected path segment after '::' in Rust body");
        pos += 1;
      }
      if (
        pos < end &&
        isPunct("!") &&
        (isPunct("(", 1) || isPunct("[", 1) || isPunct("{", 1))
      ) {
        pos += 1;
        const sErr = skipDelim();
        if (sErr !== undefined) return Result.fail(sErr);
      } else if (!stopBeforeBrace && pos < end && isPunct("{")) {
        const sErr = skipDelim();
        if (sErr !== undefined) return Result.fail(sErr);
      }
    } else {
      return Result.fail(
        `Unexpected token '${tok.text}' in Rust replacement body`
      );
    }

    while (pos < end) {
      if (isPunct("?")) {
        pos += 1;
        endedWithBlock = false;
        continue;
      }
      if (isPunct(".")) {
        pos += 1;
        const field = peek();
        if (
          field === undefined ||
          (field.kind !== "ident" && field.kind !== "number")
        )
          return Result.fail("Expected field or method name after '.'");
        pos += 1;
        if (pos + 1 < end && isPunct("::") && isPunct("<", 1)) {
          pos += 1;
          const gErr = skipGenericArgsAtPos();
          if (gErr !== undefined) return Result.fail(gErr);
        }
        endedWithBlock = false;
        continue;
      }
      if (isPunct("(")) {
        const closeP = findMatchingDelim(inner, pos, "(", ")");
        if (closeP < pos) return Result.fail("Unmatched '(' in Rust call");
        pos += 1;
        depth += 1;
        while (pos < closeP) {
          const aErr = parseExpr(closeP, false);
          if (aErr !== undefined) {
            depth -= 1;
            return Result.fail(aErr);
          }
          if (pos < closeP) {
            if (!isPunct(",")) {
              depth -= 1;
              return Result.fail("Expected ',' in Rust call arguments");
            }
            pos += 1;
          }
        }
        depth -= 1;
        pos = closeP + 1;
        endedWithBlock = false;
        continue;
      }
      if (isPunct("[")) {
        const closeB = findMatchingDelim(inner, pos, "[", "]");
        if (closeB < pos) return Result.fail("Unmatched '[' in Rust index");
        pos += 1;
        depth += 1;
        if (pos >= closeB) {
          depth -= 1;
          return Result.fail("Empty Rust index expression");
        }
        const iErr = parseExpr(closeB, false);
        depth -= 1;
        if (iErr !== undefined) return Result.fail(iErr);
        if (pos !== closeB)
          return Result.fail("Unexpected tokens in Rust index expression");
        pos = closeB + 1;
        endedWithBlock = false;
        continue;
      }
      if (isKw("as")) {
        pos += 1;
        const stopSet = new Set([
          ...RUST_BODY_BINARY_OPS,
          ...RUST_BODY_EXPR_STOP_PUNCT,
          "?",
          ".",
          "(",
          "[",
          "{",
          "as",
        ]);
        const tErr = skipType(stopSet);
        if (tErr !== undefined) return Result.fail(tErr);
        endedWithBlock = false;
        continue;
      }
      break;
    }

    return Result.succeed(endedWithBlock);
  };

  const parseExprWithInfo = (
    end: number,
    stopBeforeBrace: boolean
  ): Result.Result<boolean, string> => {
    const first = parseAtomExpr(end, stopBeforeBrace);
    if (Result.isFailure(first)) return first;
    let endedWithBlock = first.success;
    while (pos < end) {
      const t = peek();
      if (t?.kind !== "punct" || !RUST_BODY_BINARY_OPS.has(t.text)) break;
      const op = t.text;
      pos += 1;
      if (
        (op === ".." || op === "..=") &&
        (pos >= end ||
          (peek()?.kind === "punct" &&
            RUST_BODY_EXPR_STOP_PUNCT.has(peek()?.text ?? "")) ||
          (stopBeforeBrace && isPunct("{")))
      ) {
        return Result.succeed(false);
      }
      const rhs = parseAtomExpr(end, stopBeforeBrace);
      if (Result.isFailure(rhs)) return rhs;
      endedWithBlock = rhs.success;
    }
    return Result.succeed(endedWithBlock);
  };

  const parseExpr = (
    end: number,
    stopBeforeBrace: boolean
  ): string | undefined => {
    const res = parseExprWithInfo(end, stopBeforeBrace);
    return Result.isFailure(res) ? res.failure : undefined;
  };

  const parseBlockContent = (
    end: number,
    allowTailExpr: boolean
  ): string | undefined => {
    while (pos < end) {
      if (isPunct(";")) {
        pos += 1;
        continue;
      }
      if (isKw("let")) {
        const lErr = parseLetStmt(end);
        if (lErr !== undefined) return lErr;
        continue;
      }
      const res = parseExprWithInfo(end, false);
      if (Result.isFailure(res)) return res.failure;
      const endedWithBlock = res.success;
      if (pos < end && isPunct(";")) {
        pos += 1;
        continue;
      }
      if (pos >= end && allowTailExpr) return undefined;
      if (endedWithBlock) continue;
      const next = peek();
      return `Unexpected token '${next?.text ?? ""}' in Rust replacement body`;
    }
    return atEnd() || pos === end
      ? undefined
      : "Unexpected trailing tokens in Rust replacement body";
  };

  return parseBlockContent(inner.length, true);
};

const selectOccurrence = (
  edits: ReadonlyArray<ReplacementEdit>,
  occurrence: number | undefined,
  label: string
): Result.Result<
  ReplacementEdit,
  readonly [TargetedMutationViolationCode, string]
> => {
  if (edits.length === 0)
    return Result.fail(["target-missing", `No matching ${label} found`]);
  if (occurrence === undefined) {
    if (edits.length > 1)
      return Result.fail([
        "target-ambiguous",
        `Ambiguous ${label}: found ${String(edits.length)} matches; specify occurrence index`,
      ]);
    const only = edits[0];
    return only !== undefined
      ? Result.succeed(only)
      : Result.fail(["target-missing", `No matching ${label} found`]);
  }
  if (
    !Number.isSafeInteger(occurrence) ||
    occurrence < 0 ||
    Object.is(occurrence, -0)
  )
    return Result.fail([
      "occurrence-out-of-range",
      `Invalid occurrence index for ${label}`,
    ]);
  if (occurrence >= edits.length)
    return Result.fail([
      "occurrence-out-of-range",
      `Occurrence ${String(occurrence)} out of range for ${label} (found ${String(edits.length)})`,
    ]);
  const chosen = edits[occurrence];
  return chosen !== undefined
    ? Result.succeed(chosen)
    : Result.fail([
        "occurrence-out-of-range",
        `Occurrence ${String(occurrence)} out of range for ${label}`,
      ]);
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

export const applyTargetedMutation = (input: {
  readonly source: string;
  readonly entry: TargetedMutationEntry;
}): AppliedMutationResult => {
  const { source, entry } = input;
  const kind = entryKindOf(entry);
  const lang = resolveLanguage(entry.file, entry.language);
  const declaredLang: MutationLanguage = entry.language ?? lang ?? "auto";

  if (source.length > MAX_TARGETED_MUTATION_SOURCE_CHARS)
    return makeFailedApply(
      entry,
      declaredLang,
      "oversized-input",
      `Source ${entry.file} exceeds ${String(MAX_TARGETED_MUTATION_SOURCE_CHARS)} characters`
    );

  if (entry.kind === undefined || entry.kind === "findReplace") {
    const fr = entry;
    if (fr.find === fr.replace)
      return makeFailedApply(
        entry,
        declaredLang,
        "noop-mutation",
        `findReplace mutation ${entry.id} changes nothing`
      );
    const idx = Str.indexOf(fr.find)(source);
    if (Option.isNone(idx))
      return makeFailedApply(
        entry,
        declaredLang,
        "target-missing",
        `Pattern not found in ${entry.file}`
      );
    const nextIdx = Str.indexOf(fr.find, idx.value + 1)(source);
    if (Option.isSome(nextIdx))
      return makeFailedApply(
        entry,
        declaredLang,
        "target-ambiguous",
        `Pattern matched multiple locations in ${entry.file}`
      );
    const span: ReplacementSpan = {
      start: idx.value,
      end: idx.value + fr.find.length,
    };
    const mutatedSource = spliceSpan(source, span, fr.replace);
    return {
      id: entry.id,
      file: entry.file,
      kind,
      applied: true,
      language: declaredLang,
      mutatedSource,
      replacementSpan: span,
    };
  }
  if (!("symbol" in entry))
    return makeFailedApply(
      entry,
      declaredLang,
      "invalid-input",
      `Missing target symbol on ${entry.id}`
    );

  if (lang === undefined)
    return makeFailedApply(
      entry,
      declaredLang,
      "unsupported-language",
      `Unsupported source language for AST-safe mutation on ${entry.file}`
    );

  const symbol = entry.symbol;
  if (lang === "rust") {
    const scanned = scanRustTokens(source);
    if (Result.isFailure(scanned))
      return makeFailedApply(
        entry,
        lang,
        "source-parse-error",
        scanned.failure
      );
    const code = codeTokensOf(scanned.success);
    if (!checkRustBalancedDelims(code))
      return makeFailedApply(
        entry,
        lang,
        "source-parse-error",
        `Unbalanced delimiters in Rust source ${entry.file}`
      );
    const found = findRustTargets(code, symbol);
    if (found.matches.length === 0)
      return makeFailedApply(
        entry,
        lang,
        found.nonFunctionHits > 0 ? "target-not-function" : "target-missing",
        found.nonFunctionHits > 0
          ? `Symbol ${symbol} in ${entry.file} is not a function`
          : `Function symbol ${symbol} not found in ${entry.file}`
      );
    if (found.matches.length > 1)
      return makeFailedApply(
        entry,
        lang,
        "target-ambiguous",
        `Function symbol ${symbol} is ambiguous (${String(found.matches.length)} definitions) in ${entry.file}`
      );
    const target = found.matches[0];
    if (target === undefined)
      return makeFailedApply(
        entry,
        lang,
        "target-missing",
        `Function symbol ${symbol} not found in ${entry.file}`
      );

    let edit: ReplacementEdit;
    if (entry.kind === "mutateFnBody") {
      const trimmed = Str.trim(entry.body);
      if (trimmed === "")
        return makeFailedApply(
          entry,
          lang,
          "invalid-input",
          "Replacement function body must be non-blank"
        );
      const text =
        Str.startsWith("{")(trimmed) && Str.endsWith("}")(trimmed)
          ? trimmed
          : `{ ${trimmed} }`;
      const bodyScan = scanRustTokens(text);
      if (Result.isFailure(bodyScan))
        return makeFailedApply(
          entry,
          lang,
          "mutation-parse-error",
          bodyScan.failure
        );
      const bodyErr = validateRustBodyTokens(codeTokensOf(bodyScan.success));
      if (bodyErr !== undefined)
        return makeFailedApply(entry, lang, "mutation-parse-error", bodyErr);
      edit = { span: target.bodySpan, text };
    } else if (entry.kind === "flipGuard") {
      const collected = collectRustGuardEdits(
        source,
        code,
        target,
        entry.mode ?? "auto"
      );
      if (Result.isFailure(collected))
        return makeFailedApply(
          entry,
          lang,
          "mutation-parse-error",
          collected.failure
        );
      const picked = selectOccurrence(
        collected.success,
        entry.occurrence,
        `guard in ${symbol}`
      );
      if (Result.isFailure(picked))
        return makeFailedApply(
          entry,
          lang,
          picked.failure[0],
          picked.failure[1]
        );
      edit = picked.success;
    } else {
      const fromNorm = parseNormalizedNumeric(entry.from, "rust");
      const toNorm = parseNormalizedNumeric(entry.to, "rust");
      if (fromNorm === undefined || toNorm === undefined)
        return makeFailedApply(
          entry,
          lang,
          "invalid-input",
          "Invalid numeric literal specification"
        );
      if (numericsMatch(fromNorm, toNorm))
        return makeFailedApply(
          entry,
          lang,
          "noop-mutation",
          `Numeric literal replacement ${fromNorm.raw} -> ${toNorm.raw} is a no-op`
        );
      const edits = collectRustNumericEdits(
        code,
        target,
        fromNorm,
        toNorm.raw,
        toNorm
      );
      const picked = selectOccurrence(
        edits,
        entry.occurrence,
        `numeric literal ${fromNorm.raw} in ${symbol}`
      );
      if (Result.isFailure(picked))
        return makeFailedApply(
          entry,
          lang,
          picked.failure[0],
          picked.failure[1]
        );
      edit = picked.success;
    }

    const mutatedSource = spliceSpan(source, edit.span, edit.text);
    if (mutatedSource === source)
      return makeFailedApply(
        entry,
        lang,
        "noop-mutation",
        `Mutation ${entry.id} produced no change`
      );
    const reScanned = scanRustTokens(mutatedSource);
    if (
      Result.isFailure(reScanned) ||
      !checkRustBalancedDelims(codeTokensOf(reScanned.success))
    )
      return makeFailedApply(
        entry,
        lang,
        "mutation-parse-error",
        `Mutated Rust source for ${entry.id} failed delimiter/lexer check`
      );
    return {
      id: entry.id,
      file: entry.file,
      kind,
      symbol,
      applied: true,
      language: lang,
      mutatedSource,
      replacementSpan: edit.span,
    };
  }

  let parsed;
  try {
    parsed = parse(source, jsParserOptions(entry.file, lang));
  } catch (err) {
    return makeFailedApply(
      entry,
      lang,
      "source-parse-error",
      `Failed to parse ${entry.file}: ${err instanceof Error ? err.message : String(err)}`
    );
  }
  if (parsed.errors.length > 0)
    return makeFailedApply(
      entry,
      lang,
      "source-parse-error",
      `Source ${entry.file} has syntax errors: ${parsed.errors[0]?.message ?? "parse error"}`
    );

  const programNode: unknown = parsed.program;
  if (!isJsNode(programNode))
    return makeFailedApply(
      entry,
      lang,
      "source-parse-error",
      `Failed to parse AST program for ${entry.file}`
    );
  const found = findJsTargets(programNode, symbol);
  if (found.matches.length === 0)
    return makeFailedApply(
      entry,
      lang,
      found.nonFunctionHits > 0 ? "target-not-function" : "target-missing",
      found.nonFunctionHits > 0
        ? `Symbol ${symbol} in ${entry.file} is not a function`
        : `Function symbol ${symbol} not found in ${entry.file}`
    );
  if (found.matches.length > 1)
    return makeFailedApply(
      entry,
      lang,
      "target-ambiguous",
      `Function symbol ${symbol} is ambiguous (${String(found.matches.length)} definitions) in ${entry.file}`
    );
  const target = found.matches[0];
  if (target === undefined)
    return makeFailedApply(
      entry,
      lang,
      "target-missing",
      `Function symbol ${symbol} not found in ${entry.file}`
    );

  const bodySpan = nodeSpan(target.bodyNode);
  if (bodySpan === undefined)
    return makeFailedApply(
      entry,
      lang,
      "source-parse-error",
      `Missing AST span for body of ${symbol}`
    );

  let edit: ReplacementEdit;
  const targetBodyPath =
    entry.kind === "mutateFnBody"
      ? findNodePath(programNode, target.bodyNode)
      : undefined;
  if (entry.kind === "mutateFnBody") {
    if (targetBodyPath === undefined)
      return makeFailedApply(
        entry,
        lang,
        "source-parse-error",
        `Unable to locate AST path for body of ${symbol}`
      );
    const trimmed = Str.trim(entry.body);
    if (trimmed === "")
      return makeFailedApply(
        entry,
        lang,
        "invalid-input",
        "Replacement function body must be non-blank"
      );
    const isBlockText =
      Str.startsWith("{")(trimmed) && Str.endsWith("}")(trimmed);
    const text =
      target.isConciseArrow || isBlockText ? trimmed : `{ ${trimmed} }`;
    const isAsync = target.fnNode["async"] === true;
    const isGenerator = target.fnNode["generator"] === true;
    const probeSource = target.isConciseArrow
      ? `const __proofseam_probe__ = ${isAsync ? "async " : ""}() => ${text};`
      : `${isAsync ? "async " : ""}function${isGenerator ? "*" : ""} __proofseam_probe__() ${text}`;
    try {
      const probe = parse(probeSource, jsParserOptions(entry.file, lang));
      const probeBody = probe.program.body;
      if (probe.errors.length > 0 || probeBody.length !== 1)
        return makeFailedApply(
          entry,
          lang,
          "mutation-parse-error",
          `Replacement body for ${entry.id} escapes target function body`
        );
      const stmt = probeBody[0];
      if (target.isConciseArrow) {
        const decls =
          stmt !== undefined &&
          stmt.type === "VariableDeclaration" &&
          Arr.isArray(stmt.declarations)
            ? stmt.declarations
            : [];
        const firstDecl = decls[0];
        if (
          decls.length !== 1 ||
          firstDecl?.init?.type !== "ArrowFunctionExpression"
        )
          return makeFailedApply(
            entry,
            lang,
            "mutation-parse-error",
            `Replacement body for concise arrow ${entry.id} must be a single expression or block`
          );
      } else if (stmt?.type !== "FunctionDeclaration") {
        return makeFailedApply(
          entry,
          lang,
          "mutation-parse-error",
          `Replacement body for ${entry.id} must be a single block`
        );
      }
    } catch (err) {
      return makeFailedApply(
        entry,
        lang,
        "mutation-parse-error",
        `Replacement body for ${entry.id} failed to parse: ${err instanceof Error ? err.message : String(err)}`
      );
    }
    edit = { span: bodySpan, text };
  } else if (entry.kind === "flipGuard") {
    const edits = collectJsGuardEdits(
      source,
      target.bodyNode,
      entry.mode ?? "auto"
    );
    const picked = selectOccurrence(
      edits,
      entry.occurrence,
      `guard in ${symbol}`
    );
    if (Result.isFailure(picked))
      return makeFailedApply(entry, lang, picked.failure[0], picked.failure[1]);
    edit = picked.success;
  } else {
    const fromNorm = parseNormalizedNumeric(entry.from, lang);
    const toNorm = parseNormalizedNumeric(entry.to, lang);
    if (fromNorm === undefined || toNorm === undefined)
      return makeFailedApply(
        entry,
        lang,
        "invalid-input",
        "Invalid numeric literal specification"
      );
    if (numericsMatch(fromNorm, toNorm))
      return makeFailedApply(
        entry,
        lang,
        "noop-mutation",
        `Numeric literal replacement ${fromNorm.raw} -> ${toNorm.raw} is a no-op`
      );
    const edits = collectJsNumericEdits(
      source,
      target.bodyNode,
      fromNorm,
      toNorm.raw,
      lang
    );
    const picked = selectOccurrence(
      edits,
      entry.occurrence,
      `numeric literal ${fromNorm.raw} in ${symbol}`
    );
    if (Result.isFailure(picked))
      return makeFailedApply(entry, lang, picked.failure[0], picked.failure[1]);
    edit = picked.success;
  }

  const mutatedSource = spliceSpan(source, edit.span, edit.text);
  if (mutatedSource === source)
    return makeFailedApply(
      entry,
      lang,
      "noop-mutation",
      `Mutation ${entry.id} produced no change`
    );

  let reparsed;
  try {
    reparsed = parse(mutatedSource, jsParserOptions(entry.file, lang));
  } catch (err) {
    return makeFailedApply(
      entry,
      lang,
      "mutation-parse-error",
      `Mutated source for ${entry.id} failed to parse: ${err instanceof Error ? err.message : String(err)}`
    );
  }
  if (reparsed.errors.length > 0)
    return makeFailedApply(
      entry,
      lang,
      "mutation-parse-error",
      `Mutated source for ${entry.id} has syntax error: ${reparsed.errors[0]?.message ?? "parse error"}`
    );
  if (
    entry.kind === "mutateFnBody" &&
    targetBodyPath !== undefined &&
    !astMatchesOutsidePath(programNode, reparsed.program, targetBodyPath)
  ) {
    return makeFailedApply(
      entry,
      lang,
      "mutation-parse-error",
      `Mutated body for ${entry.id} modified AST structure outside target function body`
    );
  }

  return {
    id: entry.id,
    file: entry.file,
    kind,
    symbol,
    applied: true,
    language: lang,
    mutatedSource,
    replacementSpan: edit.span,
  };
};

const RUNTIME_CRASH_CASE_RE =
  /\b(?:SyntaxError|ReferenceError|TypeError|RangeError|EvalError|URIError|AggregateError|InternalError|SystemError|FatalError|Cannot find module|Module not found|ERR_MODULE_NOT_FOUND|ENOENT|EACCES|SIGSEGV|SIGABRT)\b/u;
const RUNTIME_CRASH_ICASE_RE =
  /fatal error:|segmentation fault|\bpanicked at\b|\bpanic:/iu;
const isRuntimeCrash = (text: string): boolean =>
  RUNTIME_CRASH_CASE_RE.test(text) || RUNTIME_CRASH_ICASE_RE.test(text);
const COMPILE_ERROR_LINE_RE = /\berror TS\d+\b|^error(?:\[E\d+\])?:\s/mu;
const COMPILE_ERROR_CODE_RE = /error\[E\d+\]/u;
const isCompileError = (text: string): boolean =>
  COMPILE_ERROR_LINE_RE.test(text) || COMPILE_ERROR_CODE_RE.test(text);
const isGenericCrash = (text: string): boolean =>
  isRuntimeCrash(text) || isCompileError(text);
const RUST_SOURCE_EXCERPT_LINE_RE = /^\s*\d*\s*\|/u;

const EVIDENCE_SKIP_KEYS = new Set([
  "expected",
  "expectedInvariantId",
  "expectedErrorCode",
  "expectedInvariant",
  "expectedCode",
  "reference",
  "referenceValue",
  "spec",
  "contract",
  "config",
  "input",
]);

const INVARIANT_KV_RE =
  /(?:^|[^A-Za-z0-9_])(?:invariantId|invariant_id|INVARIANT_ID)\s*[:=]\s*["']?([A-Za-z0-9][A-Za-z0-9_.:/#-]*)["']?(?![A-Za-z0-9_.:/#-])/gu;
const INVARIANT_BRACKET_RE =
  /\[invariant:\s*([A-Za-z0-9][A-Za-z0-9_.:/#-]*)\]/gu;
const ERROR_CODE_KV_RE =
  /(?:^|[^A-Za-z0-9_])(?:errorCode|error_code|ERROR_CODE)\s*[:=]\s*["']?([A-Za-z0-9][A-Za-z0-9_.:/#-]*)["']?(?![A-Za-z0-9_.:/#-])/gu;
const ERROR_BRACKET_RE =
  /\[error:\s*([A-Za-z0-9][A-Za-z0-9_.:/#-]*)\]|error\[([A-Za-z0-9]+)\]:/gu;

const addIfToken = (target: Set<string>, v: unknown): void => {
  if (isAttributionToken(v)) target.add(v);
};

const collectJsonKillFields = (
  value: unknown,
  invariantIds: Set<string>,
  errorCodes: Set<string>,
  depth = 0
): void => {
  if (depth > 16 || value === null || typeof value !== "object") return;
  if (Arr.isArray(value)) {
    for (const item of value)
      collectJsonKillFields(item, invariantIds, errorCodes, depth + 1);
    return;
  }
  if (!isPlainRecord(value)) return;
  for (const [k, v] of Rec.toEntries(value)) {
    if (EVIDENCE_SKIP_KEYS.has(k)) continue;
    if (k === "invariantId" || k === "invariant_id")
      addIfToken(invariantIds, v);
    else if (k === "observedInvariantIds" && Arr.isArray(v)) {
      for (const item of v) addIfToken(invariantIds, item);
    } else if (k === "errorCode" || k === "error_code" || k === "code")
      addIfToken(errorCodes, v);
    else if (k === "observedErrorCodes" && Arr.isArray(v)) {
      for (const item of v) addIfToken(errorCodes, item);
    } else if (typeof v === "object" && v !== null) {
      collectJsonKillFields(v, invariantIds, errorCodes, depth + 1);
    }
  }
};

export interface ParsedKillOutput {
  readonly invariantIds: ReadonlyArray<string>;
  readonly errorCodes: ReadonlyArray<string>;
  readonly genericCrash: boolean;
}

export const parseStructuredKillOutput = (output: string): ParsedKillOutput => {
  const invariantIds = new Set<string>();
  const errorCodes = new Set<string>();
  const bounded = Str.slice(0, MAX_TARGETED_MUTATION_OUTPUT_CHARS)(output);
  const genericCrash = isGenericCrash(bounded);

  const trimmedAll = Str.trim(bounded);
  const wholeParsed =
    Str.startsWith("{")(trimmedAll) || Str.startsWith("[")(trimmedAll)
      ? parseStrictJson(trimmedAll)
      : undefined;
  if (wholeParsed !== undefined && Result.isSuccess(wholeParsed)) {
    collectJsonKillFields(wholeParsed.success, invariantIds, errorCodes);
    return {
      invariantIds: sortedUnique(invariantIds),
      errorCodes: sortedUnique(errorCodes),
      genericCrash,
    };
  }

  const lines = Str.split("\n")(bounded);
  const textLines: Array<string> = [];
  for (const rawLine of lines) {
    const line = Str.trim(rawLine);
    if (Str.startsWith("{")(line) || Str.startsWith("[")(line)) {
      const parsed = parseStrictJson(line);
      if (Result.isSuccess(parsed)) {
        collectJsonKillFields(parsed.success, invariantIds, errorCodes);
        continue;
      }
    }
    if (RUST_SOURCE_EXCERPT_LINE_RE.test(rawLine)) continue;
    textLines.push(rawLine);
  }

  const freeText = Arr.join(textLines, "\n");
  for (const re of [INVARIANT_KV_RE, INVARIANT_BRACKET_RE]) {
    for (const m of Str.matchAll(re)(freeText)) {
      addIfToken(invariantIds, m[1]);
    }
  }
  for (const m of Str.matchAll(ERROR_CODE_KV_RE)(freeText)) {
    addIfToken(errorCodes, m[1]);
  }
  for (const m of Str.matchAll(ERROR_BRACKET_RE)(freeText)) {
    addIfToken(errorCodes, m[1] ?? m[2]);
  }

  return {
    invariantIds: sortedUnique(invariantIds),
    errorCodes: sortedUnique(errorCodes),
    genericCrash,
  };
};

export const evaluateKillAttribution = (input: {
  readonly id: string;
  readonly expectedInvariantId?: string;
  readonly expectedErrorCode?: string;
  readonly expectCompileError?: boolean;
  readonly observation: MutationKillObservation;
}): KillAttributionResult => {
  const { id, expectedInvariantId, expectedErrorCode, observation } = input;
  const parsed = parseStructuredKillOutput(observation.output ?? "");
  const observedInvSet = new Set<string>([
    ...parsed.invariantIds,
    ...(observation.observedInvariantIds ?? []),
  ]);
  const observedErrSet = new Set<string>([
    ...parsed.errorCodes,
    ...(observation.observedErrorCodes ?? []),
  ]);
  const observedInvariantIds = sortedUnique(observedInvSet);
  const observedErrorCodes = sortedUnique(observedErrSet);
  const meta = {
    id,
    ...(expectedInvariantId === undefined ? {} : { expectedInvariantId }),
    ...(expectedErrorCode === undefined ? {} : { expectedErrorCode }),
    observedInvariantIds,
    observedErrorCodes,
  };

  if (observation.timedOut === true) {
    return {
      ...meta,
      status: "TIMED_OUT",
      killed: false,
      reason: "mutant run timed out",
    };
  }
  if (observation.exitCode === 0) {
    return {
      ...meta,
      status: "SURVIVED",
      killed: false,
      reason: "mutant command exited 0",
    };
  }
  if (observation.setupError === true) {
    return {
      ...meta,
      status: "COMPILE_OR_SETUP_ERROR",
      killed: false,
      reason: "mutant failed due to setup error instead of invariant kill",
    };
  }
  if (observation.compileError === true && input.expectCompileError !== true) {
    return {
      ...meta,
      status: "COMPILE_OR_SETUP_ERROR",
      killed: false,
      reason: "mutant failed due to compile error instead of invariant kill",
    };
  }
  const outputText = observation.output ?? "";
  const isAllowedCompileError =
    input.expectCompileError === true &&
    !isRuntimeCrash(outputText) &&
    (observation.compileError === true || isCompileError(outputText));
  if (parsed.genericCrash && !isAllowedCompileError) {
    return {
      ...meta,
      status: "WRONG_KILL",
      killed: false,
      reason:
        "mutant exited non-zero from unrelated syntax/compile/runtime crash",
    };
  }
  const hasExpectation =
    expectedInvariantId !== undefined || expectedErrorCode !== undefined;
  if (!hasExpectation) {
    return {
      ...meta,
      status: "KILLED",
      killed: true,
      reason: `mutant killed with exit code ${String(observation.exitCode)}`,
    };
  }

  const invOk =
    expectedInvariantId === undefined ||
    observedInvSet.has(expectedInvariantId);
  const errOk =
    expectedErrorCode === undefined || observedErrSet.has(expectedErrorCode);
  if (invOk && errOk) {
    return {
      ...meta,
      status: "KILLED",
      killed: true,
      reason: "mutant killed by expected invariant/error attribution",
    };
  }

  const otherInvariant = Arr.some(
    observedInvariantIds,
    (x) => x !== expectedInvariantId
  );
  const otherErrorCode = Arr.some(
    observedErrorCodes,
    (x) => x !== expectedErrorCode
  );
  const isMasked =
    !parsed.genericCrash &&
    ((expectedInvariantId !== undefined && !invOk && otherInvariant) ||
      (expectedErrorCode !== undefined && !errOk && otherErrorCode));

  if (isMasked) {
    return {
      ...meta,
      status: "MASKED_KILL",
      killed: false,
      reason: "mutant was masked by a different invariant or error code",
    };
  }
  return {
    ...meta,
    status: "WRONG_KILL",
    killed: false,
    reason: parsed.genericCrash
      ? "mutant exited non-zero from unrelated syntax/compile/setup crash"
      : "mutant exited non-zero without matching expected invariant/error attribution",
  };
};

export const targetedMutationSourcePaths = (
  input: TargetedMutationInput
): ReadonlyArray<string> => sortedUnique(Arr.map(input.mutants, (m) => m.file));

const failureSignature = (obs: MutationKillObservation): string => {
  const bounded = Str.slice(
    0,
    MAX_TARGETED_MUTATION_OUTPUT_CHARS
  )(obs.output ?? "");
  const outDigest = digestOf("targeted-mutation-output/1", [bounded]);
  return `${String(obs.exitCode)}:${outDigest}`;
};

const evaluateDecoded = (
  input: TargetedMutationInput,
  sources: ReadonlyArray<TargetedMutationSource>
): TargetedMutationVerdict => {
  const violations: Array<TargetedMutationFinding> = [];
  const mutations: Array<AppliedMutationResult> = [];
  const attributions: Array<KillAttributionResult> = [];

  if (input.mutants.length === 0) {
    violations.push({
      code: "empty-mutants",
      target: "<input>",
      message: "At least one mutant must be declared",
    });
  }
  if (input.mutants.length > MAX_TARGETED_MUTATION_MUTANTS) {
    return refuseTargetedMutationWithCode({
      message: `Too many mutants: ${String(input.mutants.length)} > ${String(MAX_TARGETED_MUTATION_MUTANTS)}`,
      code: "oversized-input",
    });
  }
  if (
    input.observations !== undefined &&
    input.observations.length > MAX_TARGETED_MUTATION_MUTANTS
  ) {
    return refuseTargetedMutationWithCode({
      message: `Too many observations: ${String(input.observations.length)} > ${String(MAX_TARGETED_MUTATION_MUTANTS)}`,
      code: "oversized-input",
    });
  }

  const sourceCounts = new Map<string, number>();
  const oversizedSourcePaths = new Set<string>();
  for (const s of sources) {
    sourceCounts.set(s.path, (sourceCounts.get(s.path) ?? 0) + 1);
    if (
      s.content !== null &&
      s.content.length > MAX_TARGETED_MUTATION_SOURCE_CHARS
    ) {
      oversizedSourcePaths.add(s.path);
    }
  }
  const duplicateSourcePaths = new Set<string>();
  for (const [p, count] of sourceCounts) {
    if (count > 1) duplicateSourcePaths.add(p);
  }
  for (const dupPath of sortedUnique(duplicateSourcePaths)) {
    violations.push({
      code: "duplicate-source-path",
      target: dupPath,
      file: dupPath,
      message: `Duplicate source path: ${dupPath}`,
    });
  }
  for (const bigPath of sortedUnique(oversizedSourcePaths)) {
    violations.push({
      code: "oversized-input",
      target: bigPath,
      file: bigPath,
      message: `Source file ${bigPath} exceeds ${String(MAX_TARGETED_MUTATION_SOURCE_CHARS)} characters`,
    });
  }
  const sourceMap = new Map<string, string | null>();
  for (const s of sources) {
    if (duplicateSourcePaths.has(s.path)) continue;
    sourceMap.set(s.path, s.content);
  }

  const mutantIdCounts = new Map<string, number>();
  for (const m of input.mutants) {
    mutantIdCounts.set(m.id, (mutantIdCounts.get(m.id) ?? 0) + 1);
  }
  const duplicateMutantIds = new Set<string>();
  for (const [id, count] of mutantIdCounts) {
    if (count > 1) duplicateMutantIds.add(id);
  }
  for (const dupId of sortedUnique(duplicateMutantIds)) {
    violations.push({
      code: "duplicate-id",
      target: dupId,
      message: `Duplicate mutant id: ${dupId}`,
    });
  }

  const mutantById = new Map<string, TargetedMutationEntry>();
  const orderedMutants = kit.sortBy(input.mutants, (m) => m.id);
  for (const entry of orderedMutants) {
    if (duplicateMutantIds.has(entry.id)) continue;
    mutantById.set(entry.id, entry);
    if (duplicateSourcePaths.has(entry.file)) {
      mutations.push(
        makeFailedApply(
          entry,
          entry.language ?? resolveLanguage(entry.file) ?? "auto",
          "duplicate-source-path",
          `Duplicate source path: ${entry.file}`
        )
      );
      continue;
    }

    const content = sourceMap.get(entry.file);
    if (content === undefined || content === null) {
      mutations.push(
        makeFailedApply(
          entry,
          entry.language ?? resolveLanguage(entry.file) ?? "auto",
          "unresolved-source",
          `Source file missing or unreadable: ${entry.file}`
        )
      );
      violations.push({
        code: "unresolved-source",
        target: entry.id,
        file: entry.file,
        message: `Source file missing or unreadable: ${entry.file}`,
      });
      continue;
    }

    const applied = applyTargetedMutation({ source: content, entry });
    mutations.push(applied);
    if (!applied.applied) {
      violations.push({
        code: applied.errorCode ?? "invalid-input",
        target: entry.id,
        file: entry.file,
        message: applied.errorMessage ?? `Failed to apply mutation ${entry.id}`,
      });
    }
  }

  const obsIdCounts = new Map<string, number>();
  const oversizedObsIds = new Set<string>();
  if (input.observations !== undefined) {
    for (const obs of input.observations) {
      obsIdCounts.set(obs.id, (obsIdCounts.get(obs.id) ?? 0) + 1);
      if (
        obs.output !== undefined &&
        obs.output.length > MAX_TARGETED_MUTATION_OUTPUT_CHARS
      ) {
        oversizedObsIds.add(obs.id);
      }
    }
  }
  const duplicateObsIds = new Set<string>();
  for (const [id, count] of obsIdCounts) {
    if (count > 1) duplicateObsIds.add(id);
  }
  for (const dupObsId of sortedUnique(duplicateObsIds)) {
    violations.push({
      code: "duplicate-observation",
      target: dupObsId,
      message: `Duplicate kill observation for mutant id: ${dupObsId}`,
    });
  }
  for (const bigObsId of sortedUnique(oversizedObsIds)) {
    violations.push({
      code: "oversized-input",
      target: bigObsId,
      message: `Observation output for ${bigObsId} exceeds ${String(MAX_TARGETED_MUTATION_OUTPUT_CHARS)} characters`,
    });
  }

  const obsById = new Map<string, MutationKillObservation>();
  if (input.observations !== undefined) {
    for (const obs of kit.sortBy(input.observations, (o) => o.id)) {
      if (duplicateObsIds.has(obs.id)) continue;
      if (duplicateMutantIds.has(obs.id)) continue;
      if (!mutantById.has(obs.id)) {
        violations.push({
          code: "unmatched-observation",
          target: obs.id,
          message: `Kill observation references unknown mutant id: ${obs.id}`,
        });
        continue;
      }
      obsById.set(obs.id, obs);
    }
  }

  let killed = 0;
  let survived = 0;
  let wrongKills = 0;
  let maskedKills = 0;
  let compileOrSetupErrors = 0;
  let timedOut = 0;
  let unrun = 0;

  const sharedCrashBuckets = new Map<
    string,
    Array<{
      readonly id: string;
      readonly expectKey: string;
      readonly label: string;
    }>
  >();

  for (const [id, entry] of mutantById) {
    if (duplicateObsIds.has(id)) {
      unrun += 1;
      attributions.push({
        id,
        status: "UNRUN",
        killed: false,
        ...(entry.expectedInvariantId === undefined
          ? {}
          : { expectedInvariantId: entry.expectedInvariantId }),
        ...(entry.expectedErrorCode === undefined
          ? {}
          : { expectedErrorCode: entry.expectedErrorCode }),
        observedInvariantIds: [],
        observedErrorCodes: [],
        reason: "duplicate kill observations rejected",
      });
      continue;
    }
    const obs = obsById.get(id);
    if (obs === undefined) {
      unrun += 1;
      attributions.push({
        id,
        status: "UNRUN",
        killed: false,
        ...(entry.expectedInvariantId === undefined
          ? {}
          : { expectedInvariantId: entry.expectedInvariantId }),
        ...(entry.expectedErrorCode === undefined
          ? {}
          : { expectedErrorCode: entry.expectedErrorCode }),
        observedInvariantIds: [],
        observedErrorCodes: [],
        reason: "no kill observation provided",
      });
      violations.push({
        code: "mutant-unrun",
        target: id,
        file: entry.file,
        message: `No kill observation provided for mutant ${id}`,
      });
      continue;
    }
    const attr = evaluateKillAttribution({
      id,
      ...(entry.expectedInvariantId === undefined
        ? {}
        : { expectedInvariantId: entry.expectedInvariantId }),
      ...(entry.expectedErrorCode === undefined
        ? {}
        : { expectedErrorCode: entry.expectedErrorCode }),
      ...(entry.expectCompileError === undefined
        ? {}
        : { expectCompileError: entry.expectCompileError }),
      observation: obs,
    });
    attributions.push(attr);
    if (attr.status === "KILLED") {
      killed += 1;
    } else if (attr.status === "SURVIVED") {
      survived += 1;
      violations.push({
        code: "mutant-survived",
        target: id,
        file: entry.file,
        message: attr.reason,
      });
    } else if (attr.status === "MASKED_KILL") {
      maskedKills += 1;
      violations.push({
        code: "masked-kill",
        target: id,
        file: entry.file,
        message: attr.reason,
      });
    } else if (attr.status === "WRONG_KILL") {
      wrongKills += 1;
      violations.push({
        code: "wrong-kill",
        target: id,
        file: entry.file,
        message: attr.reason,
      });
    } else if (attr.status === "COMPILE_OR_SETUP_ERROR") {
      compileOrSetupErrors += 1;
      violations.push({
        code: "compile-or-setup-error",
        target: id,
        file: entry.file,
        message: attr.reason,
      });
    } else if (attr.status === "TIMED_OUT") {
      timedOut += 1;
      violations.push({
        code: "timed-out",
        target: id,
        file: entry.file,
        message: attr.reason,
      });
    }

    if (
      obs.exitCode !== 0 &&
      obs.timedOut !== true &&
      (entry.expectedInvariantId !== undefined ||
        entry.expectedErrorCode !== undefined)
    ) {
      const key = failureSignature(obs);
      const expectKey = `${entry.expectedInvariantId ?? ""}|${entry.expectedErrorCode ?? ""}`;
      const label = entry.expectedInvariantId ?? entry.expectedErrorCode ?? "";
      const list = sharedCrashBuckets.get(key) ?? [];
      list.push({ id, expectKey, label });
      sharedCrashBuckets.set(key, list);
    }
  }

  for (const key of sortedUnique(sharedCrashBuckets.keys())) {
    const entries = sharedCrashBuckets.get(key) ?? [];
    const distinctInvs = sortedUnique(Arr.map(entries, (e) => e.expectKey));
    if (distinctInvs.length >= 2) {
      const distinctLabels = sortedUnique(Arr.map(entries, (e) => e.label));
      const ids = sortedUnique(Arr.map(entries, (e) => e.id));
      violations.push({
        code: "generic-shared-crash",
        target: Arr.join(ids, ","),
        message: `Mutants with distinct expectations (${Arr.join(distinctLabels, ", ")}) failed with shared crash signature: ${key}`,
      });
    }
  }

  const applied = Arr.filter(mutations, (m) => m.applied).length;
  return buildVerdict({
    totals: {
      mutants: mutantById.size,
      applied,
      killed,
      survived,
      wrongKills,
      maskedKills,
      compileOrSetupErrors,
      timedOut,
      unrun,
    },
    mutations,
    attributions,
    violations,
  });
};

const decodeUnknownInput = S.decodeUnknownResult(TargetedMutationInput);

export const decodeTargetedMutationInputJson = (
  raw: string
): Result.Result<TargetedMutationInput, string> => {
  if (raw.length > MAX_TARGETED_MUTATION_JSON_CHARS)
    return Result.fail(
      `targeted-mutation input exceeds ${String(MAX_TARGETED_MUTATION_JSON_CHARS)} characters`
    );
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  const forbidden = findForbiddenKeysSorted(parsed.success);
  if (forbidden.length > 0)
    return Result.fail(
      `Disallowed prototype key(s) in input JSON: ${Arr.join(forbidden, ", ")}`
    );
  const decoded = decodeUnknownInput(
    canonicalizeObjectKeys(parsed.success),
    strict
  );
  return Result.isFailure(decoded)
    ? Result.fail(`Invalid targeted-mutation input: ${decoded.failure.message}`)
    : Result.succeed(decoded.success);
};

export const evaluateTargetedMutation = (
  raw: TargetedMutationInput
): TargetedMutationVerdict => {
  const forbidden = findForbiddenKeysSorted(raw);
  if (forbidden.length > 0)
    return refuseTargetedMutationWithCode({
      message: `Disallowed prototype key(s) in input: ${Arr.join(forbidden, ", ")}`,
      code: "prototype-pollution",
    });
  const decoded = decodeUnknownInput(canonicalizeObjectKeys(raw), strict);
  if (Result.isFailure(decoded))
    return refuseTargetedMutation(decoded.failure.message);
  return evaluateDecoded(decoded.success, decoded.success.sources ?? []);
};

export const evaluateTargetedMutationWithSources = (input: {
  readonly input: TargetedMutationInput;
  readonly sources: ReadonlyArray<TargetedMutationSource>;
}): TargetedMutationVerdict => {
  const forbidden = findForbiddenKeysSorted(input.input);
  if (forbidden.length > 0)
    return refuseTargetedMutationWithCode({
      message: `Disallowed prototype key(s) in input: ${Arr.join(forbidden, ", ")}`,
      code: "prototype-pollution",
    });
  const decoded = decodeUnknownInput(
    canonicalizeObjectKeys(input.input),
    strict
  );
  if (Result.isFailure(decoded))
    return refuseTargetedMutation(decoded.failure.message);
  return evaluateDecoded(decoded.success, input.sources);
};

export const evaluateTargetedMutationJson = (
  raw: string
): TargetedMutationVerdict => {
  if (raw.length > MAX_TARGETED_MUTATION_JSON_CHARS)
    return refuseTargetedMutationWithCode({
      message: `targeted-mutation input exceeds ${String(MAX_TARGETED_MUTATION_JSON_CHARS)} characters`,
      code: "oversized-input",
    });
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseTargetedMutation(parsed.failure.message);
  const forbidden = findForbiddenKeysSorted(parsed.success);
  if (forbidden.length > 0)
    return refuseTargetedMutationWithCode({
      message: `Disallowed prototype key(s) in input JSON: ${Arr.join(forbidden, ", ")}`,
      code: "prototype-pollution",
    });
  const decoded = decodeUnknownInput(
    canonicalizeObjectKeys(parsed.success),
    strict
  );
  return Result.isFailure(decoded)
    ? refuseTargetedMutation(
        `Invalid targeted-mutation input: ${decoded.failure.message}`
      )
    : evaluateDecoded(decoded.success, decoded.success.sources ?? []);
};
