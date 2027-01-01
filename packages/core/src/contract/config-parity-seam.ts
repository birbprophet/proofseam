import { parse, type ParserOptions, type ParserPlugin } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as SchemaIssue from "effect/SchemaIssue";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  isNonBlankWellFormed,
  isPlainRecord,
  NonBlankWellFormedString as NB,
} from "./seam-value.ts";
import { isConfinedPath } from "./source-glob.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  sha256Digest,
  strict,
} from "./text.ts";

export const CONFIG_PARITY_SCHEMA_VERSION = "config-parity-seam/1" as const;

export const MAX_CONFIG_PARITY_SYMBOLS = 256;
export const MAX_CONFIG_PARITY_BINDINGS_PER_SYMBOL = 32;
export const MAX_CONFIG_PARITY_SYMBOL_LENGTH = 256;
export const MAX_CONFIG_PARITY_SOURCE_PATH_LENGTH = 512;
export const MAX_CONFIG_PARITY_SOURCE_CHARS = 262_144;
export const MAX_CONFIG_PARITY_JSONPATH_LENGTH = 512;
export const MAX_CONFIG_PARITY_TABLE_ENTRIES = 256;
export const MAX_CONFIG_PARITY_ENUM_VARIANTS = 256;
export const MAX_CONFIG_PARITY_VALUE_DEPTH = 16;
export const MAX_CONFIG_PARITY_STRING_LENGTH = 4096;
export const MAX_CONFIG_PARITY_SOURCES = 256;
export const MAX_CONFIG_PARITY_EXPRESSION_LENGTH = 8192;

const MAX_FORBIDDEN_KEY_SCAN_NODES = 100_000;
const MAX_DECIMAL_EXPONENT = 200;

const {
  Struct: St,
  Array: A,
  Literal: L,
  Literals: Lit,
  Union: U,
  optionalKey: Opt,
} = S;

const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const sCode = (s: string, idx: number): number =>
  Option.getOrElse(Str.charCodeAt(idx)(s), () => -1);
const sSlice = (s: string, start: number, end?: number): string =>
  Str.slice(start, end)(s);
const sStarts = (s: string, prefix: string): boolean =>
  Str.startsWith(prefix)(s);
const sEnds = (s: string, suffix: string): boolean => Str.endsWith(suffix)(s);
const sInc = (s: string, sub: string): boolean => Str.includes(sub)(s);
const sIdx = (s: string, sub: string, from?: number): number => {
  const slice = from === undefined ? s : Str.slice(from)(s);
  const found = Str.indexOf(sub)(slice);
  if (Option.isNone(found)) return -1;
  return (from ?? 0) + found.value;
};

const WellFormedNoNulText = S.String.check(
  S.makeFilter(
    (s: string) =>
      (s.isWellFormed() && !Str.includes("\0")(s)) ||
      "text must be well-formed UTF-16 without NUL"
  )
);

export const ConfigParityIdent = NB.check(
  S.makeFilter(
    (s: string) =>
      (Str.trim(s) === s &&
        s.length <= MAX_CONFIG_PARITY_SYMBOL_LENGTH &&
        !FORBIDDEN_KEYS.has(s)) ||
      "identifier must be trimmed, non-reserved, and within length limit"
  )
);
export type ConfigParityIdent = typeof ConfigParityIdent.Type;

export const ConfigParitySelector = NB.check(
  S.makeFilter(
    (s: string) =>
      (Str.trim(s) === s && s.length <= MAX_CONFIG_PARITY_JSONPATH_LENGTH) ||
      "selector must be trimmed and within length limit"
  )
);
export type ConfigParitySelector = typeof ConfigParitySelector.Type;

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
export const ConfigParityRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (p.length <= MAX_CONFIG_PARITY_SOURCE_PATH_LENGTH &&
        isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type ConfigParityRepoPath = typeof ConfigParityRepoPath.Type;

export const ConfigParityExtractorKind = Lit([
  "lean:Const",
  "rust:const",
  "rust:enum",
  "ts:export",
  "json:jsonpath",
]);
export type ConfigParityExtractorKind = typeof ConfigParityExtractorKind.Type;

export const ParityValueKind = Lit([
  "int",
  "decimal",
  "bool",
  "string",
  "enum",
  "table",
]);
export type ParityValueKind = typeof ParityValueKind.Type;

const INT_STRING_RE = /^-?(?:0|[1-9][0-9]*)$/u;
const DECIMAL_STRING_RE = /^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?$/u;

export const ParityIntString = NB.check(
  S.makeFilter(
    (s: string) =>
      (INT_STRING_RE.test(s) && s !== "-0") ||
      "int value must be a canonical base-10 integer string"
  )
);
export type ParityIntString = typeof ParityIntString.Type;

export const ParityDecimalString = NB.check(
  S.makeFilter(
    (s: string) =>
      (DECIMAL_STRING_RE.test(s) && !/^-0(?:\.0+)?$/u.test(s)) ||
      "decimal value must be a canonical decimal string without exponent or -0"
  )
);
export type ParityDecimalString = typeof ParityDecimalString.Type;

export const ParityBoundedString = WellFormedNoNulText.check(
  S.makeFilter(
    (s: string) =>
      s.length <= MAX_CONFIG_PARITY_STRING_LENGTH ||
      `string length must not exceed ${String(MAX_CONFIG_PARITY_STRING_LENGTH)}`
  )
);
export type ParityBoundedString = typeof ParityBoundedString.Type;

export const ParityIntValue = St({
  kind: L("int"),
  value: ParityIntString,
});
export type ParityIntValue = typeof ParityIntValue.Type;

export const ParityDecimalValue = St({
  kind: L("decimal"),
  value: ParityDecimalString,
});
export type ParityDecimalValue = typeof ParityDecimalValue.Type;

export const ParityBoolValue = St({
  kind: L("bool"),
  value: S.Boolean,
});
export type ParityBoolValue = typeof ParityBoolValue.Type;

export const ParityStringValue = St({
  kind: L("string"),
  value: ParityBoundedString,
});
export type ParityStringValue = typeof ParityStringValue.Type;

export const ParityScalarValue = U([
  ParityIntValue,
  ParityDecimalValue,
  ParityBoolValue,
  ParityStringValue,
]);
export type ParityScalarValue = typeof ParityScalarValue.Type;

const ParityEnumVariantValue = U([
  ParityIntValue,
  ParityStringValue,
  ParityIntString,
]);
type ParityEnumVariantValue = typeof ParityEnumVariantValue.Type;

export const ParityEnumVariant = St({
  name: ConfigParityIdent,
  value: ParityEnumVariantValue,
});
export type ParityEnumVariant = typeof ParityEnumVariant.Type;

export const ParityEnumValue = St({
  kind: L("enum"),
  variants: S.NonEmptyArray(ParityEnumVariant).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_CONFIG_PARITY_ENUM_VARIANTS ||
        `enum variants count must not exceed ${String(MAX_CONFIG_PARITY_ENUM_VARIANTS)}`
    )
  ),
}).check(
  S.makeFilter((e) => {
    const names = new Set<string>();
    const dupes = new Set<string>();
    for (const v of e.variants) {
      if (names.has(v.name)) dupes.add(v.name);
      else names.add(v.name);
    }
    if (dupes.size === 0) return undefined;
    const sorted = sortStrings(Arr.fromIterable(dupes));
    return sorted.length === 1
      ? `duplicate enum variant: ${sorted[0]}`
      : `duplicate enum variants: ${Arr.join(sorted, ", ")}`;
  })
);
export type ParityEnumValue = typeof ParityEnumValue.Type;

export const ParityTableEntry = St({
  key: ConfigParityIdent,
  value: ParityScalarValue,
});
export type ParityTableEntry = typeof ParityTableEntry.Type;

export const ParityTableValue = St({
  kind: L("table"),
  ordered: Opt(S.Boolean),
  entries: A(ParityTableEntry).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_CONFIG_PARITY_TABLE_ENTRIES ||
        `table entries count must not exceed ${String(MAX_CONFIG_PARITY_TABLE_ENTRIES)}`
    )
  ),
}).check(
  S.makeFilter((t) => {
    const keys = new Set<string>();
    const dupes = new Set<string>();
    for (const entry of t.entries) {
      if (keys.has(entry.key)) dupes.add(entry.key);
      else keys.add(entry.key);
    }
    if (dupes.size === 0) return undefined;
    const sorted = sortStrings(Arr.fromIterable(dupes));
    return sorted.length === 1
      ? `duplicate table key: ${sorted[0]}`
      : `duplicate table keys: ${Arr.join(sorted, ", ")}`;
  })
);
export type ParityTableValue = typeof ParityTableValue.Type;

export const ParityValue = U([
  ParityIntValue,
  ParityDecimalValue,
  ParityBoolValue,
  ParityStringValue,
  ParityEnumValue,
  ParityTableValue,
]);
export type ParityValue = typeof ParityValue.Type;

export const ConfigParityBinding = St({
  id: Opt(ConfigParityIdent),
  extractor: ConfigParityExtractorKind,
  sourcePath: ConfigParityRepoPath,
  selector: ConfigParitySelector,
});
export type ConfigParityBinding = typeof ConfigParityBinding.Type;

export const ConfigParitySymbol = St({
  symbolId: ConfigParityIdent,
  description: Opt(
    NB.check(
      S.makeFilter(
        (s: string) =>
          s.length <= MAX_CONFIG_PARITY_STRING_LENGTH ||
          "description exceeds length limit"
      )
    )
  ),
  wireEnum: Opt(L(true)),
  ordered: Opt(S.Boolean),
  expected: Opt(ParityValue),
  bindings: A(ConfigParityBinding).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_CONFIG_PARITY_BINDINGS_PER_SYMBOL ||
        `bindings count must not exceed ${String(MAX_CONFIG_PARITY_BINDINGS_PER_SYMBOL)}`
    )
  ),
});
export type ConfigParitySymbol = typeof ConfigParitySymbol.Type;

export const ConfigParityInlineSource = St({
  path: ConfigParityRepoPath,
  content: WellFormedNoNulText.check(
    S.makeFilter(
      (s: string) =>
        s.length <= MAX_CONFIG_PARITY_SOURCE_CHARS ||
        `source content exceeds ${String(MAX_CONFIG_PARITY_SOURCE_CHARS)} characters`
    )
  ),
});
export type ConfigParityInlineSource = typeof ConfigParityInlineSource.Type;

export interface ConfigParitySource {
  readonly path: string;
  readonly content: string | null;
}

export const ConfigParityInput = St({
  schemaVersion: L(CONFIG_PARITY_SCHEMA_VERSION),
  seamId: ConfigParityIdent,
  parityTable: A(ConfigParitySymbol).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_CONFIG_PARITY_SYMBOLS ||
        `parityTable count must not exceed ${String(MAX_CONFIG_PARITY_SYMBOLS)}`
    )
  ),
  sources: Opt(
    A(ConfigParityInlineSource).check(
      S.makeFilter(
        (xs) =>
          xs.length <= MAX_CONFIG_PARITY_SOURCES ||
          `sources count must not exceed ${String(MAX_CONFIG_PARITY_SOURCES)}`
      )
    )
  ),
});
export type ConfigParityInput = typeof ConfigParityInput.Type;

export const ConfigParityViolationCode = Lit([
  "invalid-input",
  "empty-parity-table",
  "duplicate-symbol",
  "duplicate-source-path",
  "duplicate-binding",
  "insufficient-bindings",
  "unresolved-source",
  "oversized-source",
  "unresolved-symbol",
  "ambiguous-definition",
  "unparseable-expression",
  "invalid-selector",
  "type-mismatch",
  "value-mismatch",
]);
export type ConfigParityViolationCode = typeof ConfigParityViolationCode.Type;

export const ConfigParityFinding = St({
  code: ConfigParityViolationCode,
  symbolId: NB,
  bindingKey: Opt(NB),
  extractor: Opt(ConfigParityExtractorKind),
  sourcePath: Opt(NB),
  selector: Opt(NB),
  expected: Opt(ParityValue),
  actual: Opt(ParityValue),
  message: NB,
});
export type ConfigParityFinding = typeof ConfigParityFinding.Type;

export const ConfigParityBindingResult = St({
  symbolId: NB,
  bindingKey: NB,
  extractor: ConfigParityExtractorKind,
  sourcePath: ConfigParityRepoPath,
  selector: NB,
  memberNames: Opt(Lit(["unavailable", "not-compared", "compared"])),
  value: S.NullOr(ParityValue),
  ok: S.Boolean,
});
export type ConfigParityBindingResult = typeof ConfigParityBindingResult.Type;

export const ConfigParityTotals = St({
  symbols: StrictNat,
  bindings: StrictNat,
  resolvedBindings: StrictNat,
  checkedSources: StrictNat,
});
export type ConfigParityTotals = typeof ConfigParityTotals.Type;

export const ConfigParityVerdict = St({
  schemaVersion: L(CONFIG_PARITY_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  checkedSymbols: A(NB),
  checkedSources: A(NB),
  bindings: A(ConfigParityBindingResult),
  totals: ConfigParityTotals,
  violations: A(ConfigParityFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type ConfigParityVerdict = typeof ConfigParityVerdict.Type;

const findForbiddenKeys = (
  root: unknown
): { readonly keys: ReadonlyArray<string>; readonly truncated: boolean } => {
  const seen = new Set<object>();
  const found = new Set<string>();
  const stack: Array<unknown> = [root];
  let visited = 0;
  while (stack.length > 0) {
    if (found.size === FORBIDDEN_KEYS.size) break;
    const cur = stack.pop();
    if (typeof cur !== "object" || cur === null) continue;
    if (seen.has(cur)) continue;
    visited += 1;
    if (visited > MAX_FORBIDDEN_KEY_SCAN_NODES)
      return { keys: [], truncated: true };
    seen.add(cur);
    if (Arr.isArray(cur)) {
      for (const item of cur) stack.push(item);
      continue;
    }
    const keys = Object.getOwnPropertyNames(cur);
    for (const key of keys) {
      if (FORBIDDEN_KEYS.has(key)) found.add(key);
      const desc = Object.getOwnPropertyDescriptor(cur, key);
      if (desc !== undefined && "value" in desc) stack.push(desc.value);
    }
  }
  return {
    keys: sortStrings(Arr.fromIterable(found)),
    truncated: false,
  };
};

const SCHEMA_IDENT_PART = /^[A-Za-z_][A-Za-z0-9_]*$/u;
const formatSchemaIssue = SchemaIssue.makeFormatterDefault();

const formatSchemaPath = (path: ReadonlyArray<PropertyKey>): string =>
  Arr.join(
    Arr.map(path, (seg, idx) => {
      if (typeof seg === "number") return "[*]";
      const key = String(seg);
      if (typeof seg === "string" && SCHEMA_IDENT_PART.test(key))
        return idx === 0 ? key : `.${key}`;
      return `[${canonicalJson(key)}]`;
    }),
    ""
  );

const collectSchemaIssues = (
  issue: SchemaIssue.Issue,
  path: ReadonlyArray<PropertyKey>,
  out: Array<string>
): void => {
  switch (issue._tag) {
    case "Composite":
      for (const sub of issue.issues) collectSchemaIssues(sub, path, out);
      return;
    case "Pointer":
      collectSchemaIssues(issue.issue, [...path, ...issue.path], out);
      return;
    case "Filter":
    case "Encoding":
      collectSchemaIssues(issue.issue, path, out);
      return;
    case "AnyOf":
    case "Forbidden":
    case "InvalidType":
    case "InvalidValue":
    case "MissingKey":
    case "OneOf":
    case "UnexpectedKey": {
      const formattedPath = formatSchemaPath(path);
      const rawMessage = Str.trim(
        Str.replaceAll(/\n\s*/gu, " ")(formatSchemaIssue(issue))
      );
      const message =
        rawMessage === "" ? "Schema validation failed" : rawMessage;
      out.push(
        formattedPath === "" ? message : `${message} at ${formattedPath}`
      );
      return;
    }
  }
};

const canonicalSchemaFailureMessage = (issue: SchemaIssue.Issue): string => {
  const issues: Array<string> = [];
  collectSchemaIssues(issue, [], issues);
  if (issues.length === 0) return "Schema validation failed";
  return Arr.join(sortStrings(Arr.dedupe(issues)), "; ");
};

const rawDecodeStrict = (raw: unknown) =>
  S.decodeUnknownResult(ConfigParityInput)(raw, {
    ...strict,
    errors: "all",
  });

export const decodeConfigParityInput = (
  raw: unknown
): Result.Result<ConfigParityInput, { readonly message: string }> => {
  const forbidden = findForbiddenKeys(raw);
  if (forbidden.truncated)
    return Result.fail({
      message: "Input exceeded forbidden-key scan limit",
    });
  if (forbidden.keys.length > 0)
    return Result.fail({
      message:
        forbidden.keys.length === 1
          ? `Forbidden prototype-pollution key: ${forbidden.keys[0]}`
          : `Forbidden prototype-pollution keys: ${Arr.join(forbidden.keys, ", ")}`,
    });
  return Result.mapError(rawDecodeStrict(raw), (err) => ({
    message: canonicalSchemaFailureMessage(err.issue),
  }));
};

export const decodeConfigParityInputJson = (
  raw: string
): Result.Result<ConfigParityInput, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return Result.mapError(
    decodeConfigParityInput(parsed.success),
    (e) => `Invalid config-parity input: ${e.message}`
  );
};

export const configParitySourcePaths = (
  input: ConfigParityInput
): ReadonlyArray<string> =>
  sortStrings(
    Arr.dedupe(
      Arr.flatMap(input.parityTable, (sym) =>
        Arr.map(sym.bindings, (b) => b.sourcePath)
      )
    )
  );

const bindingKeyOf = (b: ConfigParityBinding): string =>
  b.id ?? `${b.extractor}:${b.sourcePath}:${b.selector}`;

const canonicalBinding = (b: ConfigParityBinding) => ({
  ...(b.id === undefined ? {} : { id: b.id }),
  extractor: b.extractor,
  sourcePath: b.sourcePath,
  selector: b.selector,
});

const canonicalBindingSortKey = (b: ConfigParityBinding): string =>
  canonicalJson([b.extractor, b.sourcePath, b.selector, b.id ?? ""]);

const stripUnderscores = (raw: string): Result.Result<string, string> => {
  if (raw.length === 0) return Result.fail("empty numeric literal");
  if (sStarts(raw, "_") || sEnds(raw, "_") || sInc(raw, "__"))
    return Result.fail(`invalid underscore placement in number: ${raw}`);
  return Result.succeed(Str.replaceAll("_", "")(raw));
};

const parseExactIntBigInt = (
  rawInput: string,
  allowLeadingZeroDecimal: boolean
): Result.Result<bigint, string> => {
  const trimmed = Str.trim(rawInput);
  if (trimmed.length === 0) return Result.fail("empty integer literal");
  let sign = 1n;
  let body = trimmed;
  if (sStarts(body, "-")) {
    sign = -1n;
    body = sSlice(body, 1);
  } else if (sStarts(body, "+")) {
    body = sSlice(body, 1);
  }
  if (body.length === 0) return Result.fail(`invalid integer: ${rawInput}`);
  let base = 10;
  if (sStarts(body, "0x") || sStarts(body, "0X")) {
    base = 16;
    body = sSlice(body, 2);
  } else if (sStarts(body, "0b") || sStarts(body, "0B")) {
    base = 2;
    body = sSlice(body, 2);
  } else if (sStarts(body, "0o") || sStarts(body, "0O")) {
    base = 8;
    body = sSlice(body, 2);
  }
  const cleanRes = stripUnderscores(body);
  if (Result.isFailure(cleanRes)) return Result.fail(cleanRes.failure);
  const clean = cleanRes.success;
  if (clean.length === 0) return Result.fail(`invalid integer: ${rawInput}`);
  if (base === 16) {
    if (!/^[0-9a-fA-F]+$/u.test(clean))
      return Result.fail(`invalid hex integer: ${rawInput}`);
    return Result.succeed(sign * BigInt(`0x${clean}`));
  }
  if (base === 2) {
    if (!/^[01]+$/u.test(clean))
      return Result.fail(`invalid binary integer: ${rawInput}`);
    return Result.succeed(sign * BigInt(`0b${clean}`));
  }
  if (base === 8) {
    if (!/^[0-7]+$/u.test(clean))
      return Result.fail(`invalid octal integer: ${rawInput}`);
    return Result.succeed(sign * BigInt(`0o${clean}`));
  }
  if (!/^[0-9]+$/u.test(clean))
    return Result.fail(`invalid decimal integer: ${rawInput}`);
  if (!allowLeadingZeroDecimal && clean.length > 1 && sStarts(clean, "0"))
    return Result.fail(`leading zero in decimal integer: ${rawInput}`);
  return Result.succeed(sign * BigInt(clean));
};

const formatBigInt = (n: bigint): string => (n === 0n ? "0" : n.toString(10));

const parseExactIntValue = (
  rawInput: string,
  allowLeadingZeroDecimal = false
): Result.Result<ParityIntValue, string> =>
  Result.map(parseExactIntBigInt(rawInput, allowLeadingZeroDecimal), (n) => ({
    kind: "int" as const,
    value: formatBigInt(n),
  }));

const parseExactDecimalValue = (
  rawInput: string
): Result.Result<ParityDecimalValue, string> => {
  const trimmed = Str.trim(rawInput);
  if (trimmed.length === 0) return Result.fail("empty decimal literal");
  let neg = false;
  let body = trimmed;
  if (sStarts(body, "-")) {
    neg = true;
    body = sSlice(body, 1);
  } else if (sStarts(body, "+")) {
    body = sSlice(body, 1);
  }
  const expMatch = /[eE]/u.exec(body);
  let mantissa = body;
  let exp = 0;
  if (expMatch !== null) {
    mantissa = sSlice(body, 0, expMatch.index);
    const expStr = sSlice(body, expMatch.index + 1);
    const expCleanRes = stripUnderscores(
      sStarts(expStr, "+") || sStarts(expStr, "-") ? sSlice(expStr, 1) : expStr
    );
    if (Result.isFailure(expCleanRes)) return Result.fail(expCleanRes.failure);
    const expDigits = expCleanRes.success;
    if (!/^[0-9]+$/u.test(expDigits))
      return Result.fail(`invalid decimal exponent: ${rawInput}`);
    const parsedExp = Number.parseInt(
      `${sStarts(expStr, "-") ? "-" : ""}${expDigits}`,
      10
    );
    if (
      !Number.isSafeInteger(parsedExp) ||
      Math.abs(parsedExp) > MAX_DECIMAL_EXPONENT
    )
      return Result.fail(`decimal exponent out of range: ${rawInput}`);
    exp = parsedExp;
  }
  const dotParts = Str.split(".")(mantissa);
  if (dotParts.length > 2)
    return Result.fail(`invalid decimal literal: ${rawInput}`);
  const wholeRaw = dotParts[0];
  const fracRaw = dotParts[1] ?? "";
  const wholeRes = stripUnderscores(wholeRaw);
  if (Result.isFailure(wholeRes)) return Result.fail(wholeRes.failure);
  const whole = wholeRes.success;
  if (!/^[0-9]+$/u.test(whole))
    return Result.fail(`invalid decimal integer part: ${rawInput}`);
  if (whole.length > 1 && sStarts(whole, "0"))
    return Result.fail(`leading zero in decimal literal: ${rawInput}`);
  let frac = "";
  if (dotParts.length === 2) {
    const fracRes = stripUnderscores(fracRaw);
    if (Result.isFailure(fracRes)) return Result.fail(fracRes.failure);
    frac = fracRes.success;
    if (!/^[0-9]+$/u.test(frac))
      return Result.fail(`invalid decimal fraction part: ${rawInput}`);
  }
  const digits = `${whole}${frac}`;
  const decimalPos = whole.length + exp;
  let shiftedWhole: string;
  let shiftedFrac: string;
  if (decimalPos <= 0) {
    shiftedWhole = "0";
    shiftedFrac = `${Str.repeat(-decimalPos)("0")}${digits}`;
  } else if (decimalPos >= digits.length) {
    shiftedWhole = `${digits}${Str.repeat(decimalPos - digits.length)("0")}`;
    shiftedFrac = "0";
  } else {
    shiftedWhole = sSlice(digits, 0, decimalPos);
    shiftedFrac = sSlice(digits, decimalPos);
  }
  let wStart = 0;
  while (wStart < shiftedWhole.length - 1 && shiftedWhole[wStart] === "0")
    wStart += 1;
  const normWhole = sSlice(shiftedWhole, wStart);
  let fEnd = shiftedFrac.length;
  while (fEnd > 1 && shiftedFrac[fEnd - 1] === "0") fEnd -= 1;
  const normFrac = sSlice(shiftedFrac, 0, fEnd);
  const isZero = /^0+$/u.test(normWhole) && /^0+$/u.test(normFrac);
  const signPrefix = neg && !isZero ? "-" : "";
  return Result.succeed({
    kind: "decimal" as const,
    value: `${signPrefix}${normWhole}.${normFrac}`,
  });
};

const canonicalScalarValue = (val: ParityScalarValue): ParityScalarValue => {
  switch (val.kind) {
    case "int": {
      const parsed = parseExactIntBigInt(val.value, false);
      return Result.isSuccess(parsed)
        ? { kind: "int", value: formatBigInt(parsed.success) }
        : val;
    }
    case "decimal": {
      const parsed = parseExactDecimalValue(val.value);
      return Result.isSuccess(parsed) ? parsed.success : val;
    }
    case "bool":
      return { kind: "bool", value: val.value };
    case "string":
      return { kind: "string", value: val.value };
  }
};

const normalizeEnumVariantValue = (
  value: ParityEnumVariantValue
): ParityIntValue | ParityStringValue => {
  if (typeof value === "string") {
    const parsed = parseExactIntBigInt(value, false);
    return {
      kind: "int",
      value: Result.isSuccess(parsed) ? formatBigInt(parsed.success) : value,
    };
  }
  if (value.kind === "int") {
    const parsed = parseExactIntBigInt(value.value, false);
    return {
      kind: "int",
      value: Result.isSuccess(parsed)
        ? formatBigInt(parsed.success)
        : value.value,
    };
  }
  return { kind: "string", value: value.value };
};

const canonicalParityValue = (
  val: ParityValue,
  orderedTable = false
): ParityValue => {
  switch (val.kind) {
    case "int":
    case "decimal":
    case "bool":
    case "string":
      return canonicalScalarValue(val);
    case "enum": {
      const sorted = Arr.map(
        kit.sortBy(val.variants, (v) => v.name),
        (v) => ({
          name: v.name,
          value: normalizeEnumVariantValue(v.value),
        })
      );
      return Arr.isReadonlyArrayNonEmpty(sorted)
        ? { kind: "enum", variants: sorted }
        : val;
    }
    case "table": {
      const useOrdered = orderedTable || val.ordered === true;
      const mapped = Arr.map(val.entries, (entry) => ({
        key: entry.key,
        value: canonicalScalarValue(entry.value),
      }));
      const entries = useOrdered ? mapped : kit.sortBy(mapped, (e) => e.key);
      return {
        kind: "table",
        ...(val.ordered === undefined ? {} : { ordered: val.ordered }),
        entries,
      };
    }
  }
};

const canonicalSymbol = (sym: ConfigParitySymbol) => ({
  symbolId: sym.symbolId,
  ...(sym.description === undefined ? {} : { description: sym.description }),
  ...(sym.wireEnum === undefined ? {} : { wireEnum: sym.wireEnum }),
  ...(sym.ordered === undefined ? {} : { ordered: sym.ordered }),
  ...(sym.expected === undefined
    ? {}
    : { expected: canonicalParityValue(sym.expected, sym.ordered === true) }),
  bindings: Arr.map(
    kit.sortBy(sym.bindings, canonicalBindingSortKey),
    canonicalBinding
  ),
});

export const computeConfigParityInputDigest = (input: ConfigParityInput): H => {
  const sortedSymbols = Arr.map(
    kit.sortBy(input.parityTable, (s) =>
      canonicalJson([s.symbolId, canonicalJson(canonicalSymbol(s))])
    ),
    canonicalSymbol
  );
  const sortedSources =
    input.sources === undefined
      ? null
      : Arr.map(
          kit.sortBy(input.sources, (s) => canonicalJson([s.path, s.content])),
          (s) => ({ path: s.path, content: s.content })
        );
  return digestOf("config-parity-input/1", [
    input.schemaVersion,
    input.seamId,
    canonicalJson(sortedSymbols),
    sortedSources === null ? null : canonicalJson(sortedSources),
  ]);
};

const canonicalSourceSortKey = (s: ConfigParitySource): string =>
  canonicalJson([
    s.path,
    s.content !== null,
    s.content === null ? "" : sha256Digest(s.content),
  ]);

export const computeConfigParitySourcesDigest = (
  sources: ReadonlyArray<ConfigParitySource>
): H =>
  digestOf(
    "config-parity-sources/1",
    Arr.map(kit.sortBy(sources, canonicalSourceSortKey), (s) => [
      s.path,
      s.content !== null,
      s.content === null ? "" : sha256Digest(s.content),
    ])
  );

const canonicalFindingSortKey = (f: ConfigParityFinding): string =>
  canonicalJson([
    f.symbolId,
    f.bindingKey ?? "",
    f.extractor ?? "",
    f.sourcePath ?? "",
    f.selector ?? "",
    f.code,
    f.message,
    f.expected === undefined
      ? ""
      : canonicalJson(canonicalParityValue(f.expected)),
    f.actual === undefined ? "" : canonicalJson(canonicalParityValue(f.actual)),
  ]);

const canonicalBindingResultSortKey = (b: ConfigParityBindingResult): string =>
  canonicalJson([
    b.symbolId,
    b.bindingKey,
    b.extractor,
    b.sourcePath,
    b.selector,
  ]);

const buildVerdict = (params: {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedSymbols: ReadonlyArray<string>;
  readonly checkedSources: ReadonlyArray<string>;
  readonly bindings: ReadonlyArray<ConfigParityBindingResult>;
  readonly totals: ConfigParityTotals;
  readonly violations: ReadonlyArray<ConfigParityFinding>;
}): ConfigParityVerdict => {
  const checkedSymbols = sortStrings(Arr.dedupe(params.checkedSymbols));
  const checkedSources = sortStrings(Arr.dedupe(params.checkedSources));
  const bindings = kit.sortBy(params.bindings, canonicalBindingResultSortKey);
  const violations = kit.sortBy(params.violations, canonicalFindingSortKey);
  const accepted = violations.length === 0;
  const verdictDigest = digestOf("config-parity-verdict/1", [
    CONFIG_PARITY_SCHEMA_VERSION,
    params.seamId,
    accepted,
    params.inputDigest,
    params.sourcesDigest,
    checkedSymbols,
    checkedSources,
    canonicalJson(bindings),
    [
      params.totals.symbols,
      params.totals.bindings,
      params.totals.resolvedBindings,
      params.totals.checkedSources,
    ],
    canonicalJson(violations),
  ]);
  return {
    schemaVersion: CONFIG_PARITY_SCHEMA_VERSION,
    seamId: params.seamId,
    accepted,
    inputDigest: params.inputDigest,
    sourcesDigest: params.sourcesDigest,
    checkedSymbols,
    checkedSources,
    bindings,
    totals: params.totals,
    violations,
    verdictDigest,
  };
};

const refuseWithSeamId = (
  message: string,
  seamId: string,
  code: ConfigParityViolationCode = "invalid-input"
): ConfigParityVerdict =>
  buildVerdict({
    seamId,
    inputDigest: null,
    sourcesDigest: null,
    checkedSymbols: [],
    checkedSources: [],
    bindings: [],
    totals: {
      symbols: 0,
      bindings: 0,
      resolvedBindings: 0,
      checkedSources: 0,
    },
    violations: [
      {
        code,
        symbolId: "<input>",
        message: isNonBlankWellFormed(message)
          ? message
          : "Invalid config-parity input",
      },
    ],
  });

export const refuseConfigParitySeam = (message: string): ConfigParityVerdict =>
  refuseWithSeamId(message, "<input>");

const extractSeamId = (raw: unknown): string =>
  isPlainRecord(raw) &&
  Rec.has(raw, "seamId") &&
  isNonBlankWellFormed(raw["seamId"]) &&
  raw["seamId"].length <= MAX_CONFIG_PARITY_SYMBOL_LENGTH
    ? raw["seamId"]
    : "<input>";

type ExtractionErrorCode =
  | "unresolved-symbol"
  | "ambiguous-definition"
  | "unparseable-expression"
  | "invalid-selector";

type ExtractionError = {
  readonly code: ExtractionErrorCode;
  readonly message: string;
};

const extFail = (
  code: ExtractionErrorCode,
  message: string
): Result.Result<never, ExtractionError> => Result.fail({ code, message });

const inRange = (n: number, min: number, max: number): boolean =>
  Num.between({ minimum: min, maximum: max })(n);
const isAsciiAlpha = (ch: number): boolean =>
  inRange(ch, 65, 90) || inRange(ch, 97, 122);
const isAsciiDigit = (ch: number): boolean => inRange(ch, 48, 57);
const isAsciiAlphaNum = (ch: number): boolean =>
  isAsciiAlpha(ch) || isAsciiDigit(ch);
const isIdentStart = (ch: number): boolean => isAsciiAlpha(ch) || ch === 95;
const isIdentCont = (ch: number): boolean => isAsciiAlphaNum(ch) || ch === 95;
const isWs = (ch: number): boolean =>
  ch === 0x20 || ch === 0x09 || ch === 0x0a || ch === 0x0d;

const decodeCommonEscape = (
  src: string,
  pos: number
): Result.Result<readonly [string, number], string> => {
  if (pos >= src.length) return Result.fail("unterminated escape sequence");
  const ch = src[pos];
  if (ch === "n") return Result.succeed(["\n", pos + 1]);
  if (ch === "r") return Result.succeed(["\r", pos + 1]);
  if (ch === "t") return Result.succeed(["\t", pos + 1]);
  if (ch === "\\") return Result.succeed(["\\", pos + 1]);
  if (ch === '"') return Result.succeed(['"', pos + 1]);
  if (ch === "'") return Result.succeed(["'", pos + 1]);
  if (ch === "0") return Result.succeed(["\0", pos + 1]);
  if (ch === "x") {
    const hex = sSlice(src, pos + 1, pos + 3);
    if (!/^[0-9a-fA-F]{2}$/u.test(hex))
      return Result.fail("invalid \\x escape sequence");
    return Result.succeed([
      String.fromCharCode(Number.parseInt(hex, 16)),
      pos + 3,
    ]);
  }
  if (ch === "u") {
    if (src[pos + 1] === "{") {
      const close = sIdx(src, "}", pos + 2);
      if (close < 0) return Result.fail("unterminated \\u{} escape");
      const hex = sSlice(src, pos + 2, close);
      if (!/^[0-9a-fA-F]{1,6}$/u.test(hex))
        return Result.fail("invalid \\u{} escape");
      const cp = Number.parseInt(hex, 16);
      if (cp > 0x10ffff || inRange(cp, 0xd800, 0xdfff))
        return Result.fail("invalid unicode scalar value");
      return Result.succeed([String.fromCodePoint(cp), close + 1]);
    }
    const hex = sSlice(src, pos + 1, pos + 5);
    if (!/^[0-9a-fA-F]{4}$/u.test(hex))
      return Result.fail("invalid \\u escape sequence");
    return Result.succeed([
      String.fromCharCode(Number.parseInt(hex, 16)),
      pos + 5,
    ]);
  }
  return Result.fail(`unsupported escape \\${ch ?? ""}`);
};

const validateDecodedString = (s: string): Result.Result<string, string> => {
  if (!s.isWellFormed() || Str.includes("\0")(s))
    return Result.fail("string contains NUL or ill-formed UTF-16");
  if (s.length > MAX_CONFIG_PARITY_STRING_LENGTH)
    return Result.fail("string exceeds maximum parity length");
  return Result.succeed(s);
};

interface LeanToken {
  readonly kind: "ident" | "number" | "string" | "char" | "symbol";
  readonly text: string;
  readonly line: number;
}

const LEAN_DECL_KEYWORDS: ReadonlySet<string> = new Set([
  "def",
  "abbrev",
  "theorem",
  "lemma",
  "axiom",
  "inductive",
  "structure",
  "class",
  "instance",
  "namespace",
  "section",
  "end",
  "open",
  "export",
  "private",
  "protected",
  "noncomputable",
  "local",
  "scoped",
  "attribute",
  "import",
  "variable",
  "universe",
  "set_option",
  "example",
  "where",
  "partial",
  "unsafe",
  "opaque",
  "mutual",
]);

const LEAN_MODIFIERS: ReadonlySet<string> = new Set([
  "private",
  "protected",
  "noncomputable",
  "local",
  "scoped",
  "partial",
  "unsafe",
]);

const tokenizeLean = (
  src: string
): Result.Result<ReadonlyArray<LeanToken>, ExtractionError> => {
  const tokens: Array<LeanToken> = [];
  const len = src.length;
  let i = 0;
  let line = 1;
  while (i < len) {
    const c = sCode(src, i);
    if (isWs(c)) {
      if (c === 0x0a) line += 1;
      i += 1;
      continue;
    }
    if (c === 0x2d && sCode(src, i + 1) === 0x2d) {
      i += 2;
      while (i < len && sCode(src, i) !== 0x0a) i += 1;
      continue;
    }
    if (c === 0x2f && sCode(src, i + 1) === 0x2d) {
      i += 2;
      let depth = 1;
      while (i < len && depth > 0) {
        if (sCode(src, i) === 0x2f && sCode(src, i + 1) === 0x2d) {
          depth += 1;
          i += 2;
        } else if (sCode(src, i) === 0x2d && sCode(src, i + 1) === 0x2f) {
          depth -= 1;
          i += 2;
        } else {
          if (sCode(src, i) === 0x0a) line += 1;
          i += 1;
        }
      }
      if (depth > 0)
        return extFail(
          "unparseable-expression",
          "Unterminated Lean block comment"
        );
      continue;
    }
    if (c === 0x22) {
      const startLine = line;
      i += 1;
      let out = "";
      let closed = false;
      while (i < len) {
        const ch = sCode(src, i);
        if (ch === 0x22) {
          i += 1;
          closed = true;
          break;
        }
        if (ch === 0x5c) {
          const esc = decodeCommonEscape(src, i + 1);
          if (Result.isFailure(esc))
            return extFail("unparseable-expression", esc.failure);
          out += esc.success[0];
          i = esc.success[1];
          continue;
        }
        if (ch === 0x0a) line += 1;
        out += src[i] ?? "";
        i += 1;
      }
      if (!closed)
        return extFail(
          "unparseable-expression",
          "Unterminated Lean string literal"
        );
      tokens.push({ kind: "string", text: out, line: startLine });
      continue;
    }
    if (c === 0x27) {
      const startLine = line;
      i += 1;
      let text = "";
      if (i < len && sCode(src, i) === 0x5c) {
        const esc = decodeCommonEscape(src, i + 1);
        if (Result.isFailure(esc))
          return extFail("unparseable-expression", esc.failure);
        text = esc.success[0];
        i = esc.success[1];
      } else if (i < len) {
        if (sCode(src, i) === 0x0a) line += 1;
        text = src[i] ?? "";
        i += 1;
      }
      if (i >= len || sCode(src, i) !== 0x27)
        return extFail(
          "unparseable-expression",
          "Unterminated Lean char literal"
        );
      i += 1;
      tokens.push({ kind: "char", text, line: startLine });
      continue;
    }
    if (isAsciiDigit(c)) {
      const start = i;
      if (c === 0x30 && (src[i + 1] === "x" || src[i + 1] === "X")) {
        i += 2;
        while (i < len && /[0-9a-fA-F_]/u.test(src[i] ?? "")) i += 1;
      } else if (c === 0x30 && (src[i + 1] === "b" || src[i + 1] === "B")) {
        i += 2;
        while (i < len && /[01_]/u.test(src[i] ?? "")) i += 1;
      } else if (c === 0x30 && (src[i + 1] === "o" || src[i + 1] === "O")) {
        i += 2;
        while (i < len && /[0-7_]/u.test(src[i] ?? "")) i += 1;
      } else {
        while (i < len && (isAsciiDigit(sCode(src, i)) || sCode(src, i) === 95))
          i += 1;
        if (
          sCode(src, i) === 0x2e &&
          i + 1 < len &&
          isAsciiDigit(sCode(src, i + 1))
        ) {
          i += 1;
          while (
            i < len &&
            (isAsciiDigit(sCode(src, i)) || sCode(src, i) === 95)
          )
            i += 1;
        }
        if (src[i] === "e" || src[i] === "E") {
          const expStart = i;
          i += 1;
          if (src[i] === "+" || src[i] === "-") i += 1;
          if (i < len && isAsciiDigit(sCode(src, i))) {
            while (
              i < len &&
              (isAsciiDigit(sCode(src, i)) || sCode(src, i) === 95)
            )
              i += 1;
          } else {
            i = expStart;
          }
        }
      }
      tokens.push({ kind: "number", text: sSlice(src, start, i), line });
      continue;
    }
    if (isIdentStart(c)) {
      const start = i;
      i += 1;
      while (
        i < len &&
        (isIdentCont(sCode(src, i)) ||
          sCode(src, i) === 0x27 ||
          sCode(src, i) === 0x21 ||
          sCode(src, i) === 0x3f)
      )
        i += 1;
      tokens.push({ kind: "ident", text: sSlice(src, start, i), line });
      continue;
    }
    if (c === 0x3a && sCode(src, i + 1) === 0x3d) {
      tokens.push({ kind: "symbol", text: ":=", line });
      i += 2;
      continue;
    }
    if (c === 0x40 && sCode(src, i + 1) === 0x5b) {
      tokens.push({ kind: "symbol", text: "@[", line });
      i += 2;
      continue;
    }
    tokens.push({ kind: "symbol", text: src[i] ?? "", line });
    i += 1;
  }
  return Result.succeed(tokens);
};

const readLeanDottedIdent = (
  tokens: ReadonlyArray<LeanToken>,
  start: number
): readonly [string, number] | undefined => {
  const first = tokens[start];
  if (first === undefined || first.kind !== "ident") return undefined;
  let name = first.text;
  let i = start + 1;
  while (
    i + 1 < tokens.length &&
    tokens[i]?.kind === "symbol" &&
    tokens[i]?.text === "." &&
    tokens[i + 1]?.kind === "ident"
  ) {
    name += `.${tokens[i + 1]?.text ?? ""}`;
    i += 2;
  }
  return [name, i];
};

const unwrapLeanParens = (
  tokens: ReadonlyArray<LeanToken>
): ReadonlyArray<LeanToken> => {
  let slice = tokens;
  while (
    slice.length >= 2 &&
    slice[0]?.kind === "symbol" &&
    slice[0].text === "(" &&
    slice[slice.length - 1]?.kind === "symbol" &&
    slice[slice.length - 1]?.text === ")"
  ) {
    let depth = 0;
    let wrapsAll = true;
    for (let i = 0; i < slice.length - 1; i += 1) {
      const tok = slice[i];
      if (tok?.kind === "symbol" && tok.text === "(") depth += 1;
      else if (tok?.kind === "symbol" && tok.text === ")") {
        depth -= 1;
        if (depth === 0) {
          wrapsAll = false;
          break;
        }
      }
    }
    if (!wrapsAll) break;
    slice = slice.slice(1, slice.length - 1);
  }
  return slice;
};

const isDecimalLike = (raw: string): boolean =>
  !sStarts(raw, "0x") &&
  !sStarts(raw, "0X") &&
  !sStarts(raw, "0b") &&
  !sStarts(raw, "0B") &&
  !sStarts(raw, "0o") &&
  !sStarts(raw, "0O") &&
  (sInc(raw, ".") || sInc(raw, "e") || sInc(raw, "E"));

const parseLeanScalar = (
  rawTokens: ReadonlyArray<LeanToken>
): Result.Result<ParityScalarValue, ExtractionError> => {
  const tokens = unwrapLeanParens(rawTokens);
  if (tokens.length === 0)
    return extFail("unparseable-expression", "Empty Lean constant expression");
  if (tokens.length === 1) {
    const t = tokens[0];
    if (t === undefined)
      return extFail(
        "unparseable-expression",
        "Empty Lean constant expression"
      );
    if (t.kind === "ident" && (t.text === "true" || t.text === "false"))
      return Result.succeed({ kind: "bool", value: t.text === "true" });
    if (t.kind === "string") {
      const checked = validateDecodedString(t.text);
      if (Result.isFailure(checked))
        return extFail("unparseable-expression", checked.failure);
      return Result.succeed({ kind: "string", value: checked.success });
    }
    if (t.kind === "number") {
      if (isDecimalLike(t.text)) {
        const parsed = parseExactDecimalValue(t.text);
        if (Result.isFailure(parsed))
          return extFail("unparseable-expression", parsed.failure);
        return Result.succeed(parsed.success);
      }
      const parsed = parseExactIntValue(t.text);
      if (Result.isFailure(parsed))
        return extFail("unparseable-expression", parsed.failure);
      return Result.succeed(parsed.success);
    }
    return extFail(
      "unparseable-expression",
      `Unsupported Lean expression token: ${t.text}`
    );
  }
  if (
    tokens.length === 2 &&
    tokens[0]?.kind === "symbol" &&
    (tokens[0].text === "-" || tokens[0].text === "+") &&
    tokens[1]?.kind === "number"
  ) {
    const combined = `${tokens[0].text}${tokens[1].text}`;
    if (isDecimalLike(tokens[1].text)) {
      const parsed = parseExactDecimalValue(combined);
      if (Result.isFailure(parsed))
        return extFail("unparseable-expression", parsed.failure);
      return Result.succeed(parsed.success);
    }
    const parsed = parseExactIntValue(combined);
    if (Result.isFailure(parsed))
      return extFail("unparseable-expression", parsed.failure);
    return Result.succeed(parsed.success);
  }
  return extFail(
    "unparseable-expression",
    `Unparseable Lean constant expression: ${Arr.join(
      Arr.map(tokens, (t) => t.text),
      " "
    )}`
  );
};

const parseLeanValue = (
  rawTokens: ReadonlyArray<LeanToken>,
  ordered: boolean
): Result.Result<ParityValue, ExtractionError> => {
  const tokens = unwrapLeanParens(rawTokens);
  if (tokens.length === 0)
    return extFail("unparseable-expression", "Empty Lean constant expression");
  if (
    tokens[0]?.kind === "symbol" &&
    tokens[0].text === "[" &&
    tokens[tokens.length - 1]?.kind === "symbol" &&
    tokens[tokens.length - 1]?.text === "]"
  ) {
    const inner = tokens.slice(1, tokens.length - 1);
    if (inner.length === 0)
      return Result.succeed({ kind: "table", entries: [] });
    const entries: Array<ParityTableEntry> = [];
    const seenKeys = new Set<string>();
    let i = 0;
    while (i < inner.length) {
      if (inner[i]?.kind !== "symbol" || inner[i]?.text !== "(")
        return extFail(
          "unparseable-expression",
          "Lean table list must contain (key, value) tuples"
        );
      let depth = 0;
      let close = -1;
      let comma = -1;
      for (let j = i; j < inner.length; j += 1) {
        const tok = inner[j];
        if (tok?.kind === "symbol" && (tok.text === "(" || tok.text === "["))
          depth += 1;
        else if (
          tok?.kind === "symbol" &&
          (tok.text === ")" || tok.text === "]")
        ) {
          depth -= 1;
          if (depth === 0) {
            close = j;
            break;
          }
        } else if (depth === 1 && tok?.kind === "symbol" && tok.text === ",") {
          if (comma >= 0)
            return extFail(
              "unparseable-expression",
              "Lean table tuple must have exactly two elements"
            );
          comma = j;
        }
      }
      if (close < 0 || comma < 0)
        return extFail(
          "unparseable-expression",
          "Malformed Lean table tuple literal"
        );
      const keyTokens = unwrapLeanParens(inner.slice(i + 1, comma));
      if (keyTokens.length !== 1 || keyTokens[0]?.kind !== "string")
        return extFail(
          "unparseable-expression",
          "Lean table key must be a string literal"
        );
      const key = keyTokens[0].text;
      if (
        !isNonBlankWellFormed(key) ||
        Str.trim(key) !== key ||
        key.length > MAX_CONFIG_PARITY_SYMBOL_LENGTH ||
        FORBIDDEN_KEYS.has(key)
      )
        return extFail(
          "unparseable-expression",
          `Invalid Lean table key: ${key}`
        );
      if (seenKeys.has(key))
        return extFail(
          "ambiguous-definition",
          `Duplicate Lean table key: ${key}`
        );
      seenKeys.add(key);
      const valRes = parseLeanScalar(inner.slice(comma + 1, close));
      if (Result.isFailure(valRes)) return valRes;
      entries.push({ key, value: valRes.success });
      i = close + 1;
      if (i < inner.length) {
        if (inner[i]?.kind !== "symbol" || inner[i]?.text !== ",")
          return extFail(
            "unparseable-expression",
            "Expected ',' in Lean table"
          );
        i += 1;
      }
    }
    if (entries.length > MAX_CONFIG_PARITY_TABLE_ENTRIES)
      return extFail(
        "unparseable-expression",
        "Lean table exceeds entry limit"
      );
    return Result.succeed(
      canonicalParityValue({ kind: "table", entries }, ordered)
    );
  }
  return parseLeanScalar(tokens);
};

const LEAN_INT_BOUNDS: ReadonlyMap<
  string,
  readonly [bigint | null, bigint | null]
> = new Map([
  ["Nat", [0n, null]],
  ["Int", [null, null]],
  ["UInt8", [0n, 255n]],
  ["UInt16", [0n, 65535n]],
  ["UInt32", [0n, 4294967295n]],
  ["UInt64", [0n, 18446744073709551615n]],
  ["Int8", [-128n, 127n]],
  ["Int16", [-32768n, 32767n]],
  ["Int32", [-2147483648n, 2147483647n]],
  ["Int64", [-9223372036854775808n, 9223372036854775807n]],
]);

const validateExactFloatDecimal = (
  canonicalDecimal: string
): Result.Result<string, string> => {
  const num = Number(canonicalDecimal);
  if (!Number.isFinite(num))
    return Result.fail(
      `Decimal literal ${canonicalDecimal} is not a finite IEEE-754 number`
    );
  if (sEnds(canonicalDecimal, ".0")) {
    const intPart = sSlice(canonicalDecimal, 0, canonicalDecimal.length - 2);
    const exactBig = BigInt(intPart);
    if (!Number.isSafeInteger(num) || BigInt(num) !== exactBig)
      return Result.fail(
        `Numeric literal ${canonicalDecimal} loses precision in IEEE-754`
      );
    return Result.succeed(canonicalDecimal);
  }
  const rt = parseExactDecimalValue(String(num));
  if (Result.isFailure(rt) || rt.success.value !== canonicalDecimal)
    return Result.fail(
      `Numeric literal ${canonicalDecimal} does not round-trip exactly in IEEE-754`
    );
  return Result.succeed(canonicalDecimal);
};

const validateLeanScalarAgainstType = (
  value: ParityScalarValue,
  typeName: string
): Result.Result<ParityScalarValue, ExtractionError> => {
  const bounds = LEAN_INT_BOUNDS.get(typeName);
  if (bounds !== undefined) {
    if (value.kind !== "int")
      return extFail(
        "unparseable-expression",
        `Lean value of kind '${value.kind}' does not match declared type ${typeName}`
      );
    const big = BigInt(value.value);
    const [min, max] = bounds;
    if ((min !== null && big < min) || (max !== null && big > max))
      return extFail(
        "unparseable-expression",
        `Lean literal ${value.value} out of range for ${typeName}`
      );
    return Result.succeed(value);
  }
  if (typeName === "Bool") {
    if (value.kind !== "bool")
      return extFail(
        "unparseable-expression",
        `Lean value of kind '${value.kind}' does not match declared type Bool`
      );
    return Result.succeed(value);
  }
  if (typeName === "String") {
    if (value.kind !== "string")
      return extFail(
        "unparseable-expression",
        `Lean value of kind '${value.kind}' does not match declared type String`
      );
    return Result.succeed(value);
  }
  if (typeName === "Float") {
    if (value.kind === "decimal") {
      const checked = validateExactFloatDecimal(value.value);
      if (Result.isFailure(checked))
        return extFail("unparseable-expression", checked.failure);
      return Result.succeed(value);
    }
    if (value.kind === "int") {
      const decStr = `${value.value}.0`;
      const checked = validateExactFloatDecimal(decStr);
      if (Result.isFailure(checked))
        return extFail("unparseable-expression", checked.failure);
      return Result.succeed({ kind: "decimal", value: decStr });
    }
    return extFail(
      "unparseable-expression",
      `Lean value of kind '${value.kind}' does not match declared type Float`
    );
  }
  return extFail(
    "unparseable-expression",
    `Unsupported Lean type annotation: ${typeName}`
  );
};

const isSupportedLeanScalarType = (name: string): boolean =>
  LEAN_INT_BOUNDS.has(name) ||
  name === "Bool" ||
  name === "String" ||
  name === "Float";

const parseLeanTypeAnnotation = (
  rawTokens: ReadonlyArray<LeanToken>
): Result.Result<
  | { readonly kind: "scalar"; readonly name: string }
  | { readonly kind: "table"; readonly valueType: string },
  ExtractionError
> => {
  const tokens = unwrapLeanParens(rawTokens);
  if (tokens.length === 1 && tokens[0]?.kind === "ident") {
    const name = tokens[0].text;
    if (isSupportedLeanScalarType(name))
      return Result.succeed({ kind: "scalar", name });
    return extFail(
      "unparseable-expression",
      `Unsupported Lean type annotation: ${name}`
    );
  }
  if (
    tokens.length >= 2 &&
    tokens[0]?.kind === "ident" &&
    tokens[0].text === "List"
  ) {
    const elem = unwrapLeanParens(tokens.slice(1));
    if (
      elem.length === 3 &&
      elem[0]?.kind === "ident" &&
      elem[0].text === "String" &&
      elem[1]?.kind === "symbol" &&
      elem[1].text === "×" &&
      elem[2]?.kind === "ident" &&
      isSupportedLeanScalarType(elem[2].text)
    )
      return Result.succeed({ kind: "table", valueType: elem[2].text });
    if (
      elem.length === 3 &&
      elem[0]?.kind === "ident" &&
      elem[0].text === "Prod" &&
      elem[1]?.kind === "ident" &&
      elem[1].text === "String" &&
      elem[2]?.kind === "ident" &&
      isSupportedLeanScalarType(elem[2].text)
    )
      return Result.succeed({ kind: "table", valueType: elem[2].text });
  }
  return extFail(
    "unparseable-expression",
    `Unsupported Lean type annotation: ${Arr.join(
      Arr.map(tokens, (t) => t.text),
      " "
    )}`
  );
};

interface ExtractedBinding {
  readonly named?: boolean;
  readonly value: ParityValue;
  readonly resolvedDeclId: string;
}

interface LeanMatch {
  readonly rhs: ReadonlyArray<LeanToken>;
  readonly typeTokens: ReadonlyArray<LeanToken> | undefined;
  readonly fullName: string;
  readonly tokenIndex: number;
}

const extractLeanConst = (
  source: string,
  selector: string,
  ordered: boolean
): Result.Result<ExtractedBinding, ExtractionError> => {
  if (
    !/^[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*$/u.test(
      selector
    )
  )
    return extFail(
      "invalid-selector",
      `Invalid Lean constant selector: ${selector}`
    );
  const tokRes = tokenizeLean(source);
  if (Result.isFailure(tokRes)) return Result.fail(tokRes.failure);
  const tokens = tokRes.success;
  const scopeStack: Array<{
    readonly kind: "namespace" | "section";
    readonly name: string | null;
  }> = [];
  const matches: Array<LeanMatch> = [];
  let braceDepth = 0;

  const isDeclStart = (idx: number): boolean => {
    const t = tokens[idx];
    if (t === undefined) return false;
    if (t.kind === "symbol" && t.text === "@[") return true;
    return t.kind === "ident" && LEAN_DECL_KEYWORDS.has(t.text);
  };

  let i = 0;
  while (i < tokens.length) {
    const t = tokens[i];
    if (t === undefined) break;
    if (t.kind === "symbol") {
      if (t.text === "{") braceDepth += 1;
      else if (t.text === "}" && braceDepth > 0) braceDepth -= 1;
      i += 1;
      continue;
    }
    if (braceDepth === 0 && t.kind === "ident" && t.text === "namespace") {
      const nameRead = readLeanDottedIdent(tokens, i + 1);
      if (nameRead !== undefined) {
        const parts = Str.split(".")(nameRead[0]);
        for (const part of parts) {
          scopeStack.push({ kind: "namespace", name: part });
        }
        i = nameRead[1];
        continue;
      }
    }
    if (braceDepth === 0 && t.kind === "ident" && t.text === "section") {
      const nextTok = tokens[i + 1];
      if (
        nextTok !== undefined &&
        nextTok.line === t.line &&
        nextTok.kind === "ident" &&
        !LEAN_DECL_KEYWORDS.has(nextTok.text)
      ) {
        const nameRead = readLeanDottedIdent(tokens, i + 1);
        if (nameRead !== undefined) {
          const parts = Str.split(".")(nameRead[0]);
          for (const part of parts) {
            scopeStack.push({ kind: "section", name: part });
          }
          i = nameRead[1];
          continue;
        }
      }
      scopeStack.push({ kind: "section", name: null });
      i += 1;
      continue;
    }
    if (braceDepth === 0 && t.kind === "ident" && t.text === "end") {
      const nextTok = tokens[i + 1];
      if (
        nextTok !== undefined &&
        nextTok.line === t.line &&
        nextTok.kind === "ident" &&
        !LEAN_DECL_KEYWORDS.has(nextTok.text)
      ) {
        const nameRead = readLeanDottedIdent(tokens, i + 1);
        if (nameRead !== undefined) {
          const parts = Str.split(".")(nameRead[0]);
          if (scopeStack.length < parts.length)
            return extFail(
              "unparseable-expression",
              `Unmatched Lean 'end ${nameRead[0]}'`
            );
          for (let p = parts.length - 1; p >= 0; p -= 1) {
            const top = scopeStack[scopeStack.length - 1];
            const expectedPart = parts[p];
            if (top === undefined || top.name !== expectedPart)
              return extFail(
                "unparseable-expression",
                `Unmatched Lean 'end ${nameRead[0]}'`
              );
            scopeStack.pop();
          }
          i = nameRead[1];
          continue;
        }
      }
      if (scopeStack.length === 0)
        return extFail("unparseable-expression", "Unmatched Lean 'end'");
      scopeStack.pop();
      i += 1;
      continue;
    }
    if (t.kind === "ident" && (t.text === "def" || t.text === "abbrev")) {
      let prev = i - 1;
      while (
        prev >= 0 &&
        tokens[prev]?.kind === "ident" &&
        LEAN_MODIFIERS.has(tokens[prev]?.text ?? "")
      ) {
        prev -= 1;
      }
      const nameRead = readLeanDottedIdent(tokens, i + 1);
      if (nameRead === undefined) {
        i += 1;
        continue;
      }
      const [declName, afterName] = nameRead;
      const nsParts: Array<string> = [];
      for (const frame of scopeStack) {
        if (frame.kind === "namespace" && frame.name !== null)
          nsParts.push(frame.name);
      }
      const fullName =
        nsParts.length > 0 ? `${Arr.join(nsParts, ".")}.${declName}` : declName;
      if (fullName !== selector) {
        i = afterName;
        continue;
      }
      let j = afterName;
      let hasParamBinders = false;
      let colonIdx = -1;
      let pDepth = 0;
      let assignIdx = -1;
      while (j < tokens.length) {
        const cur = tokens[j];
        if (cur === undefined) break;
        if (pDepth === 0) {
          if (cur.kind === "symbol" && cur.text === ":=") {
            assignIdx = j;
            break;
          }
          if (cur.kind === "symbol" && cur.text === ":" && colonIdx < 0) {
            colonIdx = j;
            j += 1;
            continue;
          }
          if (
            colonIdx < 0 &&
            (cur.kind === "ident" ||
              (cur.kind === "symbol" &&
                (cur.text === "(" || cur.text === "{" || cur.text === "[")))
          ) {
            hasParamBinders = true;
          }
          if (cur.kind === "symbol" && cur.text === ";") break;
          if (isDeclStart(j) && j > afterName) break;
        }
        if (
          cur.kind === "symbol" &&
          (cur.text === "(" || cur.text === "{" || cur.text === "[")
        )
          pDepth += 1;
        else if (
          cur.kind === "symbol" &&
          (cur.text === ")" || cur.text === "}" || cur.text === "]") &&
          pDepth > 0
        )
          pDepth -= 1;
        j += 1;
      }
      if (hasParamBinders)
        return extFail(
          "unparseable-expression",
          `Lean declaration ${fullName} takes parameters and is not a constant`
        );
      if (assignIdx < 0)
        return extFail(
          "unparseable-expression",
          `Lean declaration ${fullName} has no ':=' value`
        );
      let k = assignIdx + 1;
      let rDepth = 0;
      while (k < tokens.length) {
        const cur = tokens[k];
        if (cur === undefined) break;
        if (rDepth === 0) {
          if (cur.kind === "symbol" && cur.text === ";") break;
          if (isDeclStart(k)) break;
        }
        if (
          cur.kind === "symbol" &&
          (cur.text === "(" || cur.text === "{" || cur.text === "[")
        )
          rDepth += 1;
        else if (
          cur.kind === "symbol" &&
          (cur.text === ")" || cur.text === "}" || cur.text === "]") &&
          rDepth > 0
        )
          rDepth -= 1;
        k += 1;
      }
      const rhsStop = tokens[k];
      if (rhsStop?.kind === "ident" && rhsStop.text === "where")
        return extFail(
          "unparseable-expression",
          `Lean declaration ${fullName} has a 'where' clause and is not a simple constant`
        );
      matches.push({
        rhs: tokens.slice(assignIdx + 1, k),
        typeTokens:
          colonIdx >= 0 ? tokens.slice(colonIdx + 1, assignIdx) : undefined,
        fullName,
        tokenIndex: i,
      });
      i = k;
      continue;
    }
    i += 1;
  }

  if (matches.length === 0)
    return extFail("unresolved-symbol", `Lean constant not found: ${selector}`);
  if (matches.length > 1)
    return extFail(
      "ambiguous-definition",
      `Lean constant defined ${String(matches.length)} times: ${selector}`
    );
  const firstMatch = matches[0];
  if (firstMatch === undefined)
    return extFail("unresolved-symbol", `Lean constant not found: ${selector}`);
  if (firstMatch.rhs.length > MAX_CONFIG_PARITY_EXPRESSION_LENGTH)
    return extFail(
      "unparseable-expression",
      `Lean expression too long: ${selector}`
    );
  const resolvedDeclId = `${firstMatch.fullName}@${String(firstMatch.tokenIndex)}`;
  const parsedValRes = parseLeanValue(firstMatch.rhs, ordered);
  if (Result.isFailure(parsedValRes)) return Result.fail(parsedValRes.failure);
  if (firstMatch.typeTokens === undefined)
    return Result.succeed({ value: parsedValRes.success, resolvedDeclId });
  const typeRes = parseLeanTypeAnnotation(firstMatch.typeTokens);
  if (Result.isFailure(typeRes)) return Result.fail(typeRes.failure);
  const value = parsedValRes.success;
  if (typeRes.success.kind === "scalar") {
    if (value.kind === "table" || value.kind === "enum")
      return extFail(
        "unparseable-expression",
        `Lean value of kind '${value.kind}' does not match declared type ${typeRes.success.name}`
      );
    const scalarRes = validateLeanScalarAgainstType(
      value,
      typeRes.success.name
    );
    if (Result.isFailure(scalarRes)) return Result.fail(scalarRes.failure);
    return Result.succeed({ value: scalarRes.success, resolvedDeclId });
  }
  if (value.kind !== "table")
    return extFail(
      "unparseable-expression",
      `Lean value of kind '${value.kind}' does not match declared list table type`
    );
  const validatedEntries: Array<ParityTableEntry> = [];
  for (const entry of value.entries) {
    const vRes = validateLeanScalarAgainstType(
      entry.value,
      typeRes.success.valueType
    );
    if (Result.isFailure(vRes)) return Result.fail(vRes.failure);
    validatedEntries.push({ key: entry.key, value: vRes.success });
  }
  return Result.succeed({
    value: canonicalParityValue(
      { kind: "table", entries: validatedEntries },
      ordered
    ),
    resolvedDeclId,
  });
};

interface RustToken {
  readonly kind:
    | "ident"
    | "number"
    | "string"
    | "bstring"
    | "char"
    | "lifetime"
    | "symbol";
  readonly text: string;
}

const RUST_FLOAT_SUFFIXES = ["f32", "f64"] as const;
const RUST_INT_SUFFIXES = [
  "u128",
  "i128",
  "usize",
  "isize",
  "u64",
  "i64",
  "u32",
  "i32",
  "u16",
  "i16",
  "u8",
  "i8",
] as const;

const tokenizeRust = (
  src: string
): Result.Result<ReadonlyArray<RustToken>, ExtractionError> => {
  const tokens: Array<RustToken> = [];
  const len = src.length;
  let i = 0;

  const readCookedString = (
    startIdx: number
  ): Result.Result<readonly [string, number], ExtractionError> => {
    let j = startIdx + 1;
    let out = "";
    while (j < len) {
      const ch = sCode(src, j);
      if (ch === 0x22) return Result.succeed([out, j + 1]);
      if (ch === 0x5c) {
        if (src[j + 1] === "\n") {
          j += 2;
          while (j < len && isWs(sCode(src, j))) j += 1;
          continue;
        }
        const esc = decodeCommonEscape(src, j + 1);
        if (Result.isFailure(esc))
          return extFail("unparseable-expression", esc.failure);
        out += esc.success[0];
        j = esc.success[1];
        continue;
      }
      out += src[j] ?? "";
      j += 1;
    }
    return extFail(
      "unparseable-expression",
      "Unterminated Rust string literal"
    );
  };

  const readRawString = (
    startIdx: number
  ): Result.Result<readonly [string, number], ExtractionError> => {
    let j = startIdx;
    let hashes = 0;
    while (j < len && src[j] === "#") {
      hashes += 1;
      j += 1;
    }
    if (j >= len || src[j] !== '"')
      return extFail("unparseable-expression", "Malformed Rust raw string");
    j += 1;
    const contentStart = j;
    const closer = `"${Str.repeat(hashes)("#")}`;
    const closeIdx = sIdx(src, closer, contentStart);
    if (closeIdx < 0)
      return extFail("unparseable-expression", "Unterminated Rust raw string");
    return Result.succeed([
      sSlice(src, contentStart, closeIdx),
      closeIdx + closer.length,
    ]);
  };

  while (i < len) {
    const c = sCode(src, i);
    if (isWs(c)) {
      i += 1;
      continue;
    }
    if (c === 0x2f && sCode(src, i + 1) === 0x2f) {
      i += 2;
      while (i < len && sCode(src, i) !== 0x0a) i += 1;
      continue;
    }
    if (c === 0x2f && sCode(src, i + 1) === 0x2a) {
      i += 2;
      let depth = 1;
      while (i < len && depth > 0) {
        if (sCode(src, i) === 0x2f && sCode(src, i + 1) === 0x2a) {
          depth += 1;
          i += 2;
        } else if (sCode(src, i) === 0x2a && sCode(src, i + 1) === 0x2f) {
          depth -= 1;
          i += 2;
        } else {
          i += 1;
        }
      }
      if (depth > 0)
        return extFail(
          "unparseable-expression",
          "Unterminated Rust block comment"
        );
      continue;
    }
    if (
      c === 0x62 &&
      src[i + 1] === "r" &&
      (src[i + 2] === '"' || src[i + 2] === "#")
    ) {
      const res = readRawString(i + 2);
      if (Result.isFailure(res)) return Result.fail(res.failure);
      tokens.push({ kind: "bstring", text: res.success[0] });
      i = res.success[1];
      continue;
    }
    if (c === 0x62 && src[i + 1] === '"') {
      const res = readCookedString(i + 1);
      if (Result.isFailure(res)) return Result.fail(res.failure);
      tokens.push({ kind: "bstring", text: res.success[0] });
      i = res.success[1];
      continue;
    }
    if (c === 0x72 && (src[i + 1] === '"' || src[i + 1] === "#")) {
      const res = readRawString(i + 1);
      if (Result.isFailure(res)) return Result.fail(res.failure);
      tokens.push({ kind: "string", text: res.success[0] });
      i = res.success[1];
      continue;
    }
    if (c === 0x22) {
      const res = readCookedString(i);
      if (Result.isFailure(res)) return Result.fail(res.failure);
      tokens.push({ kind: "string", text: res.success[0] });
      i = res.success[1];
      continue;
    }
    if (c === 0x62 && src[i + 1] === "'") {
      let j = i + 2;
      if (src[j] === "\\") {
        const esc = decodeCommonEscape(src, j + 1);
        if (Result.isFailure(esc))
          return extFail("unparseable-expression", esc.failure);
        j = esc.success[1];
      } else {
        j += 1;
      }
      if (src[j] !== "'")
        return extFail(
          "unparseable-expression",
          "Unterminated Rust byte literal"
        );
      tokens.push({ kind: "char", text: sSlice(src, i, j + 1) });
      i = j + 1;
      continue;
    }
    if (c === 0x27) {
      let j = i + 1;
      if (src[j] === "\\") {
        const esc = decodeCommonEscape(src, j + 1);
        if (Result.isFailure(esc))
          return extFail("unparseable-expression", esc.failure);
        j = esc.success[1];
        if (src[j] !== "'")
          return extFail(
            "unparseable-expression",
            "Unterminated Rust char literal"
          );
        tokens.push({ kind: "char", text: sSlice(src, i, j + 1) });
        i = j + 1;
        continue;
      }
      if (i + 2 < len && src[i + 2] === "'") {
        tokens.push({ kind: "char", text: sSlice(src, i, i + 3) });
        i += 3;
        continue;
      }
      if (j < len && isIdentStart(sCode(src, j))) {
        j += 1;
        while (j < len && isIdentCont(sCode(src, j))) j += 1;
        tokens.push({ kind: "lifetime", text: sSlice(src, i, j) });
        i = j;
        continue;
      }
      return extFail(
        "unparseable-expression",
        "Unterminated Rust char literal"
      );
    }
    if (isAsciiDigit(c)) {
      const start = i;
      if (c === 0x30 && (src[i + 1] === "x" || src[i + 1] === "X")) {
        i += 2;
        while (i < len && /[0-9a-fA-F_]/u.test(src[i] ?? "")) i += 1;
      } else if (c === 0x30 && (src[i + 1] === "b" || src[i + 1] === "B")) {
        i += 2;
        while (i < len && /[01_]/u.test(src[i] ?? "")) i += 1;
      } else if (c === 0x30 && (src[i + 1] === "o" || src[i + 1] === "O")) {
        i += 2;
        while (i < len && /[0-7_]/u.test(src[i] ?? "")) i += 1;
      } else {
        while (i < len && (isAsciiDigit(sCode(src, i)) || sCode(src, i) === 95))
          i += 1;
        if (src[i] === "." && i + 1 < len && isAsciiDigit(sCode(src, i + 1))) {
          i += 1;
          while (
            i < len &&
            (isAsciiDigit(sCode(src, i)) || sCode(src, i) === 95)
          )
            i += 1;
        }
        if (src[i] === "e" || src[i] === "E") {
          const expStart = i;
          i += 1;
          if (src[i] === "+" || src[i] === "-") i += 1;
          if (i < len && isAsciiDigit(sCode(src, i))) {
            while (
              i < len &&
              (isAsciiDigit(sCode(src, i)) || sCode(src, i) === 95)
            )
              i += 1;
          } else {
            i = expStart;
          }
        }
      }
      while (i < len && isIdentCont(sCode(src, i))) i += 1;
      tokens.push({ kind: "number", text: sSlice(src, start, i) });
      continue;
    }
    if (isIdentStart(c)) {
      const start = i;
      i += 1;
      while (i < len && isIdentCont(sCode(src, i))) i += 1;
      tokens.push({ kind: "ident", text: sSlice(src, start, i) });
      continue;
    }
    if (c === 0x3a && sCode(src, i + 1) === 0x3a) {
      tokens.push({ kind: "symbol", text: "::" });
      i += 2;
      continue;
    }
    tokens.push({ kind: "symbol", text: src[i] ?? "" });
    i += 1;
  }
  return Result.succeed(tokens);
};

interface ParsedRustScalar {
  readonly value: ParityScalarValue;
  readonly suffix: string | undefined;
}

const RUST_INT_BOUNDS: ReadonlyMap<string, readonly [bigint, bigint]> = new Map(
  [
    ["u8", [0n, 255n]],
    ["u16", [0n, 65535n]],
    ["u32", [0n, 4294967295n]],
    ["u64", [0n, 18446744073709551615n]],
    ["u128", [0n, 340282366920938463463374607431768211455n]],
    ["usize", [0n, 4294967295n]],
    ["i8", [-128n, 127n]],
    ["i16", [-32768n, 32767n]],
    ["i32", [-2147483648n, 2147483647n]],
    ["i64", [-9223372036854775808n, 9223372036854775807n]],
    [
      "i128",
      [
        -170141183460469231731687303715884105728n,
        170141183460469231731687303715884105727n,
      ],
    ],
    ["isize", [-2147483648n, 2147483647n]],
  ]
);

const validateExactF32Decimal = (
  canonicalDecimal: string
): Result.Result<string, string> => {
  const f64Checked = validateExactFloatDecimal(canonicalDecimal);
  if (Result.isFailure(f64Checked)) return f64Checked;
  const num = Number(canonicalDecimal);
  if (!Number.isFinite(num) || Math.fround(num) !== num)
    return Result.fail(
      `Decimal literal ${canonicalDecimal} is not exactly representable in IEEE-754 f32`
    );
  return Result.succeed(canonicalDecimal);
};

const parseRustNumericDetailed = (
  raw: string,
  signPrefix: string
): Result.Result<ParsedRustScalar, ExtractionError> => {
  let body = raw;
  const isRadixInt =
    sStarts(body, "0x") ||
    sStarts(body, "0X") ||
    sStarts(body, "0b") ||
    sStarts(body, "0B") ||
    sStarts(body, "0o") ||
    sStarts(body, "0O");
  let forceDecimal = false;
  let suffix: string | undefined;
  if (!isRadixInt) {
    for (const candidate of RUST_FLOAT_SUFFIXES) {
      if (sEnds(body, candidate)) {
        body = sSlice(body, 0, body.length - candidate.length);
        if (sEnds(body, "_")) body = sSlice(body, 0, body.length - 1);
        forceDecimal = true;
        suffix = candidate;
        break;
      }
    }
  }
  if (!forceDecimal) {
    for (const candidate of RUST_INT_SUFFIXES) {
      if (sEnds(body, candidate)) {
        body = sSlice(body, 0, body.length - candidate.length);
        if (sEnds(body, "_")) body = sSlice(body, 0, body.length - 1);
        suffix = candidate;
        break;
      }
    }
  }
  const combined = `${signPrefix}${body}`;
  if (forceDecimal || isDecimalLike(body)) {
    const parsed = parseExactDecimalValue(combined);
    if (Result.isFailure(parsed))
      return extFail("unparseable-expression", parsed.failure);
    return Result.succeed({ value: parsed.success, suffix });
  }
  const parsed = parseExactIntValue(combined);
  if (Result.isFailure(parsed))
    return extFail("unparseable-expression", parsed.failure);
  return Result.succeed({ value: parsed.success, suffix });
};

const unwrapRustParens = (
  tokens: ReadonlyArray<RustToken>
): ReadonlyArray<RustToken> => {
  let slice = tokens;
  while (
    slice.length >= 2 &&
    slice[0]?.kind === "symbol" &&
    slice[0].text === "(" &&
    slice[slice.length - 1]?.kind === "symbol" &&
    slice[slice.length - 1]?.text === ")"
  ) {
    let depth = 0;
    let wrapsAll = true;
    for (let i = 0; i < slice.length - 1; i += 1) {
      const tok = slice[i];
      if (tok?.kind === "symbol" && tok.text === "(") depth += 1;
      else if (tok?.kind === "symbol" && tok.text === ")") {
        depth -= 1;
        if (depth === 0) {
          wrapsAll = false;
          break;
        }
      }
    }
    if (!wrapsAll) break;
    slice = slice.slice(1, slice.length - 1);
  }
  return slice;
};

const parseRustValueDetailed = (
  rawTokens: ReadonlyArray<RustToken>
): Result.Result<ParsedRustScalar, ExtractionError> => {
  const tokens = unwrapRustParens(rawTokens);
  if (tokens.length === 0)
    return extFail("unparseable-expression", "Empty Rust constant expression");
  if (tokens.length === 1) {
    const t = tokens[0];
    if (t === undefined)
      return extFail(
        "unparseable-expression",
        "Empty Rust constant expression"
      );
    if (t.kind === "ident" && (t.text === "true" || t.text === "false"))
      return Result.succeed({
        value: { kind: "bool", value: t.text === "true" },
        suffix: undefined,
      });
    if (t.kind === "string") {
      const checked = validateDecodedString(t.text);
      if (Result.isFailure(checked))
        return extFail("unparseable-expression", checked.failure);
      return Result.succeed({
        value: { kind: "string", value: checked.success },
        suffix: undefined,
      });
    }
    if (t.kind === "number") return parseRustNumericDetailed(t.text, "");
    return extFail(
      "unparseable-expression",
      `Unsupported Rust expression token: ${t.text}`
    );
  }
  if (
    tokens.length === 2 &&
    tokens[0]?.kind === "symbol" &&
    (tokens[0].text === "-" || tokens[0].text === "+") &&
    tokens[1]?.kind === "number"
  ) {
    return parseRustNumericDetailed(tokens[1].text, tokens[0].text);
  }
  return extFail(
    "unparseable-expression",
    `Unparseable Rust constant expression: ${Arr.join(
      Arr.map(tokens, (t) => t.text),
      " "
    )}`
  );
};

const parseRustValue = (
  rawTokens: ReadonlyArray<RustToken>
): Result.Result<ParityScalarValue, ExtractionError> => {
  const res = parseRustValueDetailed(rawTokens);
  if (Result.isFailure(res)) return Result.fail(res.failure);
  return Result.succeed(res.success.value);
};

const parseRustConstType = (
  rawTokens: ReadonlyArray<RustToken>
): Result.Result<string, ExtractionError> => {
  const tokens = unwrapRustParens(rawTokens);
  if (tokens.length === 1 && tokens[0]?.kind === "ident") {
    const name = tokens[0].text;
    if (
      RUST_INT_BOUNDS.has(name) ||
      name === "f32" ||
      name === "f64" ||
      name === "bool"
    )
      return Result.succeed(name);
  }
  if (
    tokens.length === 2 &&
    tokens[0]?.kind === "symbol" &&
    tokens[0].text === "&" &&
    tokens[1]?.kind === "ident" &&
    tokens[1].text === "str"
  )
    return Result.succeed("&str");
  if (
    tokens.length === 3 &&
    tokens[0]?.kind === "symbol" &&
    tokens[0].text === "&" &&
    tokens[1]?.kind === "lifetime" &&
    tokens[1].text === "'static" &&
    tokens[2]?.kind === "ident" &&
    tokens[2].text === "str"
  )
    return Result.succeed("&str");
  return extFail(
    "unparseable-expression",
    `Unsupported Rust const type annotation: ${Arr.join(
      Arr.map(tokens, (t) => t.text),
      " "
    )}`
  );
};

const validateRustScalarAgainstType = (
  parsed: ParsedRustScalar,
  typeName: string
): Result.Result<ParityScalarValue, ExtractionError> => {
  const bounds = RUST_INT_BOUNDS.get(typeName);
  if (bounds !== undefined) {
    if (parsed.value.kind !== "int")
      return extFail(
        "unparseable-expression",
        `Rust value of kind '${parsed.value.kind}' does not match declared type ${typeName}`
      );
    if (parsed.suffix !== undefined && parsed.suffix !== typeName)
      return extFail(
        "unparseable-expression",
        `Rust literal suffix '${parsed.suffix}' does not match declared type ${typeName}`
      );
    const big = BigInt(parsed.value.value);
    const [min, max] = bounds;
    if (big < min || big > max)
      return extFail(
        "unparseable-expression",
        `Rust literal ${parsed.value.value} out of range for ${typeName}`
      );
    return Result.succeed(parsed.value);
  }
  if (typeName === "f32" || typeName === "f64") {
    if (parsed.value.kind !== "decimal")
      return extFail(
        "unparseable-expression",
        `Rust value of kind '${parsed.value.kind}' does not match declared type ${typeName}`
      );
    if (parsed.suffix !== undefined && parsed.suffix !== typeName)
      return extFail(
        "unparseable-expression",
        `Rust literal suffix '${parsed.suffix}' does not match declared type ${typeName}`
      );
    const checked =
      typeName === "f32"
        ? validateExactF32Decimal(parsed.value.value)
        : validateExactFloatDecimal(parsed.value.value);
    if (Result.isFailure(checked))
      return extFail("unparseable-expression", checked.failure);
    return Result.succeed(parsed.value);
  }
  if (typeName === "bool") {
    if (parsed.value.kind !== "bool")
      return extFail(
        "unparseable-expression",
        `Rust value of kind '${parsed.value.kind}' does not match declared type bool`
      );
    return Result.succeed(parsed.value);
  }
  if (typeName === "&str") {
    if (parsed.value.kind !== "string")
      return extFail(
        "unparseable-expression",
        `Rust value of kind '${parsed.value.kind}' does not match declared type &str`
      );
    return Result.succeed(parsed.value);
  }
  return extFail(
    "unparseable-expression",
    `Unsupported Rust const type annotation: ${typeName}`
  );
};

const isRustCfgAttr = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  end: number
): boolean => {
  let j = start + 1;
  if (tokens[j]?.kind === "symbol" && tokens[j]?.text === "!") j += 1;
  if (tokens[j]?.kind !== "symbol" || tokens[j]?.text !== "[") return false;
  j += 1;
  const limit = Math.min(end, tokens.length) - 1;
  let pDepth = 0;
  let expectPathSeg = true;
  while (j < limit) {
    const t = tokens[j];
    if (t === undefined) break;
    if (t.kind === "symbol") {
      if (t.text === "(" || t.text === "[" || t.text === "{") {
        pDepth += 1;
        expectPathSeg = false;
      } else if (t.text === ")" || t.text === "]" || t.text === "}") {
        if (pDepth > 0) pDepth -= 1;
      } else if (pDepth === 0 && t.text === ",") {
        expectPathSeg = true;
      } else if (pDepth === 0 && t.text === "::") {
        expectPathSeg = true;
      } else if (pDepth === 0 && t.text === "=") {
        expectPathSeg = false;
      }
      j += 1;
      continue;
    }
    if (pDepth === 0 && expectPathSeg && t.kind === "ident") {
      if (t.text === "cfg" || t.text === "cfg_attr") return true;
      expectPathSeg = false;
    }
    j += 1;
  }
  return false;
};

interface RustItemScope {
  readonly atModuleLevel: boolean;
  readonly scope: ReadonlyArray<string>;
  readonly hasCfg: boolean;
  readonly inMacro: boolean;
}

interface RustBraceFrame {
  readonly kind: "mod" | "other";
  readonly name: string | null;
  readonly hasCfg: boolean;
}

const findBalancedRustDelimiterEnd = (
  tokens: ReadonlyArray<RustToken>,
  openIdx: number
): number => {
  const opener = tokens[openIdx];
  if (opener === undefined || opener.kind !== "symbol") return -1;
  const openChar = opener.text;
  if (openChar !== "(" && openChar !== "[" && openChar !== "{") return -1;
  let closeChar = "}";
  if (openChar === "(") closeChar = ")";
  else if (openChar === "[") closeChar = "]";
  const stack: Array<string> = [closeChar];
  for (let j = openIdx + 1; j < tokens.length; j += 1) {
    const cur = tokens[j];
    if (cur === undefined || cur.kind !== "symbol") continue;
    if (cur.text === "(") stack.push(")");
    else if (cur.text === "[") stack.push("]");
    else if (cur.text === "{") stack.push("}");
    else if (cur.text === ")" || cur.text === "]" || cur.text === "}") {
      const expected = stack.pop();
      if (expected !== cur.text) return -1;
      if (stack.length === 0) return j + 1;
    }
  }
  return -1;
};

const analyzeRustScopes = (
  tokens: ReadonlyArray<RustToken>
): Result.Result<ReadonlyArray<RustItemScope>, ExtractionError> => {
  const result: Array<RustItemScope> = [];
  const frames: Array<RustBraceFrame> = [];
  let fileHasCfg = false;
  let pendingCfg = false;
  let pendingMod: { readonly name: string; readonly hasCfg: boolean } | null =
    null;

  const isAtModLevel = (): boolean =>
    Arr.every(frames, (f) => f.kind === "mod");

  const enclosingHasCfg = (): boolean =>
    fileHasCfg || Arr.some(frames, (f) => f.hasCfg);

  const currentScope = (): ReadonlyArray<string> => {
    const names: Array<string> = [];
    for (const f of frames) {
      if (f.kind === "mod" && f.name !== null) names.push(f.name);
    }
    return names;
  };

  let i = 0;
  while (i < tokens.length) {
    const t = tokens[i];
    if (t === undefined) break;

    if (
      t.kind === "symbol" &&
      t.text === "#" &&
      tokens[i + 1]?.kind === "symbol" &&
      tokens[i + 1]?.text === "!" &&
      tokens[i + 2]?.kind === "symbol" &&
      tokens[i + 2]?.text === "["
    ) {
      const end = skipRustAttr(tokens, i);
      const isCfg = isRustCfgAttr(tokens, i, end);
      if (isCfg && isAtModLevel()) {
        if (frames.length === 0) {
          fileHasCfg = true;
        } else {
          const topIdx = frames.length - 1;
          const top = frames[topIdx];
          if (top !== undefined) frames[topIdx] = { ...top, hasCfg: true };
        }
      }
      while (i < end && i < tokens.length) {
        result.push({
          atModuleLevel: isAtModLevel(),
          scope: currentScope(),
          hasCfg: enclosingHasCfg() || pendingCfg,
          inMacro: false,
        });
        i += 1;
      }
      continue;
    }

    if (
      t.kind === "symbol" &&
      t.text === "#" &&
      tokens[i + 1]?.kind === "symbol" &&
      tokens[i + 1]?.text === "["
    ) {
      const end = skipRustAttr(tokens, i);
      if (isRustCfgAttr(tokens, i, end)) pendingCfg = true;
      while (i < end && i < tokens.length) {
        result.push({
          atModuleLevel: isAtModLevel(),
          scope: currentScope(),
          hasCfg: enclosingHasCfg() || pendingCfg,
          inMacro: false,
        });
        i += 1;
      }
      continue;
    }

    if (
      t.kind === "ident" &&
      t.text === "macro_rules" &&
      tokens[i + 1]?.kind === "symbol" &&
      tokens[i + 1]?.text === "!" &&
      tokens[i + 2]?.kind === "ident" &&
      tokens[i + 3]?.kind === "symbol" &&
      (tokens[i + 3]?.text === "(" ||
        tokens[i + 3]?.text === "[" ||
        tokens[i + 3]?.text === "{")
    ) {
      let end = findBalancedRustDelimiterEnd(tokens, i + 3);
      if (end < 0)
        return extFail(
          "unparseable-expression",
          "Unterminated Rust macro_rules! token tree"
        );
      if (
        tokens[i + 3]?.text !== "{" &&
        tokens[end]?.kind === "symbol" &&
        tokens[end]?.text === ";"
      )
        end += 1;
      const atMod = isAtModLevel();
      const cfg = enclosingHasCfg() || pendingCfg;
      const scope = currentScope();
      while (i < end && i < tokens.length) {
        result.push({
          atModuleLevel: atMod,
          scope,
          hasCfg: cfg,
          inMacro: true,
        });
        i += 1;
      }
      pendingMod = null;
      pendingCfg = false;
      continue;
    }

    if (
      t.kind === "ident" &&
      tokens[i + 1]?.kind === "symbol" &&
      tokens[i + 1]?.text === "!" &&
      tokens[i + 2]?.kind === "symbol" &&
      (tokens[i + 2]?.text === "(" ||
        tokens[i + 2]?.text === "[" ||
        tokens[i + 2]?.text === "{")
    ) {
      const end = findBalancedRustDelimiterEnd(tokens, i + 2);
      if (end < 0)
        return extFail(
          "unparseable-expression",
          `Unterminated Rust macro invocation '${t.text}!'`
        );
      const atMod = isAtModLevel();
      const cfg = enclosingHasCfg() || pendingCfg;
      const scope = currentScope();
      while (i < end && i < tokens.length) {
        result.push({
          atModuleLevel: atMod,
          scope,
          hasCfg: cfg,
          inMacro: true,
        });
        i += 1;
      }
      if (tokens[i]?.kind === "symbol" && tokens[i]?.text === ";") {
        pendingMod = null;
        pendingCfg = false;
      } else if (tokens[i - 1]?.text === "}") {
        pendingMod = null;
        pendingCfg = false;
      }
      continue;
    }

    const atMod = isAtModLevel();
    const cfg = enclosingHasCfg() || pendingCfg;
    const scope = currentScope();
    result.push({ atModuleLevel: atMod, scope, hasCfg: cfg, inMacro: false });

    if (
      atMod &&
      t.kind === "ident" &&
      t.text === "mod" &&
      tokens[i + 2]?.kind === "symbol" &&
      tokens[i + 2]?.text === "{"
    ) {
      const modNameTok = tokens[i + 1];
      if (modNameTok?.kind === "ident")
        pendingMod = { name: modNameTok.text, hasCfg: pendingCfg };
    }

    if (t.kind === "symbol" && t.text === "{") {
      if (pendingMod !== null) {
        frames.push({
          kind: "mod",
          name: pendingMod.name,
          hasCfg: pendingMod.hasCfg,
        });
        pendingMod = null;
      } else {
        frames.push({ kind: "other", name: null, hasCfg: pendingCfg });
      }
      pendingCfg = false;
    } else if (t.kind === "symbol" && t.text === "}") {
      if (frames.length > 0) frames.pop();
      pendingMod = null;
      pendingCfg = false;
    } else if (t.kind === "symbol" && t.text === ";") {
      pendingMod = null;
      pendingCfg = false;
    }

    i += 1;
  }
  return Result.succeed(result);
};

const isRustSelectorValid = (selector: string): boolean =>
  /^[A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*)*$/u.test(selector);

interface RustConstMatch {
  readonly rhs: ReadonlyArray<RustToken>;
  readonly typeTokens: ReadonlyArray<RustToken>;
  readonly fullName: string;
  readonly tokenIndex: number;
}

const extractRustConst = (
  source: string,
  selector: string
): Result.Result<ExtractedBinding, ExtractionError> => {
  if (!isRustSelectorValid(selector))
    return extFail(
      "invalid-selector",
      `Invalid Rust const selector: ${selector}`
    );
  const tokRes = tokenizeRust(source);
  if (Result.isFailure(tokRes)) return Result.fail(tokRes.failure);
  const tokens = tokRes.success;
  const scopesRes = analyzeRustScopes(tokens);
  if (Result.isFailure(scopesRes)) return Result.fail(scopesRes.failure);
  const scopes = scopesRes.success;
  const matches: Array<RustConstMatch> = [];
  let matchHasCfg = false;

  for (let i = 0; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined || t.kind !== "ident" || t.text !== "const") continue;
    const itemScope = scopes[i];
    if (
      itemScope === undefined ||
      !itemScope.atModuleLevel ||
      itemScope.inMacro
    )
      continue;
    const nameTok = tokens[i + 1];
    if (nameTok === undefined || nameTok.kind !== "ident") continue;
    if (
      nameTok.text === "fn" ||
      nameTok.text === "unsafe" ||
      nameTok.text === "async"
    )
      continue;
    const colonTok = tokens[i + 2];
    if (
      colonTok === undefined ||
      colonTok.kind !== "symbol" ||
      colonTok.text !== ":"
    )
      continue;
    const scope = itemScope.scope;
    const fullName =
      scope.length > 0
        ? `${Arr.join(scope, "::")}::${nameTok.text}`
        : nameTok.text;
    if (fullName !== selector) continue;
    if (itemScope.hasCfg) matchHasCfg = true;
    let j = i + 3;
    let depth = 0;
    let eqIdx = -1;
    while (j < tokens.length) {
      const cur = tokens[j];
      if (cur === undefined) break;
      if (depth === 0) {
        if (cur.kind === "symbol" && cur.text === "=") {
          eqIdx = j;
          break;
        }
        if (cur.kind === "symbol" && (cur.text === ";" || cur.text === "{"))
          break;
      }
      if (
        cur.kind === "symbol" &&
        (cur.text === "(" ||
          cur.text === "[" ||
          cur.text === "{" ||
          cur.text === "<")
      )
        depth += 1;
      else if (
        cur.kind === "symbol" &&
        (cur.text === ")" ||
          cur.text === "]" ||
          cur.text === "}" ||
          cur.text === ">") &&
        depth > 0
      )
        depth -= 1;
      j += 1;
    }
    if (eqIdx < 0)
      return extFail(
        "unparseable-expression",
        `Rust const ${fullName} has no '=' value`
      );
    let k = eqIdx + 1;
    let rDepth = 0;
    let semiIdx = -1;
    while (k < tokens.length) {
      const cur = tokens[k];
      if (cur === undefined) break;
      if (rDepth === 0 && cur.kind === "symbol" && cur.text === ";") {
        semiIdx = k;
        break;
      }
      if (
        cur.kind === "symbol" &&
        (cur.text === "(" || cur.text === "[" || cur.text === "{")
      )
        rDepth += 1;
      else if (
        cur.kind === "symbol" &&
        (cur.text === ")" || cur.text === "]" || cur.text === "}") &&
        rDepth > 0
      )
        rDepth -= 1;
      k += 1;
    }
    if (semiIdx < 0)
      return extFail(
        "unparseable-expression",
        `Rust const ${fullName} missing terminating ';'`
      );
    matches.push({
      rhs: tokens.slice(eqIdx + 1, semiIdx),
      typeTokens: tokens.slice(i + 3, eqIdx),
      fullName,
      tokenIndex: i,
    });
    i = semiIdx;
  }

  if (matches.length === 0)
    return extFail("unresolved-symbol", `Rust const not found: ${selector}`);
  if (matches.length > 1)
    return extFail(
      "ambiguous-definition",
      `Rust const defined ${String(matches.length)} times: ${selector}`
    );
  if (matchHasCfg)
    return extFail(
      "unparseable-expression",
      `Rust const ${selector} uses conditional compilation (cfg/cfg_attr)`
    );
  const firstMatch = matches[0];
  if (firstMatch === undefined)
    return extFail("unresolved-symbol", `Rust const not found: ${selector}`);
  if (firstMatch.rhs.length > MAX_CONFIG_PARITY_EXPRESSION_LENGTH)
    return extFail(
      "unparseable-expression",
      `Rust expression too long: ${selector}`
    );
  const typeRes = parseRustConstType(firstMatch.typeTokens);
  if (Result.isFailure(typeRes)) return Result.fail(typeRes.failure);
  const valRes = parseRustValueDetailed(firstMatch.rhs);
  if (Result.isFailure(valRes)) return Result.fail(valRes.failure);
  const checkedRes = validateRustScalarAgainstType(
    valRes.success,
    typeRes.success
  );
  if (Result.isFailure(checkedRes)) return Result.fail(checkedRes.failure);
  return Result.succeed({
    value: checkedRes.success,
    resolvedDeclId: `${firstMatch.fullName}@${String(firstMatch.tokenIndex)}`,
  });
};

const skipRustAttr = (
  tokens: ReadonlyArray<RustToken>,
  start: number
): number => {
  if (tokens[start]?.kind !== "symbol" || tokens[start].text !== "#")
    return start;
  let j = start + 1;
  if (tokens[j]?.kind === "symbol" && tokens[j]?.text === "!") j += 1;
  if (tokens[j]?.kind !== "symbol" || tokens[j]?.text !== "[") return start;
  let depth = 0;
  while (j < tokens.length) {
    const t = tokens[j];
    if (t === undefined) break;
    if (t.kind === "symbol" && t.text === "[") depth += 1;
    else if (t.kind === "symbol" && t.text === "]") {
      depth -= 1;
      if (depth === 0) return j + 1;
    }
    j += 1;
  }
  return tokens.length;
};

interface RustEnumMatch {
  readonly body: ReadonlyArray<RustToken>;
  readonly fullName: string;
  readonly tokenIndex: number;
}

const extractRustEnum = (
  source: string,
  selector: string
): Result.Result<ExtractedBinding, ExtractionError> => {
  if (!isRustSelectorValid(selector))
    return extFail(
      "invalid-selector",
      `Invalid Rust enum selector: ${selector}`
    );
  const tokRes = tokenizeRust(source);
  if (Result.isFailure(tokRes)) return Result.fail(tokRes.failure);
  const tokens = tokRes.success;
  const scopesRes = analyzeRustScopes(tokens);
  if (Result.isFailure(scopesRes)) return Result.fail(scopesRes.failure);
  const scopes = scopesRes.success;
  const matches: Array<RustEnumMatch> = [];
  let matchHasCfg = false;

  for (let i = 0; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined || t.kind !== "ident" || t.text !== "enum") continue;
    const itemScope = scopes[i];
    if (
      itemScope === undefined ||
      !itemScope.atModuleLevel ||
      itemScope.inMacro
    )
      continue;
    const nameTok = tokens[i + 1];
    if (nameTok === undefined || nameTok.kind !== "ident") continue;
    const scope = itemScope.scope;
    const fullName =
      scope.length > 0
        ? `${Arr.join(scope, "::")}::${nameTok.text}`
        : nameTok.text;
    if (fullName !== selector) continue;
    if (itemScope.hasCfg) matchHasCfg = true;
    let j = i + 2;
    while (
      j < tokens.length &&
      !(tokens[j]?.kind === "symbol" && tokens[j]?.text === "{")
    ) {
      if (tokens[j]?.kind === "symbol" && tokens[j]?.text === ";") break;
      j += 1;
    }
    if (tokens[j]?.kind !== "symbol" || tokens[j]?.text !== "{")
      return extFail(
        "unparseable-expression",
        `Rust enum ${fullName} missing body`
      );
    let depth = 0;
    let close = -1;
    for (let k = j; k < tokens.length; k += 1) {
      const cur = tokens[k];
      if (cur === undefined) break;
      if (cur.kind === "symbol" && cur.text === "{") depth += 1;
      else if (cur.kind === "symbol" && cur.text === "}") {
        depth -= 1;
        if (depth === 0) {
          close = k;
          break;
        }
      }
    }
    if (close < 0)
      return extFail(
        "unparseable-expression",
        `Unterminated Rust enum ${fullName}`
      );
    matches.push({
      body: tokens.slice(j + 1, close),
      fullName,
      tokenIndex: i,
    });
    i = close;
  }

  if (matches.length === 0)
    return extFail("unresolved-symbol", `Rust enum not found: ${selector}`);
  if (matches.length > 1)
    return extFail(
      "ambiguous-definition",
      `Rust enum defined ${String(matches.length)} times: ${selector}`
    );
  if (matchHasCfg)
    return extFail(
      "unparseable-expression",
      `Rust enum ${selector} uses conditional compilation (cfg/cfg_attr)`
    );

  const firstMatch = matches[0];
  if (firstMatch === undefined)
    return extFail("unresolved-symbol", `Rust enum not found: ${selector}`);
  const body = firstMatch.body;
  const resolvedDeclId = `${firstMatch.fullName}@${String(firstMatch.tokenIndex)}`;
  const variants: Array<ParityEnumVariant> = [];
  const seen = new Set<string>();
  const seenDiscriminants = new Set<string>();
  let nextVal = 0n;
  let i = 0;
  while (i < body.length) {
    const afterAttr = skipRustAttr(body, i);
    if (afterAttr !== i) {
      if (isRustCfgAttr(body, i, afterAttr))
        return extFail(
          "unparseable-expression",
          `Rust enum ${selector} contains conditional compilation attribute (cfg/cfg_attr)`
        );
      i = afterAttr;
      continue;
    }
    const nameTok = body[i];
    if (nameTok === undefined) break;
    if (nameTok.kind !== "ident")
      return extFail(
        "unparseable-expression",
        `Expected Rust enum variant identifier, got ${nameTok.text}`
      );
    const vName = nameTok.text;
    if (FORBIDDEN_KEYS.has(vName))
      return extFail(
        "unparseable-expression",
        `Forbidden enum variant name: ${vName}`
      );
    if (!S.is(ConfigParityIdent)(vName))
      return extFail(
        "unparseable-expression",
        `Invalid Rust enum variant name: ${nameTok.text}`
      );
    if (seen.has(vName))
      return extFail(
        "ambiguous-definition",
        `Duplicate Rust enum variant: ${vName}`
      );
    seen.add(vName);
    i += 1;
    let val = nextVal;
    const nextTok = body[i];
    if (
      nextTok?.kind === "symbol" &&
      (nextTok.text === "(" || nextTok.text === "{")
    )
      return extFail(
        "unparseable-expression",
        `Rust enum variant ${vName} carries payload data and has no pure discriminant`
      );
    if (nextTok?.kind === "symbol" && nextTok.text === "=") {
      i += 1;
      const exprStart = i;
      while (
        i < body.length &&
        !(body[i]?.kind === "symbol" && body[i]?.text === ",")
      )
        i += 1;
      const valRes = parseRustValue(body.slice(exprStart, i));
      if (Result.isFailure(valRes)) return Result.fail(valRes.failure);
      if (valRes.success.kind !== "int")
        return extFail(
          "unparseable-expression",
          `Rust enum discriminant for ${vName} must be an integer`
        );
      val = BigInt(valRes.success.value);
    }
    const valStr = formatBigInt(val);
    if (seenDiscriminants.has(valStr))
      return extFail(
        "ambiguous-definition",
        `Duplicate Rust enum discriminant ${valStr} on variant ${vName}`
      );
    seenDiscriminants.add(valStr);
    variants.push({ name: vName, value: { kind: "int", value: valStr } });
    nextVal = val + 1n;
    if (i < body.length) {
      if (body[i]?.kind !== "symbol" || body[i]?.text !== ",")
        return extFail(
          "unparseable-expression",
          `Expected ',' after Rust enum variant ${vName}`
        );
      i += 1;
    }
  }
  if (!Arr.isReadonlyArrayNonEmpty(variants))
    return extFail(
      "unparseable-expression",
      `Rust enum ${selector} has no variants`
    );
  if (variants.length > MAX_CONFIG_PARITY_ENUM_VARIANTS)
    return extFail(
      "unparseable-expression",
      `Rust enum ${selector} exceeds variant limit`
    );
  return Result.succeed({
    value: canonicalParityValue({ kind: "enum", variants }),
    resolvedDeclId,
  });
};

const TS_PARSER_OPTIONS: ParserOptions = {
  sourceType: "module",
  plugins: ["typescript", "jsx"] as Array<ParserPlugin>,
  allowReturnOutsideFunction: false,
  errorRecovery: false,
};

type AstVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | RegExp
  | ReadonlyArray<AstVal>
  | { readonly [key: string]: AstVal };
type AstNode = Record<string, AstVal>;

const isRecordNode = (v: unknown): v is AstNode =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const patternBindsIdentifier = (pattern: unknown, target: string): boolean => {
  if (!isRecordNode(pattern)) return false;
  const t = pattern["type"];
  if (t === "Identifier") return pattern["name"] === target;
  if (t === "AssignmentPattern")
    return patternBindsIdentifier(pattern["left"], target);
  if (t === "RestElement")
    return patternBindsIdentifier(pattern["argument"], target);
  if (t === "ArrayPattern" && Arr.isArray(pattern["elements"])) {
    for (const el of pattern["elements"]) {
      if (patternBindsIdentifier(el, target)) return true;
    }
    return false;
  }
  if (t === "ObjectPattern" && Arr.isArray(pattern["properties"])) {
    for (const prop of pattern["properties"]) {
      if (!isRecordNode(prop)) continue;
      if (prop["type"] === "RestElement") {
        if (patternBindsIdentifier(prop["argument"], target)) return true;
      } else if (prop["type"] === "ObjectProperty") {
        if (patternBindsIdentifier(prop["value"], target)) return true;
      }
    }
    return false;
  }
  return false;
};

const hasTopLevelObjectBinding = (body: ReadonlyArray<unknown>): boolean => {
  const checkDecl = (decl: unknown, atRoot: boolean): boolean => {
    if (!isRecordNode(decl)) return false;
    const t = decl["type"];
    if (t === "VariableDeclaration" && Arr.isArray(decl["declarations"])) {
      if (!atRoot && decl["kind"] !== "var") return false;
      for (const d of decl["declarations"]) {
        if (isRecordNode(d) && patternBindsIdentifier(d["id"], "Object"))
          return true;
      }
      return false;
    }
    if (
      t === "FunctionDeclaration" &&
      isRecordNode(decl["id"]) &&
      decl["id"]["type"] === "Identifier" &&
      decl["id"]["name"] === "Object"
    )
      return true;
    if (!atRoot) return false;
    if (
      (t === "ClassDeclaration" ||
        t === "TSEnumDeclaration" ||
        t === "TSModuleDeclaration" ||
        t === "TSImportEqualsDeclaration") &&
      isRecordNode(decl["id"]) &&
      decl["id"]["type"] === "Identifier" &&
      decl["id"]["name"] === "Object"
    )
      return true;
    return false;
  };
  const stack: Array<{ readonly node: unknown; readonly atRoot: boolean }> = [];
  for (const stmt of body) {
    stack.push({ node: stmt, atRoot: true });
  }
  let visited = 0;
  while (stack.length > 0) {
    const item = stack.pop();
    if (item === undefined || !isRecordNode(item.node)) continue;
    visited += 1;
    if (visited > MAX_FORBIDDEN_KEY_SCAN_NODES) return true;
    const stmt = item.node;
    const t = stmt["type"];
    if (item.atRoot) {
      if (t === "ImportDeclaration" && Arr.isArray(stmt["specifiers"])) {
        for (const spec of stmt["specifiers"]) {
          if (
            isRecordNode(spec) &&
            isRecordNode(spec["local"]) &&
            spec["local"]["type"] === "Identifier" &&
            spec["local"]["name"] === "Object"
          )
            return true;
        }
        continue;
      }
      if (t === "ExportNamedDeclaration" || t === "ExportDefaultDeclaration") {
        if (checkDecl(stmt["declaration"], true)) return true;
        continue;
      }
    }
    if (checkDecl(stmt, item.atRoot)) return true;
    if (t === "BlockStatement" && Arr.isArray(stmt["body"])) {
      for (const child of stmt["body"]) {
        stack.push({ node: child, atRoot: false });
      }
      continue;
    }
    if (t === "IfStatement") {
      stack.push({ node: stmt["consequent"], atRoot: false });
      stack.push({ node: stmt["alternate"], atRoot: false });
      continue;
    }
    if (t === "LabeledStatement" || t === "WithStatement") {
      stack.push({ node: stmt["body"], atRoot: false });
      continue;
    }
    if (t === "WhileStatement" || t === "DoWhileStatement") {
      stack.push({ node: stmt["body"], atRoot: false });
      continue;
    }
    if (t === "ForStatement") {
      stack.push({ node: stmt["init"], atRoot: false });
      stack.push({ node: stmt["body"], atRoot: false });
      continue;
    }
    if (t === "ForInStatement" || t === "ForOfStatement") {
      stack.push({ node: stmt["left"], atRoot: false });
      stack.push({ node: stmt["body"], atRoot: false });
      continue;
    }
    if (t === "SwitchStatement" && Arr.isArray(stmt["cases"])) {
      for (const sc of stmt["cases"]) {
        if (isRecordNode(sc) && Arr.isArray(sc["consequent"])) {
          for (const child of sc["consequent"]) {
            stack.push({ node: child, atRoot: false });
          }
        }
      }
      continue;
    }
    if (t === "TryStatement") {
      stack.push({ node: stmt["block"], atRoot: false });
      if (isRecordNode(stmt["handler"])) {
        stack.push({ node: stmt["handler"]["body"], atRoot: false });
      }
      stack.push({ node: stmt["finalizer"], atRoot: false });
      continue;
    }
  }
  return false;
};

const isObjectFreezeCall = (node: AstNode): boolean =>
  node["type"] === "CallExpression" &&
  isRecordNode(node["callee"]) &&
  node["callee"]["type"] === "MemberExpression" &&
  node["callee"]["computed"] === false &&
  isRecordNode(node["callee"]["object"]) &&
  node["callee"]["object"]["type"] === "Identifier" &&
  node["callee"]["object"]["name"] === "Object" &&
  isRecordNode(node["callee"]["property"]) &&
  node["callee"]["property"]["type"] === "Identifier" &&
  node["callee"]["property"]["name"] === "freeze" &&
  Arr.isArray(node["arguments"]) &&
  node["arguments"].length === 1;

const isDeeplyFrozenTsTableExpr = (
  node: unknown,
  allowObjectFreeze: boolean
): boolean => {
  if (!allowObjectFreeze) return false;
  let cur = node;
  let guard = 0;
  while (isRecordNode(cur)) {
    guard += 1;
    if (guard > 32) return false;
    const t = cur["type"];
    if (t === "ParenthesizedExpression" || t === "TSSatisfiesExpression") {
      cur = cur["expression"];
      continue;
    }
    if (t === "TSAsExpression") {
      const ta = cur["typeAnnotation"];
      if (
        isRecordNode(ta) &&
        ta["type"] === "TSTypeReference" &&
        isRecordNode(ta["typeName"]) &&
        ta["typeName"]["type"] === "Identifier" &&
        ta["typeName"]["name"] === "const"
      ) {
        cur = cur["expression"];
        continue;
      }
      return false;
    }
    if (isObjectFreezeCall(cur)) return true;
    break;
  }
  return false;
};

const TS_AST_SKIP_KEYS: ReadonlySet<string> = new Set([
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
  "implements",
  "typeArguments",
]);

const TS_TYPE_ONLY_NODE_TYPES: ReadonlySet<string> = new Set([
  "TSTypeAliasDeclaration",
  "TSInterfaceDeclaration",
  "TSTypeParameterDeclaration",
  "TSTypeParameterInstantiation",
  "TSTypeReference",
  "TSTypeQuery",
  "TSTypeAnnotation",
  "TSTypeLiteral",
  "TSFunctionType",
  "TSConstructorType",
  "TSPropertySignature",
  "TSMethodSignature",
  "TSIndexSignature",
  "ImportSpecifier",
  "ExportSpecifier",
  "ImportDefaultSpecifier",
  "ImportNamespaceSpecifier",
]);

const getStaticMemberPropertyName = (node: AstNode): string | undefined => {
  const prop = node["property"];
  if (!isRecordNode(prop)) return undefined;
  if (node["computed"] !== true) {
    return prop["type"] === "Identifier" && typeof prop["name"] === "string"
      ? prop["name"]
      : undefined;
  }
  if (prop["type"] === "StringLiteral" && typeof prop["value"] === "string")
    return prop["value"];
  if (
    prop["type"] === "TemplateLiteral" &&
    Arr.isArray(prop["expressions"]) &&
    prop["expressions"].length === 0 &&
    Arr.isArray(prop["quasis"]) &&
    prop["quasis"].length === 1 &&
    isRecordNode(prop["quasis"][0]) &&
    isRecordNode(prop["quasis"][0]["value"]) &&
    typeof prop["quasis"][0]["value"]["cooked"] === "string"
  )
    return prop["quasis"][0]["value"]["cooked"];
  return undefined;
};

const unwrapDynamicCallee = (node: unknown): unknown => {
  let cur = node;
  let guard = 0;
  while (isRecordNode(cur)) {
    guard += 1;
    if (guard > 32) return cur;
    const t = cur["type"];
    if (
      t === "ParenthesizedExpression" ||
      t === "TSAsExpression" ||
      t === "TSSatisfiesExpression" ||
      t === "TSNonNullExpression"
    ) {
      cur = cur["expression"];
      continue;
    }
    if (
      t === "SequenceExpression" &&
      Arr.isArray(cur["expressions"]) &&
      cur["expressions"].length > 0
    ) {
      cur = cur["expressions"][cur["expressions"].length - 1];
      continue;
    }
    break;
  }
  return cur;
};

const hasDynamicEvaluation = (program: AstNode): boolean => {
  const stack: Array<unknown> = [program];
  let visited = 0;
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!isRecordNode(cur)) continue;
    visited += 1;
    if (visited > MAX_FORBIDDEN_KEY_SCAN_NODES) return true;
    const t = cur["type"];
    if (typeof t === "string" && TS_TYPE_ONLY_NODE_TYPES.has(t)) continue;
    if (t === "WithStatement") return true;
    if (
      t === "Identifier" &&
      (cur["name"] === "eval" || cur["name"] === "Function")
    )
      return true;
    if (t === "MemberExpression" || t === "OptionalMemberExpression") {
      const propName = getStaticMemberPropertyName(cur);
      if (propName === "eval" || propName === "Function") return true;
    }
    if (
      t === "CallExpression" ||
      t === "OptionalCallExpression" ||
      t === "NewExpression"
    ) {
      const callee = unwrapDynamicCallee(cur["callee"]);
      if (isRecordNode(callee)) {
        const ct = callee["type"];
        if (
          ct === "Identifier" &&
          (callee["name"] === "eval" || callee["name"] === "Function")
        )
          return true;
        if (ct === "MemberExpression" || ct === "OptionalMemberExpression") {
          const propName = getStaticMemberPropertyName(callee);
          if (propName === "eval" || propName === "Function") return true;
        }
      }
    }
    for (const key of Rec.keys(cur)) {
      if (TS_AST_SKIP_KEYS.has(key)) continue;
      if (
        (t === "ObjectProperty" ||
          t === "ObjectMethod" ||
          t === "ClassProperty" ||
          t === "ClassMethod") &&
        key === "key" &&
        cur["computed"] !== true
      )
        continue;
      if (
        (t === "MemberExpression" || t === "OptionalMemberExpression") &&
        key === "property" &&
        cur["computed"] !== true
      )
        continue;
      if (
        (t === "LabeledStatement" ||
          t === "BreakStatement" ||
          t === "ContinueStatement") &&
        key === "label"
      )
        continue;
      const val = cur[key];
      if (Arr.isArray(val)) {
        for (const item of val) stack.push(item);
      } else if (isRecordNode(val)) {
        stack.push(val);
      }
    }
  }
  return false;
};

const hasUnsafeIdentifierReference = (
  program: AstNode,
  targetName: string,
  declarationNode: AstNode
): boolean => {
  const stack: Array<unknown> = [program];
  let visited = 0;
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!isRecordNode(cur)) continue;
    if (cur === declarationNode) continue;
    visited += 1;
    if (visited > MAX_FORBIDDEN_KEY_SCAN_NODES) return true;
    const t = cur["type"];
    if (
      t === "TSTypeAliasDeclaration" ||
      t === "TSInterfaceDeclaration" ||
      t === "TSTypeParameterDeclaration" ||
      t === "TSTypeParameterInstantiation" ||
      t === "ImportSpecifier" ||
      t === "ExportSpecifier" ||
      t === "ImportDefaultSpecifier" ||
      t === "ImportNamespaceSpecifier"
    )
      continue;
    if (t === "Identifier" && cur["name"] === targetName) return true;
    for (const key of Rec.keys(cur)) {
      if (TS_AST_SKIP_KEYS.has(key)) continue;
      if (
        (t === "ObjectProperty" ||
          t === "ObjectMethod" ||
          t === "ClassProperty" ||
          t === "ClassMethod") &&
        key === "key" &&
        cur["computed"] !== true
      )
        continue;
      if (
        (t === "MemberExpression" || t === "OptionalMemberExpression") &&
        key === "property" &&
        cur["computed"] !== true
      )
        continue;
      if (
        (t === "LabeledStatement" ||
          t === "BreakStatement" ||
          t === "ContinueStatement") &&
        key === "label"
      )
        continue;
      const val = cur[key];
      if (Arr.isArray(val)) {
        for (const item of val) stack.push(item);
      } else if (isRecordNode(val)) {
        stack.push(val);
      }
    }
  }
  return false;
};

const unwrapTsExpr = (
  node: unknown,
  allowObjectFreeze: boolean
): Result.Result<unknown, ExtractionError> => {
  let cur = node;
  let guard = 0;
  while (isRecordNode(cur)) {
    guard += 1;
    if (guard > 32)
      return extFail("unparseable-expression", "Excessive expression nesting");
    const t = cur["type"];
    if (t === "ParenthesizedExpression" || t === "TSSatisfiesExpression") {
      cur = cur["expression"];
      continue;
    }
    if (t === "TSAsExpression") {
      const ta = cur["typeAnnotation"];
      if (
        isRecordNode(ta) &&
        ta["type"] === "TSTypeReference" &&
        isRecordNode(ta["typeName"]) &&
        ta["typeName"]["type"] === "Identifier" &&
        ta["typeName"]["name"] === "const"
      ) {
        cur = cur["expression"];
        continue;
      }
      return extFail(
        "unparseable-expression",
        "Unsafe TypeScript type assertion in parity constant"
      );
    }
    if (allowObjectFreeze && isObjectFreezeCall(cur)) {
      const args = cur["arguments"];
      if (Arr.isArray(args)) cur = args[0];
      continue;
    }
    break;
  }
  return Result.succeed(cur);
};

const parseTsNumericNode = (
  node: AstNode,
  signPrefix: string
): Result.Result<ParityScalarValue, ExtractionError> => {
  const nodeType = node["type"];
  if (nodeType === "BigIntLiteral") {
    const extra = isRecordNode(node["extra"]) ? node["extra"] : undefined;
    let rawBig: string | undefined;
    if (typeof node["value"] === "bigint") {
      rawBig = node["value"].toString(10);
    } else if (typeof node["value"] === "string") {
      rawBig = node["value"];
    } else if (extra !== undefined && typeof extra["rawValue"] === "string") {
      rawBig = extra["rawValue"];
    } else if (extra !== undefined && typeof extra["raw"] === "string") {
      rawBig = Str.replace(/n$/u, "")(extra["raw"]);
    }
    if (rawBig === undefined)
      return extFail("unparseable-expression", "Invalid TS bigint literal");
    const parsed = parseExactIntValue(`${signPrefix}${rawBig}`);
    if (Result.isFailure(parsed))
      return extFail("unparseable-expression", parsed.failure);
    return Result.succeed(parsed.success);
  }
  if (nodeType === "NumericLiteral") {
    const extra = isRecordNode(node["extra"]) ? node["extra"] : undefined;
    let raw: string | undefined;
    if (extra !== undefined && typeof extra["raw"] === "string") {
      raw = extra["raw"];
    } else if (typeof node["value"] === "number") {
      raw = String(node["value"]);
    }
    if (raw === undefined)
      return extFail("unparseable-expression", "Invalid TS numeric literal");
    const combined = `${signPrefix}${raw}`;
    const num = node["value"];
    let signedNum = Number.NaN;
    if (typeof num === "number") {
      signedNum = signPrefix === "-" ? -num : num;
    }
    if (isDecimalLike(raw)) {
      const parsed = parseExactDecimalValue(combined);
      if (Result.isFailure(parsed))
        return extFail("unparseable-expression", parsed.failure);
      const checked = validateExactFloatDecimal(parsed.success.value);
      if (Result.isFailure(checked))
        return extFail("unparseable-expression", checked.failure);
      if (!Number.isFinite(signedNum))
        return extFail(
          "unparseable-expression",
          `TS numeric literal ${raw} is not a finite IEEE-754 number`
        );
      if (sEnds(parsed.success.value, ".0")) {
        const exactBig = BigInt(
          sSlice(parsed.success.value, 0, parsed.success.value.length - 2)
        );
        if (!Number.isSafeInteger(signedNum) || BigInt(signedNum) !== exactBig)
          return extFail(
            "unparseable-expression",
            `TS numeric literal ${raw} loses precision without BigInt 'n' suffix`
          );
      } else {
        const rt = parseExactDecimalValue(String(signedNum));
        if (Result.isFailure(rt) || rt.success.value !== parsed.success.value)
          return extFail(
            "unparseable-expression",
            `TS numeric literal ${raw} does not round-trip exactly in IEEE-754`
          );
      }
      return Result.succeed(parsed.success);
    }
    const parsedInt = parseExactIntBigInt(combined, false);
    if (Result.isFailure(parsedInt))
      return extFail("unparseable-expression", parsedInt.failure);
    if (
      !Number.isSafeInteger(signedNum) ||
      BigInt(signedNum) !== parsedInt.success
    )
      return extFail(
        "unparseable-expression",
        `TS numeric literal ${raw} loses precision without BigInt 'n' suffix`
      );
    return Result.succeed({
      kind: "int",
      value: formatBigInt(parsedInt.success),
    });
  }
  return extFail("unparseable-expression", "Expected TS numeric literal");
};

const parseTsScalar = (
  rawNode: unknown,
  allowObjectFreeze: boolean
): Result.Result<ParityScalarValue, ExtractionError> => {
  const unwrapped = unwrapTsExpr(rawNode, allowObjectFreeze);
  if (Result.isFailure(unwrapped)) return Result.fail(unwrapped.failure);
  const node = unwrapped.success;
  if (!isRecordNode(node))
    return extFail("unparseable-expression", "Invalid TS AST node");
  const t = node["type"];
  if (t === "BooleanLiteral" && typeof node["value"] === "boolean")
    return Result.succeed({ kind: "bool", value: node["value"] });
  if (t === "StringLiteral" && typeof node["value"] === "string") {
    const checked = validateDecodedString(node["value"]);
    if (Result.isFailure(checked))
      return extFail("unparseable-expression", checked.failure);
    return Result.succeed({ kind: "string", value: checked.success });
  }
  if (t === "TemplateLiteral") {
    const exprs = node["expressions"];
    const quasis = node["quasis"];
    if (
      Arr.isArray(exprs) &&
      exprs.length === 0 &&
      Arr.isArray(quasis) &&
      quasis.length === 1 &&
      isRecordNode(quasis[0]) &&
      isRecordNode(quasis[0]["value"]) &&
      typeof quasis[0]["value"]["cooked"] === "string"
    ) {
      const checked = validateDecodedString(quasis[0]["value"]["cooked"]);
      if (Result.isFailure(checked))
        return extFail("unparseable-expression", checked.failure);
      return Result.succeed({ kind: "string", value: checked.success });
    }
    return extFail(
      "unparseable-expression",
      "Interpolated template literal is not a constant"
    );
  }
  if (t === "NumericLiteral" || t === "BigIntLiteral")
    return parseTsNumericNode(node, "");
  if (
    t === "UnaryExpression" &&
    (node["operator"] === "-" || node["operator"] === "+") &&
    node["prefix"] === true
  ) {
    const argRes = unwrapTsExpr(node["argument"], allowObjectFreeze);
    if (Result.isFailure(argRes)) return Result.fail(argRes.failure);
    const arg = argRes.success;
    if (
      isRecordNode(arg) &&
      (arg["type"] === "NumericLiteral" || arg["type"] === "BigIntLiteral")
    ) {
      if (arg["type"] === "BigIntLiteral" && node["operator"] === "+")
        return extFail(
          "unparseable-expression",
          "Unary '+' is invalid on TypeScript BigInt literals"
        );
      return parseTsNumericNode(arg, node["operator"] === "-" ? "-" : "+");
    }
    return extFail(
      "unparseable-expression",
      "Unary operator on non-literal TS expression"
    );
  }
  const typeText = typeof t === "string" ? t : typeof t;
  return extFail(
    "unparseable-expression",
    `Unsupported TS constant expression type: ${typeText}`
  );
};

const parseTsValue = (
  rawNode: unknown,
  ordered: boolean,
  allowObjectFreeze: boolean
): Result.Result<ParityValue, ExtractionError> => {
  const unwrapped = unwrapTsExpr(rawNode, allowObjectFreeze);
  if (Result.isFailure(unwrapped)) return Result.fail(unwrapped.failure);
  const node = unwrapped.success;
  if (!isRecordNode(node))
    return extFail("unparseable-expression", "Invalid TS AST node");
  if (node["type"] === "ObjectExpression") {
    const props = node["properties"];
    if (!Arr.isArray(props))
      return extFail("unparseable-expression", "Invalid TS object literal");
    const entries: Array<ParityTableEntry> = [];
    const seen = new Set<string>();
    for (const prop of props) {
      if (!isRecordNode(prop) || prop["type"] !== "ObjectProperty")
        return extFail(
          "unparseable-expression",
          "TS table object must only contain plain properties"
        );
      if (prop["computed"] === true)
        return extFail(
          "unparseable-expression",
          "TS table object cannot contain computed keys"
        );
      const keyNode = prop["key"];
      let key: string | undefined;
      if (isRecordNode(keyNode)) {
        if (
          keyNode["type"] === "Identifier" &&
          typeof keyNode["name"] === "string"
        )
          key = keyNode["name"];
        else if (
          keyNode["type"] === "StringLiteral" &&
          typeof keyNode["value"] === "string"
        )
          key = keyNode["value"];
      }
      if (
        key === undefined ||
        !isNonBlankWellFormed(key) ||
        Str.trim(key) !== key ||
        key.length > MAX_CONFIG_PARITY_SYMBOL_LENGTH ||
        FORBIDDEN_KEYS.has(key)
      )
        return extFail(
          "unparseable-expression",
          `Invalid TS table key: ${String(key)}`
        );
      if (seen.has(key))
        return extFail(
          "ambiguous-definition",
          `Duplicate TS table key: ${key}`
        );
      seen.add(key);
      const valRes = parseTsScalar(prop["value"], allowObjectFreeze);
      if (Result.isFailure(valRes)) return valRes;
      entries.push({ key, value: valRes.success });
    }
    if (entries.length > MAX_CONFIG_PARITY_TABLE_ENTRIES)
      return extFail("unparseable-expression", "TS table exceeds entry limit");
    return Result.succeed(
      canonicalParityValue({ kind: "table", entries }, ordered)
    );
  }
  return parseTsScalar(node, allowObjectFreeze);
};

const TS_MIN_SAFE_BIGINT = -9007199254740991n;
const TS_MAX_SAFE_BIGINT = 9007199254740991n;

const parseTsEnumNode = (
  enumNode: AstNode,
  selector: string,
  allowObjectFreeze: boolean
): Result.Result<ParityValue, ExtractionError> => {
  const members = isRecordNode(enumNode["body"])
    ? enumNode["body"]["members"]
    : enumNode["members"];
  if (!Arr.isArray(members) || members.length === 0)
    return extFail(
      "unparseable-expression",
      `TS enum ${selector} has no members`
    );
  const variants: Array<ParityEnumVariant> = [];
  const seen = new Set<string>();
  let nextVal: bigint | null = 0n;
  for (const member of members) {
    if (!isRecordNode(member))
      return extFail(
        "unparseable-expression",
        `Malformed TS enum member in ${selector}`
      );
    const idNode = member["id"];
    let name: string | undefined;
    if (isRecordNode(idNode)) {
      if (idNode["type"] === "Identifier" && typeof idNode["name"] === "string")
        name = idNode["name"];
      else if (
        idNode["type"] === "StringLiteral" &&
        typeof idNode["value"] === "string"
      )
        name = idNode["value"];
    }
    if (name === undefined || !S.is(ConfigParityIdent)(name))
      return extFail(
        "unparseable-expression",
        `Invalid TS enum member name in ${selector}`
      );
    if (seen.has(name))
      return extFail(
        "ambiguous-definition",
        `Duplicate TS enum member: ${name}`
      );
    seen.add(name);
    const init = member["initializer"];
    if (init !== null && init !== undefined) {
      const valRes = parseTsScalar(init, allowObjectFreeze);
      if (Result.isFailure(valRes)) return valRes;
      if (valRes.success.kind === "int") {
        const val = BigInt(valRes.success.value);
        if (val < TS_MIN_SAFE_BIGINT || val > TS_MAX_SAFE_BIGINT)
          return extFail(
            "unparseable-expression",
            `TS enum member ${name} value ${formatBigInt(val)} exceeds safe integer range`
          );
        variants.push({
          name,
          value: { kind: "int", value: formatBigInt(val) },
        });
        nextVal = val + 1n;
      } else if (valRes.success.kind === "string") {
        variants.push({
          name,
          value: { kind: "string", value: valRes.success.value },
        });
        nextVal = null;
      } else {
        return extFail(
          "unparseable-expression",
          `TS enum member ${name} must have an integer or string value`
        );
      }
    } else {
      if (nextVal === null)
        return extFail(
          "unparseable-expression",
          `TS enum member ${name} requires an initializer after a string member`
        );
      if (nextVal < TS_MIN_SAFE_BIGINT || nextVal > TS_MAX_SAFE_BIGINT)
        return extFail(
          "unparseable-expression",
          `TS enum member ${name} implicit value ${formatBigInt(nextVal)} exceeds safe integer range`
        );
      variants.push({
        name,
        value: { kind: "int", value: formatBigInt(nextVal) },
      });
      nextVal += 1n;
    }
  }
  if (!Arr.isReadonlyArrayNonEmpty(variants))
    return extFail(
      "unparseable-expression",
      `TS enum ${selector} has no members`
    );
  if (variants.length > MAX_CONFIG_PARITY_ENUM_VARIANTS)
    return extFail(
      "unparseable-expression",
      `TS enum ${selector} exceeds variant limit`
    );
  return Result.succeed(canonicalParityValue({ kind: "enum", variants }));
};

const nodeStartOffset = (node: AstNode): string =>
  typeof node["start"] === "number" ? String(node["start"]) : "0";

const wireFailure = (reason: string) =>
  extFail("unparseable-expression", reason);

const stringEnum = (
  resolvedDeclId: string,
  named: boolean,
  members: ReadonlyArray<readonly [string | undefined, string | undefined]>
): Result.Result<ExtractedBinding, ExtractionError> => {
  const variants: Array<ParityEnumVariant> = [];
  const names = new Set<string>();
  const values = new Set<string>();
  for (const [key, value] of members) {
    const name = named ? key : value;
    if (!S.is(ConfigParityIdent)(name) || !S.is(ConfigParityIdent)(value))
      return wireFailure(
        `Expected a bounded literal string at index ${String(variants.length)}`
      );
    if (names.has(name) || values.has(value))
      return wireFailure(
        `Duplicate wire enum name or value at index ${String(variants.length)}`
      );
    names.add(name);
    values.add(value);
    variants.push({ name, value: { kind: "string", value } });
  }
  if (
    !Arr.isReadonlyArrayNonEmpty(variants) ||
    variants.length > MAX_CONFIG_PARITY_ENUM_VARIANTS
  )
    return wireFailure("Invalid wire enum size");
  return Result.succeed({
    resolvedDeclId,
    named,
    value: { kind: "enum", variants },
  });
};

const isWireConst = (ta: unknown) =>
  isRecordNode(ta) &&
  ta["type"] === "TSTypeReference" &&
  ta["typeArguments"] === undefined &&
  isRecordNode(ta["typeName"]) &&
  ta["typeName"]["type"] === "Identifier" &&
  ta["typeName"]["name"] === "const";

const tsWireEnum = (
  program: ReturnType<typeof parse>["program"],
  selector: string
): Result.Result<ExtractedBinding, ExtractionError> => {
  const [head, next, tail] = program.body;
  const alias =
    tail?.type === "ExportNamedDeclaration" ? tail.declaration : undefined;
  const query =
    alias?.type === "TSTypeAliasDeclaration" &&
    !alias.declare &&
    !alias.typeParameters &&
    alias.id.name === selector
      ? alias.typeAnnotation
      : undefined;
  const companion =
    head?.type === "ImportDeclaration" &&
    program.body.length === 3 &&
    query?.type === "TSTypeQuery" &&
    !query.typeArguments &&
    query.exprName.type === "TSQualifiedName" &&
    query.exprName.left.type === "Identifier" &&
    query.exprName.left.name === selector &&
    query.exprName.right.name === "Type";
  const imported = head?.type === "ImportDeclaration" ? head : undefined;
  const statement = imported === undefined ? head : next;
  if (
    (program.body.length !== (imported === undefined ? 1 : 2) && !companion) ||
    statement?.type !== "ExportNamedDeclaration" ||
    Arr.some(program.directives, (d) => d.value.value !== "use strict")
  )
    return wireFailure(
      "Expected one direct wire enum export and no other statements"
    );
  const decl = statement.declaration;
  if (decl === null || decl === undefined)
    return wireFailure("Re-exported wire enum");
  if ("declare" in decl && decl.declare)
    return wireFailure("Ambient wire enum");
  const offset = String(decl.start);
  if (
    imported === undefined &&
    decl.type === "TSEnumDeclaration" &&
    decl.id.name === selector &&
    !decl.const
  ) {
    return stringEnum(
      offset,
      true,
      Arr.map(
        decl.body.members,
        (member) =>
          [
            member.id.type === "Identifier" ? member.id.name : member.id.value,
            member.initializer?.type === "StringLiteral"
              ? member.initializer.value
              : undefined,
          ] as const
      )
    );
  }
  if (
    imported === undefined &&
    decl.type === "TSTypeAliasDeclaration" &&
    decl.id.name === selector &&
    !decl.typeParameters
  ) {
    const type = decl.typeAnnotation;
    return stringEnum(
      offset,
      false,
      Arr.map(
        type.type === "TSUnionType" ? type.types : [type],
        (part) =>
          [
            undefined,
            part.type === "TSLiteralType" &&
            part.literal.type === "StringLiteral"
              ? part.literal.value
              : undefined,
          ] as const
      )
    );
  }
  if (
    decl.type !== "VariableDeclaration" ||
    decl.kind !== "const" ||
    decl.declarations.length !== 1
  )
    return wireFailure("Expected a string enum, literal union or single const");
  const binding = decl.declarations[0];
  if (
    binding?.id.type !== "Identifier" ||
    binding.id.name !== selector ||
    binding.id.typeAnnotation
  )
    return wireFailure("Expected an unannotated wire enum binding");
  const call = binding.init;
  if (
    imported === undefined &&
    call?.type === "TSAsExpression" &&
    isWireConst(call.typeAnnotation) &&
    call.expression.type === "ObjectExpression"
  ) {
    return stringEnum(
      offset,
      true,
      Arr.map(call.expression.properties, (prop) => {
        if (
          prop.type !== "ObjectProperty" ||
          prop.computed ||
          prop.value.type !== "StringLiteral"
        )
          return [undefined, undefined] as const;
        const key = prop.key;
        if (key.type === "Identifier")
          return [key.name, prop.value.value] as const;
        return [
          key.type === "StringLiteral" ? key.value : undefined,
          prop.value.value,
        ] as const;
      })
    );
  }
  const spec = imported?.specifiers[0];
  if (
    imported?.source.value !== "effect/Schema" ||
    imported.importKind !== "value" ||
    imported.specifiers.length !== 1 ||
    spec?.type !== "ImportNamespaceSpecifier" ||
    ("importKind" in spec && spec.importKind !== "value") ||
    (imported.attributes?.length ?? 0) !== 0
  )
    return wireFailure("Expected an effect/Schema namespace value import");
  if (
    call?.type !== "CallExpression" ||
    call.typeArguments ||
    call.callee.type !== "MemberExpression" ||
    call.callee.computed ||
    call.callee.object.type !== "Identifier" ||
    call.callee.object.name !== spec.local.name ||
    call.callee.property.type !== "Identifier" ||
    call.arguments.length !== 1
  )
    return wireFailure("Expected a direct one-argument Effect literal schema");
  const arg = call.arguments[0];
  const method = call.callee.property.name;
  if (method === "Literal" && arg?.type === "StringLiteral")
    return stringEnum(offset, false, [[undefined, arg.value]]);
  const array =
    arg?.type === "TSAsExpression" && isWireConst(arg.typeAnnotation)
      ? arg.expression
      : arg;
  if (method === "Literals" && array?.type === "ArrayExpression")
    return stringEnum(
      offset,
      false,
      Arr.map(
        array.elements,
        (item) =>
          [
            undefined,
            item?.type === "StringLiteral" ? item.value : undefined,
          ] as const
      )
    );
  return wireFailure("Expected Literal(string) or Literals([...])");
};

const extractTsExport = (
  source: string,
  selector: string,
  ordered: boolean,
  wireEnum: boolean
): Result.Result<ExtractedBinding, ExtractionError> => {
  if (
    !/^[A-Za-z_$][A-Za-z0-9_$]*$/u.test(selector) ||
    FORBIDDEN_KEYS.has(selector)
  )
    return extFail(
      "invalid-selector",
      `Invalid TS export selector: ${selector}`
    );
  let ast: unknown;
  try {
    const parsed = parse(source, TS_PARSER_OPTIONS);
    if (wireEnum) return tsWireEnum(parsed.program, selector);
    ast = parsed;
  } catch (err) {
    return extFail(
      "unparseable-expression",
      `Failed to parse TypeScript source: ${err instanceof Error ? err.message : String(err)}`
    );
  }
  if (!isRecordNode(ast) || !isRecordNode(ast["program"]))
    return extFail("unparseable-expression", "Invalid TypeScript AST");
  const errors = ast["errors"];
  if (Arr.isArray(errors) && errors.length > 0)
    return extFail(
      "unparseable-expression",
      "TypeScript source contains syntax errors"
    );
  const program = ast["program"];
  const body = program["body"];
  if (!Arr.isArray(body))
    return extFail("unparseable-expression", "Invalid TypeScript program body");
  const dynamicEval = hasDynamicEvaluation(program);
  const allowObjectFreeze = !hasTopLevelObjectBinding(body) && !dynamicEval;

  const hits: Array<() => Result.Result<ExtractedBinding, ExtractionError>> =
    [];
  for (const stmt of body) {
    if (!isRecordNode(stmt) || stmt["type"] !== "ExportNamedDeclaration")
      continue;
    const decl = stmt["declaration"];
    if (isRecordNode(decl)) {
      if (decl["type"] === "VariableDeclaration") {
        const decls = decl["declarations"];
        if (!Arr.isArray(decls)) continue;
        for (const d of decls) {
          if (
            !isRecordNode(d) ||
            !isRecordNode(d["id"]) ||
            d["id"]["type"] !== "Identifier" ||
            d["id"]["name"] !== selector
          )
            continue;
          if (decl["kind"] !== "const") {
            const declKind = decl["kind"];
            const kindText =
              typeof declKind === "string" ? declKind : typeof declKind;
            hits.push(() =>
              extFail(
                "unparseable-expression",
                `TS export ${selector} must be 'const', not '${kindText}'`
              )
            );
            continue;
          }
          if (decl["declare"] === true) {
            hits.push(() =>
              extFail(
                "unparseable-expression",
                `TS export ${selector} is ambient 'declare' with no value`
              )
            );
            continue;
          }
          const init = d["init"];
          const declaratorNode = d;
          const resolvedDeclId = `${selector}@${nodeStartOffset(declaratorNode)}`;
          hits.push(() => {
            const parsed = parseTsValue(init, ordered, allowObjectFreeze);
            if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
            if (
              parsed.success.kind === "table" &&
              !isDeeplyFrozenTsTableExpr(init, allowObjectFreeze) &&
              (dynamicEval ||
                hasUnsafeIdentifierReference(program, selector, declaratorNode))
            ) {
              return extFail(
                "unparseable-expression",
                `TS table export ${selector} is unfrozen and may be mutated or referenced outside its declaration`
              );
            }
            return Result.succeed({ value: parsed.success, resolvedDeclId });
          });
        }
      } else if (
        decl["type"] === "TSEnumDeclaration" &&
        isRecordNode(decl["id"]) &&
        decl["id"]["type"] === "Identifier" &&
        decl["id"]["name"] === selector
      ) {
        if (decl["declare"] === true) {
          hits.push(() =>
            extFail(
              "unparseable-expression",
              `TS enum ${selector} is ambient 'declare' with no value`
            )
          );
          continue;
        }
        const enumNode = decl;
        const resolvedDeclId = `${selector}@${nodeStartOffset(enumNode)}`;
        hits.push(() => {
          const parsed = parseTsEnumNode(enumNode, selector, allowObjectFreeze);
          if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
          if (
            enumNode["const"] !== true &&
            (dynamicEval ||
              hasUnsafeIdentifierReference(program, selector, enumNode))
          ) {
            return extFail(
              "unparseable-expression",
              `TS enum export ${selector} may be mutated or referenced outside its declaration`
            );
          }
          return Result.succeed({ value: parsed.success, resolvedDeclId });
        });
      }
      continue;
    }
    const specifiers = stmt["specifiers"];
    if (Arr.isArray(specifiers)) {
      for (const spec of specifiers) {
        if (!isRecordNode(spec) || spec["type"] !== "ExportSpecifier") continue;
        const exported = spec["exported"];
        let name: unknown;
        if (isRecordNode(exported) && exported["type"] === "Identifier") {
          name = exported["name"];
        } else if (
          isRecordNode(exported) &&
          exported["type"] === "StringLiteral"
        ) {
          name = exported["value"];
        }
        if (name === selector) {
          hits.push(() =>
            extFail(
              "unparseable-expression",
              `TS export ${selector} is a re-export or indirect export specifier`
            )
          );
        }
      }
    }
  }

  if (hits.length === 0)
    return extFail("unresolved-symbol", `TS export not found: ${selector}`);
  if (hits.length > 1)
    return extFail(
      "ambiguous-definition",
      `TS export defined ${String(hits.length)} times: ${selector}`
    );
  const firstHit = hits[0];
  if (firstHit === undefined)
    return extFail("unresolved-symbol", `TS export not found: ${selector}`);
  return firstHit();
};

type ExactJsonNode =
  | { readonly kind: "null" }
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "string"; readonly value: string }
  | { readonly kind: "int"; readonly value: string }
  | { readonly kind: "decimal"; readonly value: string }
  | { readonly kind: "array"; readonly items: ReadonlyArray<ExactJsonNode> }
  | {
      readonly kind: "object";
      readonly entries: ReadonlyArray<readonly [string, ExactJsonNode]>;
    };

const parseExactJsonDocument = (
  raw: string
): Result.Result<ExactJsonNode, ExtractionError> => {
  if (!raw.isWellFormed() || Str.includes("\0")(raw))
    return extFail(
      "unparseable-expression",
      "JSON source contains NUL or lone surrogate"
    );
  const len = raw.length;
  let pos = 0;
  const forbiddenKeysFound = new Set<string>();

  const skipWs = () => {
    while (pos < len && isWs(sCode(raw, pos))) pos += 1;
  };

  const parseString = (): Result.Result<string, ExtractionError> => {
    if (raw[pos] !== '"')
      return extFail("unparseable-expression", "Expected JSON string quote");
    pos += 1;
    let out = "";
    while (pos < len) {
      const code = sCode(raw, pos);
      if (code === 0x22) {
        pos += 1;
        if (!out.isWellFormed() || Str.includes("\0")(out))
          return extFail(
            "unparseable-expression",
            "JSON string contains NUL or ill-formed UTF-16"
          );
        return Result.succeed(out);
      }
      if (code < 0x20)
        return extFail(
          "unparseable-expression",
          "Unescaped control character in JSON"
        );
      if (code === 0x5c) {
        pos += 1;
        const esc = raw[pos];
        pos += 1;
        if (esc === '"' || esc === "\\" || esc === "/") out += esc;
        else if (esc === "b") out += "\b";
        else if (esc === "f") out += "\f";
        else if (esc === "n") out += "\n";
        else if (esc === "r") out += "\r";
        else if (esc === "t") out += "\t";
        else if (esc === "u") {
          const hex = sSlice(raw, pos, pos + 4);
          if (!/^[0-9a-fA-F]{4}$/u.test(hex))
            return extFail(
              "unparseable-expression",
              "Invalid \\u escape in JSON"
            );
          pos += 4;
          out += String.fromCharCode(Number.parseInt(hex, 16));
        } else {
          return extFail(
            "unparseable-expression",
            "Invalid escape in JSON string"
          );
        }
        continue;
      }
      out += raw[pos] ?? "";
      pos += 1;
    }
    return extFail("unparseable-expression", "Unterminated JSON string");
  };

  const parseNumber = (): Result.Result<ExactJsonNode, ExtractionError> => {
    const start = pos;
    if (raw[pos] === "-") pos += 1;
    if (pos >= len)
      return extFail("unparseable-expression", "Invalid JSON number");
    if (raw[pos] === "0") {
      pos += 1;
      if (pos < len && isAsciiDigit(sCode(raw, pos)))
        return extFail("unparseable-expression", "Leading zero in JSON number");
    } else if (isAsciiDigit(sCode(raw, pos))) {
      while (pos < len && isAsciiDigit(sCode(raw, pos))) pos += 1;
    } else {
      return extFail("unparseable-expression", "Invalid JSON number");
    }
    let isDecimal = false;
    if (raw[pos] === ".") {
      isDecimal = true;
      pos += 1;
      if (pos >= len || !isAsciiDigit(sCode(raw, pos)))
        return extFail(
          "unparseable-expression",
          "Invalid JSON decimal fraction"
        );
      while (pos < len && isAsciiDigit(sCode(raw, pos))) pos += 1;
    }
    if (raw[pos] === "e" || raw[pos] === "E") {
      isDecimal = true;
      pos += 1;
      if (raw[pos] === "+" || raw[pos] === "-") pos += 1;
      if (pos >= len || !isAsciiDigit(sCode(raw, pos)))
        return extFail(
          "unparseable-expression",
          "Invalid JSON number exponent"
        );
      while (pos < len && isAsciiDigit(sCode(raw, pos))) pos += 1;
    }
    const lexeme = sSlice(raw, start, pos);
    if (isDecimal) {
      const dec = parseExactDecimalValue(lexeme);
      if (Result.isFailure(dec))
        return extFail("unparseable-expression", dec.failure);
      return Result.succeed(dec.success);
    }
    const intRes = parseExactIntValue(lexeme);
    if (Result.isFailure(intRes))
      return extFail("unparseable-expression", intRes.failure);
    return Result.succeed(intRes.success);
  };

  const parseNode = (
    depth: number
  ): Result.Result<ExactJsonNode, ExtractionError> => {
    if (depth > MAX_CONFIG_PARITY_VALUE_DEPTH)
      return extFail("unparseable-expression", "JSON nesting depth exceeded");
    skipWs();
    if (pos >= len)
      return extFail("unparseable-expression", "Unexpected end of JSON");
    const ch = raw[pos];
    if (ch === "{") {
      pos += 1;
      skipWs();
      const entries: Array<readonly [string, ExactJsonNode]> = [];
      const seen = new Set<string>();
      if (raw[pos] === "}") {
        pos += 1;
        return Result.succeed({ kind: "object", entries });
      }
      while (pos < len) {
        skipWs();
        const keyRes = parseString();
        if (Result.isFailure(keyRes)) return Result.fail(keyRes.failure);
        const key = keyRes.success;
        const isForbidden = FORBIDDEN_KEYS.has(key);
        if (isForbidden) forbiddenKeysFound.add(key);
        if (seen.has(key))
          return extFail(
            "ambiguous-definition",
            `Duplicate key in JSON source: ${key}`
          );
        if (!isForbidden) seen.add(key);
        skipWs();
        if (raw[pos] !== ":")
          return extFail(
            "unparseable-expression",
            "Expected ':' in JSON object"
          );
        pos += 1;
        const valRes = parseNode(depth + 1);
        if (Result.isFailure(valRes)) return valRes;
        if (!isForbidden) entries.push([key, valRes.success]);
        skipWs();
        if (raw[pos] === ",") {
          pos += 1;
          continue;
        }
        if (raw[pos] === "}") {
          pos += 1;
          return Result.succeed({ kind: "object", entries });
        }
        return extFail(
          "unparseable-expression",
          "Expected ',' or '}' in JSON object"
        );
      }
      return extFail("unparseable-expression", "Unterminated JSON object");
    }
    if (ch === "[") {
      pos += 1;
      skipWs();
      const items: Array<ExactJsonNode> = [];
      if (raw[pos] === "]") {
        pos += 1;
        return Result.succeed({ kind: "array", items });
      }
      while (pos < len) {
        const valRes = parseNode(depth + 1);
        if (Result.isFailure(valRes)) return valRes;
        items.push(valRes.success);
        skipWs();
        if (raw[pos] === ",") {
          pos += 1;
          continue;
        }
        if (raw[pos] === "]") {
          pos += 1;
          return Result.succeed({ kind: "array", items });
        }
        return extFail(
          "unparseable-expression",
          "Expected ',' or ']' in JSON array"
        );
      }
      return extFail("unparseable-expression", "Unterminated JSON array");
    }
    if (ch === '"') {
      const strRes = parseString();
      if (Result.isFailure(strRes)) return Result.fail(strRes.failure);
      return Result.succeed({ kind: "string", value: strRes.success });
    }
    if (ch === "-" || (ch !== undefined && isAsciiDigit(sCode(ch, 0))))
      return parseNumber();
    if (sStarts(sSlice(raw, pos), "true")) {
      pos += 4;
      return Result.succeed({ kind: "bool", value: true });
    }
    if (sStarts(sSlice(raw, pos), "false")) {
      pos += 5;
      return Result.succeed({ kind: "bool", value: false });
    }
    if (sStarts(sSlice(raw, pos), "null")) {
      pos += 4;
      return Result.succeed({ kind: "null" });
    }
    return extFail(
      "unparseable-expression",
      `Unexpected JSON token at offset ${String(pos)}`
    );
  };

  skipWs();
  if (pos >= len)
    return extFail("unparseable-expression", "JSON source is empty");
  const root = parseNode(0);
  if (Result.isFailure(root)) return root;
  skipWs();
  if (pos !== len)
    return extFail(
      "unparseable-expression",
      "Trailing characters after JSON value"
    );
  if (forbiddenKeysFound.size > 0) {
    const sorted = sortStrings(Arr.fromIterable(forbiddenKeysFound));
    return extFail(
      "invalid-selector",
      sorted.length === 1
        ? `Forbidden prototype-pollution key in JSON source: ${sorted[0]}`
        : `Forbidden prototype-pollution keys in JSON source: ${Arr.join(sorted, ", ")}`
    );
  }
  return root;
};

type PathSegment =
  | { readonly kind: "key"; readonly key: string }
  | { readonly kind: "index"; readonly index: number };

const parseJsonPathSelector = (
  selector: string
): Result.Result<ReadonlyArray<PathSegment>, ExtractionError> => {
  if (
    selector.length === 0 ||
    selector.length > MAX_CONFIG_PARITY_JSONPATH_LENGTH
  )
    return extFail(
      "invalid-selector",
      `Invalid JSONPath selector: ${selector}`
    );
  const segs: Array<PathSegment> = [];
  let i = 0;
  if (selector[0] === "$") {
    i = 1;
    if (i === selector.length)
      return extFail(
        "invalid-selector",
        "Root-only '$' selector is not permitted"
      );
  }
  const IDENT_SEG = /^[A-Za-z_][A-Za-z0-9_-]*/u;
  while (i < selector.length) {
    const ch = selector[i];
    if (ch === ".") {
      if (i === 0 && segs.length === 0)
        return extFail(
          "invalid-selector",
          `Leading '.' in selector: ${selector}`
        );
      i += 1;
      if (i >= selector.length || selector[i] === ".")
        return extFail(
          "invalid-selector",
          `Empty or recursive segment in selector: ${selector}`
        );
      const m = IDENT_SEG.exec(sSlice(selector, i));
      if (m === null)
        return extFail(
          "invalid-selector",
          `Invalid JSONPath segment in: ${selector}`
        );
      const key = m[0];
      if (FORBIDDEN_KEYS.has(key))
        return extFail(
          "invalid-selector",
          `Forbidden prototype key in selector: ${key}`
        );
      segs.push({ kind: "key", key });
      i += key.length;
      continue;
    }
    if (ch === "[") {
      i += 1;
      const quote = selector[i];
      if (quote === '"' || quote === "'") {
        i += 1;
        let key = "";
        let closed = false;
        while (i < selector.length) {
          const cur = selector[i];
          if (cur === undefined) break;
          if (cur === "\\") {
            const next = selector[i + 1];
            if (next === quote || next === "\\") {
              key += next;
              i += 2;
              continue;
            }
            return extFail(
              "invalid-selector",
              `Unsupported escape in selector: ${selector}`
            );
          }
          if (cur === quote) {
            i += 1;
            closed = true;
            break;
          }
          key += cur;
          i += 1;
        }
        if (!closed || selector[i] !== "]")
          return extFail(
            "invalid-selector",
            `Malformed quoted bracket segment in: ${selector}`
          );
        if (
          key.length === 0 ||
          !isNonBlankWellFormed(key) ||
          FORBIDDEN_KEYS.has(key)
        )
          return extFail(
            "invalid-selector",
            `Invalid or forbidden key in selector: ${key}`
          );
        segs.push({ kind: "key", key });
        i += 1;
        continue;
      }
      const close = sIdx(selector, "]", i);
      if (close < 0)
        return extFail(
          "invalid-selector",
          `Unterminated '[' in selector: ${selector}`
        );
      const rawIdx = sSlice(selector, i, close);
      if (!/^(?:0|[1-9][0-9]*)$/u.test(rawIdx))
        return extFail(
          "invalid-selector",
          `Invalid array index in selector: ${selector}`
        );
      const idx = Number.parseInt(rawIdx, 10);
      if (!Number.isSafeInteger(idx))
        return extFail(
          "invalid-selector",
          `Array index out of range: ${selector}`
        );
      segs.push({ kind: "index", index: idx });
      i = close + 1;
      continue;
    }
    if (segs.length === 0 && i === 0) {
      const m = IDENT_SEG.exec(selector);
      if (m === null)
        return extFail(
          "invalid-selector",
          `Invalid JSONPath selector: ${selector}`
        );
      const key = m[0];
      if (FORBIDDEN_KEYS.has(key))
        return extFail(
          "invalid-selector",
          `Forbidden prototype key in selector: ${key}`
        );
      segs.push({ kind: "key", key });
      i += key.length;
      continue;
    }
    return extFail(
      "invalid-selector",
      `Unexpected character in JSONPath selector: ${selector}`
    );
  }
  if (segs.length === 0)
    return extFail("invalid-selector", `Empty JSONPath selector: ${selector}`);
  return Result.succeed(segs);
};

const jsonNodeToScalar = (
  node: ExactJsonNode
): Result.Result<ParityScalarValue, ExtractionError> => {
  switch (node.kind) {
    case "int":
      return Result.succeed({ kind: "int", value: node.value });
    case "decimal":
      return Result.succeed({ kind: "decimal", value: node.value });
    case "bool":
      return Result.succeed({ kind: "bool", value: node.value });
    case "string": {
      const checked = validateDecodedString(node.value);
      if (Result.isFailure(checked))
        return extFail("unparseable-expression", checked.failure);
      return Result.succeed({ kind: "string", value: checked.success });
    }
    case "null":
    case "array":
    case "object":
      return extFail(
        "unparseable-expression",
        `JSON value of kind '${node.kind}' is not a supported parity scalar`
      );
  }
};

const extractJsonPath = (
  source: string,
  selector: string,
  ordered: boolean,
  wireEnum: boolean
): Result.Result<ExtractedBinding, ExtractionError> => {
  const segsRes = parseJsonPathSelector(selector);
  if (Result.isFailure(segsRes)) return Result.fail(segsRes.failure);
  const resolvedDeclId = `$${Arr.join(
    Arr.map(segsRes.success, (seg) =>
      seg.kind === "key"
        ? `[${canonicalJson(seg.key)}]`
        : `[${String(seg.index)}]`
    ),
    ""
  )}`;
  const docRes = parseExactJsonDocument(source);
  if (Result.isFailure(docRes)) return Result.fail(docRes.failure);
  let cur: ExactJsonNode = docRes.success;
  for (const seg of segsRes.success) {
    if (seg.kind === "key") {
      if (cur.kind !== "object")
        return extFail(
          "unresolved-symbol",
          `JSONPath segment '${seg.key}' cannot traverse '${cur.kind}'`
        );
      const found = Arr.findFirst(cur.entries, ([k]) => k === seg.key);
      if (found._tag === "None")
        return extFail(
          "unresolved-symbol",
          `JSONPath key not found: ${selector}`
        );
      cur = found.value[1];
    } else {
      if (cur.kind !== "array")
        return extFail(
          "unresolved-symbol",
          `JSONPath index '[${String(seg.index)}]' cannot traverse '${cur.kind}'`
        );
      const item = cur.items[seg.index];
      if (item === undefined)
        return extFail(
          "unresolved-symbol",
          `JSONPath index out of bounds: ${selector}`
        );
      cur = item;
    }
  }
  if (wireEnum) {
    if (cur.kind === "array")
      return stringEnum(
        resolvedDeclId,
        false,
        Arr.map(
          cur.items,
          (v) => [undefined, v.kind === "string" ? v.value : undefined] as const
        )
      );
    if (cur.kind === "object")
      return stringEnum(
        resolvedDeclId,
        true,
        Arr.map(
          cur.entries,
          ([name, v]) =>
            [name, v.kind === "string" ? v.value : undefined] as const
        )
      );
    return wireFailure("Expected a JSON string array or member map");
  }
  if (cur.kind === "object") {
    if (cur.entries.length > MAX_CONFIG_PARITY_TABLE_ENTRIES)
      return extFail(
        "unparseable-expression",
        "JSON table exceeds entry limit"
      );
    const entries: Array<ParityTableEntry> = [];
    for (const [k, v] of cur.entries) {
      if (
        !isNonBlankWellFormed(k) ||
        Str.trim(k) !== k ||
        k.length > MAX_CONFIG_PARITY_SYMBOL_LENGTH ||
        FORBIDDEN_KEYS.has(k)
      )
        return extFail(
          "unparseable-expression",
          `Invalid JSON table key: ${k}`
        );
      const scalar = jsonNodeToScalar(v);
      if (Result.isFailure(scalar)) return Result.fail(scalar.failure);
      entries.push({ key: k, value: scalar.success });
    }
    return Result.succeed({
      value: canonicalParityValue({ kind: "table", entries }, ordered),
      resolvedDeclId,
    });
  }
  const scalarRes = jsonNodeToScalar(cur);
  if (Result.isFailure(scalarRes)) return Result.fail(scalarRes.failure);
  return Result.succeed({ value: scalarRes.success, resolvedDeclId });
};

const extractBindingValue = (
  extractor: ConfigParityExtractorKind,
  source: string,
  selector: string,
  ordered: boolean,
  wireEnum: boolean
): Result.Result<ExtractedBinding, ExtractionError> => {
  if (wireEnum && extractor !== "ts:export" && extractor !== "json:jsonpath")
    return wireFailure("Unsupported wire enum extractor");
  switch (extractor) {
    case "lean:Const":
      return extractLeanConst(source, selector, ordered);
    case "rust:const":
      return extractRustConst(source, selector);
    case "rust:enum":
      return extractRustEnum(source, selector);
    case "ts:export":
      return extractTsExport(source, selector, ordered, wireEnum);
    case "json:jsonpath":
      return extractJsonPath(source, selector, ordered, wireEnum);
  }
};

const wireDiagnostic = (message: string): string => {
  let out = "";
  for (const ch of message) {
    const cp = Option.getOrUndefined(Str.codePointAt(0)(ch));
    if (cp === undefined) return "Invalid wire enum diagnostic";
    out +=
      inRange(cp, 32, 126) && ch !== "["
        ? ch
        : `[U+${Str.padStart(4, "0")(Str.toUpperCase(cp.toString(16)))}]`;
  }
  return out;
};

const wireValues = (value: ParityValue): ParityValue => {
  if (value.kind !== "enum") return value;
  const variants = Arr.map(value.variants, (v) => ({
    name: normalizeEnumVariantValue(v.value).value,
    value: v.value,
  }));
  return Arr.isReadonlyArrayNonEmpty(variants)
    ? { kind: "enum", variants }
    : value;
};

const compareParityValues = (
  expected: ParityValue,
  actual: ParityValue,
  ordered: boolean
):
  | { readonly ok: true }
  | {
      readonly ok: false;
      readonly code: "type-mismatch" | "value-mismatch";
      readonly message: string;
    } => {
  if (expected.kind === "int" && actual.kind === "int") {
    const e = parseExactIntBigInt(expected.value, false);
    const a = parseExactIntBigInt(actual.value, false);
    if (Result.isFailure(e) || Result.isFailure(a) || e.success !== a.success) {
      return {
        ok: false,
        code: "value-mismatch",
        message: `Int mismatch: expected ${expected.value}, got ${actual.value}`,
      };
    }
    return { ok: true };
  }
  if (expected.kind === "decimal" && actual.kind === "decimal") {
    const e = parseExactDecimalValue(expected.value);
    const a = parseExactDecimalValue(actual.value);
    if (
      Result.isFailure(e) ||
      Result.isFailure(a) ||
      e.success.value !== a.success.value
    ) {
      return {
        ok: false,
        code: "value-mismatch",
        message: `Decimal mismatch: expected ${expected.value}, got ${actual.value}`,
      };
    }
    return { ok: true };
  }
  if (expected.kind === "bool" && actual.kind === "bool") {
    if (expected.value !== actual.value) {
      return {
        ok: false,
        code: "value-mismatch",
        message: `Bool mismatch: expected ${String(expected.value)}, got ${String(actual.value)}`,
      };
    }
    return { ok: true };
  }
  if (expected.kind === "string" && actual.kind === "string") {
    if (expected.value !== actual.value) {
      return {
        ok: false,
        code: "value-mismatch",
        message: `String mismatch: expected ${canonicalJson(expected.value)}, got ${canonicalJson(actual.value)}`,
      };
    }
    return { ok: true };
  }
  if (expected.kind === "enum" && actual.kind === "enum") {
    const eMap = new Map(
      Arr.map(
        expected.variants,
        (v) => [v.name, normalizeEnumVariantValue(v.value)] as const
      )
    );
    const aMap = new Map(
      Arr.map(
        actual.variants,
        (v) => [v.name, normalizeEnumVariantValue(v.value)] as const
      )
    );
    const diffs: Array<string> = [];
    let sawTypeMismatch = false;
    for (const name of sortStrings(
      Arr.dedupe([...eMap.keys(), ...aMap.keys()])
    )) {
      const ev = eMap.get(name);
      const av = aMap.get(name);
      if (ev === undefined)
        diffs.push(
          `extra variant ${name}=${av?.kind === "string" ? canonicalJson(av.value) : av?.value}`
        );
      else if (av === undefined)
        diffs.push(
          `missing variant ${name}=${ev.kind === "string" ? canonicalJson(ev.value) : ev.value}`
        );
      else if (ev.kind !== av.kind) {
        sawTypeMismatch = true;
        diffs.push(
          `variant ${name}: expected ${ev.kind} ${ev.kind === "string" ? canonicalJson(ev.value) : ev.value}, got ${av.kind} ${av.kind === "string" ? canonicalJson(av.value) : av.value}`
        );
      } else if (ev.kind === "int" && av.kind === "int") {
        const eb = parseExactIntBigInt(ev.value, false);
        const ab = parseExactIntBigInt(av.value, false);
        if (
          Result.isFailure(eb) ||
          Result.isFailure(ab) ||
          eb.success !== ab.success
        )
          diffs.push(`variant ${name}: expected ${ev.value}, got ${av.value}`);
      } else if (ev.value !== av.value) {
        diffs.push(
          `variant ${name}: expected ${canonicalJson(ev.value)}, got ${canonicalJson(av.value)}`
        );
      }
    }
    if (diffs.length > 0) {
      return {
        ok: false,
        code: sawTypeMismatch ? "type-mismatch" : "value-mismatch",
        message: `Enum mismatch: ${Arr.join(diffs, "; ")}`,
      };
    }
    return { ok: true };
  }
  if (expected.kind === "table" && actual.kind === "table") {
    const useOrdered =
      ordered || expected.ordered === true || actual.ordered === true;
    const eEntries = expected.entries;
    const aEntries = actual.entries;
    if (useOrdered) {
      if (eEntries.length !== aEntries.length) {
        return {
          ok: false,
          code: "value-mismatch",
          message: `Table length mismatch: expected ${String(eEntries.length)}, got ${String(aEntries.length)}`,
        };
      }
      for (let i = 0; i < eEntries.length; i += 1) {
        const ee = eEntries[i];
        const ae = aEntries[i];
        if (ee === undefined || ae === undefined) continue;
        if (ee.key !== ae.key) {
          return {
            ok: false,
            code: "value-mismatch",
            message: `Table key order mismatch at index ${String(i)}: expected ${ee.key}, got ${ae.key}`,
          };
        }
        const cmp = compareParityValues(ee.value, ae.value, false);
        if (!cmp.ok) {
          return {
            ok: false,
            code: cmp.code,
            message: `Table entry ${ee.key}: ${cmp.message}`,
          };
        }
      }
      return { ok: true };
    }
    const eMap = new Map(Arr.map(eEntries, (e) => [e.key, e.value] as const));
    const aMap = new Map(Arr.map(aEntries, (e) => [e.key, e.value] as const));
    const diffs: Array<string> = [];
    let sawTypeMismatch = false;
    for (const key of sortStrings(
      Arr.dedupe([...eMap.keys(), ...aMap.keys()])
    )) {
      const ev = eMap.get(key);
      const av = aMap.get(key);
      if (ev === undefined) diffs.push(`extra key ${key}`);
      else if (av === undefined) diffs.push(`missing key ${key}`);
      else {
        const cmp = compareParityValues(ev, av, false);
        if (!cmp.ok) {
          if (cmp.code === "type-mismatch") sawTypeMismatch = true;
          diffs.push(`${key}: ${cmp.message}`);
        }
      }
    }
    if (diffs.length > 0) {
      return {
        ok: false,
        code: sawTypeMismatch ? "type-mismatch" : "value-mismatch",
        message: `Table mismatch: ${Arr.join(diffs, "; ")}`,
      };
    }
    return { ok: true };
  }
  return {
    ok: false,
    code: "type-mismatch",
    message: `Type mismatch: expected ${expected.kind}, got ${actual.kind}`,
  };
};

const canonicalSelectorIdentity = (
  extractor: ConfigParityExtractorKind,
  selector: string
): string => {
  switch (extractor) {
    case "json:jsonpath": {
      const parsed = parseJsonPathSelector(selector);
      if (Result.isFailure(parsed)) return Str.trim(selector);
      return `$${Arr.join(
        Arr.map(parsed.success, (seg) =>
          seg.kind === "key"
            ? `[${canonicalJson(seg.key)}]`
            : `[${String(seg.index)}]`
        ),
        ""
      )}`;
    }
    case "rust:const":
    case "rust:enum": {
      const compact = Str.replaceAll(/\s*::\s*/gu, "::")(Str.trim(selector));
      return Str.replace(/^(?:::)+/u, "")(compact);
    }
    case "lean:Const":
      return Str.replaceAll(/\s*\.\s*/gu, ".")(Str.trim(selector));
    case "ts:export":
      return Str.trim(selector);
  }
};

const evaluateDecoded = (
  input: ConfigParityInput,
  externalSources?: ReadonlyArray<ConfigParitySource>
): ConfigParityVerdict => {
  const violations: Array<ConfigParityFinding> = [];
  const bindingResults: Array<ConfigParityBindingResult> = [];
  const inputDigest = computeConfigParityInputDigest(input);

  if (externalSources !== undefined && input.sources !== undefined) {
    return refuseWithSeamId(
      "Cannot supply inline sources together with external disk sources",
      input.seamId
    );
  }

  const sourceMap = new Map<string, string | null>();
  const seenSourcePaths = new Set<string>();
  const duplicateSourcePaths = new Set<string>();
  const rawSourceList: ReadonlyArray<ConfigParitySource> =
    externalSources ??
    Arr.map(input.sources ?? [], (s) => ({ path: s.path, content: s.content }));
  const sourceList = kit.sortBy(rawSourceList, canonicalSourceSortKey);

  for (const s of sourceList) {
    if (seenSourcePaths.has(s.path)) {
      duplicateSourcePaths.add(s.path);
      violations.push({
        code: "duplicate-source-path",
        symbolId: "<source>",
        sourcePath: s.path,
        message: `Duplicate source path entry: ${s.path}`,
      });
      continue;
    }
    seenSourcePaths.add(s.path);
    if (
      s.content !== null &&
      s.content.length > MAX_CONFIG_PARITY_SOURCE_CHARS
    ) {
      violations.push({
        code: "oversized-source",
        symbolId: "<source>",
        sourcePath: s.path,
        message: `Source exceeds ${String(MAX_CONFIG_PARITY_SOURCE_CHARS)} characters: ${s.path}`,
      });
      sourceMap.set(s.path, null);
      continue;
    }
    sourceMap.set(s.path, s.content);
  }
  for (const dupPath of duplicateSourcePaths) {
    sourceMap.delete(dupPath);
  }

  if (input.parityTable.length === 0) {
    violations.push({
      code: "empty-parity-table",
      symbolId: "<table-empty>",
      message: "parityTable must declare at least one logical symbol",
    });
  }

  const sortedSymbols = kit.sortBy(input.parityTable, (s) =>
    canonicalJson([s.symbolId, canonicalJson(canonicalSymbol(s))])
  );
  const symbolGroups = new Map<string, Array<ConfigParitySymbol>>();
  for (const sym of sortedSymbols) {
    const g = symbolGroups.get(sym.symbolId);
    if (g === undefined) symbolGroups.set(sym.symbolId, [sym]);
    else g.push(sym);
  }

  const checkedSourcesSet = new Set<string>();
  let totalBindings = 0;
  let resolvedBindings = 0;

  for (const [symbolId, group] of symbolGroups) {
    const first = group[0];
    if (first === undefined) continue;
    if (group.length > 1) {
      violations.push({
        code: "duplicate-symbol",
        symbolId,
        message: `Duplicate symbolId in parityTable: ${symbolId}`,
      });
      continue;
    }

    if (
      first.wireEnum &&
      (first.expected !== undefined || first.ordered !== undefined)
    ) {
      totalBindings += first.bindings.length;
      violations.push({
        code: "invalid-input",
        symbolId,
        message: "Wire enums do not support expected or ordered",
      });
      continue;
    }
    const ordered =
      first.ordered === true ||
      (first.expected?.kind === "table" && first.expected.ordered === true);

    const sortedBindings = kit.sortBy(first.bindings, canonicalBindingSortKey);
    const seenBindingTargets = new Set<string>();
    const seenBindingKeys = new Set<string>();
    const uniqueBindings: Array<ConfigParityBinding> = [];

    for (const b of sortedBindings) {
      totalBindings += 1;
      const bKey = bindingKeyOf(b);
      const targetKey = `${b.extractor}\0${b.sourcePath}\0${canonicalSelectorIdentity(b.extractor, b.selector)}`;
      if (seenBindingTargets.has(targetKey) || seenBindingKeys.has(bKey)) {
        violations.push({
          code: "duplicate-binding",
          symbolId,
          bindingKey: bKey,
          extractor: b.extractor,
          sourcePath: b.sourcePath,
          selector: b.selector,
          message: `Duplicate binding in symbol ${symbolId}: ${bKey}`,
        });
        continue;
      }
      seenBindingTargets.add(targetKey);
      seenBindingKeys.add(bKey);
      uniqueBindings.push(b);
    }

    const seenResolvedTargets = new Set<string>();
    let duplicateResolvedCount = 0;

    if (uniqueBindings.length < 2) {
      violations.push({
        code: "insufficient-bindings",
        symbolId,
        message: `Symbol ${symbolId} must have at least 2 distinct cross-language bindings`,
      });
    }

    const extracted: Array<{
      readonly named: boolean;
      readonly binding: ConfigParityBinding;
      readonly bindingKey: string;
      readonly value: ParityValue;
    }> = [];

    for (const b of uniqueBindings) {
      const bKey = bindingKeyOf(b);
      if (duplicateSourcePaths.has(b.sourcePath)) {
        bindingResults.push({
          symbolId,
          bindingKey: bKey,
          extractor: b.extractor,
          sourcePath: b.sourcePath,
          selector: b.selector,
          value: null,
          ok: false,
        });
        continue;
      }
      const src = sourceMap.get(b.sourcePath);
      if (src === undefined || src === null) {
        violations.push({
          code: "unresolved-source",
          symbolId,
          bindingKey: bKey,
          extractor: b.extractor,
          sourcePath: b.sourcePath,
          selector: b.selector,
          message: `Source file missing or unreadable: ${b.sourcePath}`,
        });
        bindingResults.push({
          symbolId,
          bindingKey: bKey,
          extractor: b.extractor,
          sourcePath: b.sourcePath,
          selector: b.selector,
          value: null,
          ok: false,
        });
        continue;
      }
      checkedSourcesSet.add(b.sourcePath);
      const extRes = extractBindingValue(
        b.extractor,
        src,
        b.selector,
        ordered,
        first.wireEnum === true
      );
      if (Result.isFailure(extRes)) {
        violations.push({
          code: extRes.failure.code,
          symbolId,
          bindingKey: bKey,
          extractor: b.extractor,
          sourcePath: b.sourcePath,
          selector: b.selector,
          message: extRes.failure.message,
        });
        bindingResults.push({
          symbolId,
          bindingKey: bKey,
          extractor: b.extractor,
          sourcePath: b.sourcePath,
          selector: b.selector,
          value: null,
          ok: false,
        });
        continue;
      }
      const resolvedTargetKey = `${b.extractor}\0${b.sourcePath}\0${extRes.success.resolvedDeclId}`;
      if (seenResolvedTargets.has(resolvedTargetKey)) {
        duplicateResolvedCount += 1;
        violations.push({
          code: "duplicate-binding",
          symbolId,
          bindingKey: bKey,
          extractor: b.extractor,
          sourcePath: b.sourcePath,
          selector: b.selector,
          message: `Duplicate resolved declaration in symbol ${symbolId}: ${bKey} (${extRes.success.resolvedDeclId})`,
        });
        bindingResults.push({
          symbolId,
          bindingKey: bKey,
          extractor: b.extractor,
          sourcePath: b.sourcePath,
          selector: b.selector,
          value: null,
          ok: false,
        });
        continue;
      }
      seenResolvedTargets.add(resolvedTargetKey);
      resolvedBindings += 1;
      extracted.push({
        named: extRes.success.named === true,
        binding: b,
        bindingKey: bKey,
        value: canonicalParityValue(extRes.success.value, ordered),
      });
    }

    if (
      uniqueBindings.length >= 2 &&
      duplicateResolvedCount > 0 &&
      uniqueBindings.length - duplicateResolvedCount < 2
    ) {
      violations.push({
        code: "insufficient-bindings",
        symbolId,
        message: `Symbol ${symbolId} must have at least 2 distinct cross-language bindings`,
      });
    }

    const reference =
      first.expected === undefined
        ? extracted[0]?.value
        : canonicalParityValue(first.expected, ordered);
    const failed = new Set<string>();
    const namedCount = Arr.filter(extracted, (item) => item.named).length;
    const status =
      namedCount > 1 ? ("compared" as const) : ("not-compared" as const);
    const previous: Array<(typeof extracted)[number]> = [];
    for (const item of extracted) {
      const peers = first.wireEnum ? previous : [undefined];
      for (const peer of peers) {
        const expected = peer?.value ?? reference;
        if (expected === undefined) continue;
        const valuesOnly = peer !== undefined && !(peer.named && item.named);
        const cmp = compareParityValues(
          valuesOnly ? wireValues(expected) : expected,
          valuesOnly ? wireValues(item.value) : item.value,
          ordered
        );
        if (cmp.ok) continue;
        failed.add(item.bindingKey);
        if (peer !== undefined) failed.add(peer.bindingKey);
        violations.push({
          code: cmp.code,
          symbolId,
          bindingKey: item.bindingKey,
          extractor: item.binding.extractor,
          sourcePath: item.binding.sourcePath,
          selector: item.binding.selector,
          expected,
          actual: item.value,
          message:
            peer === undefined
              ? cmp.message
              : `Against ${canonicalJson(peer.bindingKey)}: ${wireDiagnostic(cmp.message)}`,
        });
      }
      previous.push(item);
    }
    for (const item of extracted) {
      bindingResults.push({
        symbolId,
        bindingKey: item.bindingKey,
        extractor: item.binding.extractor,
        sourcePath: item.binding.sourcePath,
        selector: item.binding.selector,
        value: item.value,
        ...(first.wireEnum
          ? {
              memberNames: item.named ? status : ("unavailable" as const),
            }
          : {}),
        ok: !failed.has(item.bindingKey),
      });
    }
  }

  return buildVerdict({
    seamId: input.seamId,
    inputDigest,
    sourcesDigest: computeConfigParitySourcesDigest(sourceList),
    checkedSymbols: Arr.fromIterable(symbolGroups.keys()),
    checkedSources: Arr.fromIterable(checkedSourcesSet),
    bindings: bindingResults,
    totals: {
      symbols: symbolGroups.size,
      bindings: totalBindings,
      resolvedBindings,
      checkedSources: checkedSourcesSet.size,
    },
    violations,
  });
};

export const evaluateConfigParitySeam = (raw: unknown): ConfigParityVerdict => {
  const decoded = decodeConfigParityInput(raw);
  if (Result.isFailure(decoded))
    return refuseWithSeamId(
      `Invalid config-parity input: ${decoded.failure.message}`,
      extractSeamId(raw)
    );
  return evaluateDecoded(decoded.success);
};

export const evaluateConfigParitySeamWithSources = (input: {
  readonly input: unknown;
  readonly sources: ReadonlyArray<ConfigParitySource>;
}): ConfigParityVerdict => {
  const decoded = decodeConfigParityInput(input.input);
  if (Result.isFailure(decoded))
    return refuseWithSeamId(
      `Invalid config-parity input: ${decoded.failure.message}`,
      extractSeamId(input.input)
    );
  if (input.sources.length > MAX_CONFIG_PARITY_SOURCES)
    return refuseWithSeamId(
      `Sources count ${String(input.sources.length)} exceeds limit ${String(MAX_CONFIG_PARITY_SOURCES)}`,
      decoded.success.seamId
    );
  return evaluateDecoded(decoded.success, input.sources);
};

export const evaluateConfigParitySeamJson = (
  raw: string
): ConfigParityVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseConfigParitySeam(parsed.failure.message);
  return evaluateConfigParitySeam(parsed.success);
};
