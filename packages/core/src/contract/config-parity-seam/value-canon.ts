import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as SchemaIssue from "effect/SchemaIssue";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import { isNonBlankWellFormed, isPlainRecord } from "../seam-value.ts";
import {
  digestOf,
  type Sha256Digest as H,
  kit,
  sha256Digest,
  strict,
} from "../text.ts";
import {
  CONFIG_PARITY_SCHEMA_VERSION,
  type ConfigParityBinding,
  type ConfigParityBindingResult,
  type ConfigParityFinding,
  ConfigParityInput,
  type ConfigParitySource,
  type ConfigParitySymbol,
  type ConfigParityTotals,
  type ConfigParityVerdictShape,
  type ConfigParityViolationCode,
  MAX_CONFIG_PARITY_SYMBOL_LENGTH,
  MAX_DECIMAL_EXPONENT,
  type ParityDecimalValue,
  type ParityEnumVariantValue,
  type ParityIntValue,
  type ParityScalarValue,
  type ParityStringValue,
  type ParityValue,
  schOps,
  sortStrings,
} from "./schema.ts";

const { sEnds, sInc, sSlice, sStarts } = schOps;

const formatSchemaIssue = SchemaIssue.makeFormatterDefault();

const collectSchemaIssues = (
  issue: SchemaIssue.Issue,
  path: ReadonlyArray<PropertyKey>,
  out: Array<string>,
  formatSchemaPath: (p: ReadonlyArray<PropertyKey>) => string
): void => {
  switch (issue._tag) {
    case "Composite":
      for (const sub of issue.issues)
        collectSchemaIssues(sub, path, out, formatSchemaPath);
      return;
    case "Pointer":
      collectSchemaIssues(
        issue.issue,
        [...path, ...issue.path],
        out,
        formatSchemaPath
      );
      return;
    case "Filter":
    case "Encoding":
      collectSchemaIssues(issue.issue, path, out, formatSchemaPath);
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

type ForbiddenKeysScan = {
  readonly keys: ReadonlyArray<string>;
  readonly truncated: boolean;
};

type DecodeErr = { readonly message: string };

const canonicalSchemaFailureMessage = (
  issue: SchemaIssue.Issue,
  formatSchemaPath: (p: ReadonlyArray<PropertyKey>) => string
): string => {
  const issues: Array<string> = [];
  collectSchemaIssues(issue, [], issues, formatSchemaPath);
  if (issues.length === 0) return "Schema validation failed";
  return Arr.join(sortStrings(Arr.dedupe(issues)), "; ");
};

export const rawDecodeStrict = (raw: unknown) =>
  S.decodeUnknownResult(ConfigParityInput)(raw, {
    ...strict,
    errors: "all",
  });

const decodeConfigParityInputWith = (
  raw: unknown,
  findForbiddenKeys: (root: unknown) => ForbiddenKeysScan,
  formatSchemaPath: (p: ReadonlyArray<PropertyKey>) => string
): Result.Result<ConfigParityInput, DecodeErr> => {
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
    message: canonicalSchemaFailureMessage(err.issue, formatSchemaPath),
  }));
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

export const bindingKeyOf = (b: ConfigParityBinding): string =>
  b.id ?? `${b.extractor}:${b.sourcePath}:${b.selector}`;

export const canonicalBinding = (b: ConfigParityBinding) => ({
  ...(b.id === undefined ? {} : { id: b.id }),
  extractor: b.extractor,
  sourcePath: b.sourcePath,
  selector: b.selector,
});

export const canonicalBindingSortKey = (b: ConfigParityBinding): string =>
  canonicalJson([b.extractor, b.sourcePath, b.selector, b.id ?? ""]);

export const stripUnderscores = (
  raw: string
): Result.Result<string, string> => {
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

export const formatBigInt = (n: bigint): string =>
  n === 0n ? "0" : n.toString(10);

const parseExactIntValue = (
  rawInput: string,
  allowLeadingZeroDecimal = false
): Result.Result<ParityIntValue, string> =>
  Result.map(parseExactIntBigInt(rawInput, allowLeadingZeroDecimal), (n) => ({
    kind: "int" as const,
    value: formatBigInt(n),
  }));

export const parseExactDecimalValue = (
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

export const canonicalScalarValue = (
  val: ParityScalarValue
): ParityScalarValue => {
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

export const normalizeEnumVariantValue = (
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

const computeConfigParityInputDigestWith = (
  input: ConfigParityInput,
  canonicalSymbol: (sym: ConfigParitySymbol) => unknown
): H => {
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

export const canonicalSourceSortKey = (s: ConfigParitySource): string =>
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

export const canonicalFindingSortKey = (f: ConfigParityFinding): string =>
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

export const canonicalBindingResultSortKey = (
  b: ConfigParityBindingResult
): string =>
  canonicalJson([
    b.symbolId,
    b.bindingKey,
    b.extractor,
    b.sourcePath,
    b.selector,
  ]);

export const buildVerdict = (params: {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedSymbols: ReadonlyArray<string>;
  readonly checkedSources: ReadonlyArray<string>;
  readonly bindings: ReadonlyArray<ConfigParityBindingResult>;
  readonly totals: ConfigParityTotals;
  readonly violations: ReadonlyArray<ConfigParityFinding>;
}): ConfigParityVerdictShape => {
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
): ConfigParityVerdictShape =>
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

export const refuseConfigParitySeam = (
  message: string
): ConfigParityVerdictShape => refuseWithSeamId(message, "<input>");

export const extractSeamId = (raw: unknown): string =>
  isPlainRecord(raw) &&
  Rec.has(raw, "seamId") &&
  isNonBlankWellFormed(raw["seamId"]) &&
  raw["seamId"].length <= MAX_CONFIG_PARITY_SYMBOL_LENGTH
    ? raw["seamId"]
    : "<input>";

export const canonOps = {
  canonicalParityValue,
  canonicalSchemaFailureMessage,
  collectSchemaIssues,
  computeConfigParityInputDigestWith,
  decodeConfigParityInputWith,
  parseExactIntBigInt,
  parseExactIntValue,
  refuseWithSeamId,
};
