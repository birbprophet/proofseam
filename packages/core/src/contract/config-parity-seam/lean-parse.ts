import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { isNonBlankWellFormed } from "../seam-value.ts";
import {
  type ExtractionError,
  isAsciiDigit,
  isDecimalLike,
  isIdentCont,
  isIdentStart,
  isWs,
  lexOps,
  validateDecodedString,
  validateExactFloatDecimal,
} from "./lex-common.ts";
import {
  FORBIDDEN_KEYS,
  MAX_CONFIG_PARITY_SYMBOL_LENGTH,
  MAX_CONFIG_PARITY_TABLE_ENTRIES,
  type ParityScalarValue,
  type ParityTableEntry,
  type ParityValue,
  schOps,
} from "./schema.ts";
import { canonOps, parseExactDecimalValue } from "./value-canon.ts";

const { decodeCommonEscape, extFail } = lexOps;
const { sCode, sSlice } = schOps;
const { canonicalParityValue, parseExactIntValue } = canonOps;

export interface LeanToken {
  readonly kind: "ident" | "number" | "string" | "char" | "symbol";
  readonly text: string;
  readonly line: number;
}

export const LEAN_DECL_KEYWORDS: ReadonlySet<string> = new Set([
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

export const LEAN_MODIFIERS: ReadonlySet<string> = new Set([
  "private",
  "protected",
  "noncomputable",
  "local",
  "scoped",
  "partial",
  "unsafe",
]);

const tokenizeLean = (
  src: string,
  isNestedBlockOpen: (src: string, i: number) => boolean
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
        if (isNestedBlockOpen(src, i)) {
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

export const unwrapLeanParens = (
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

export const parseLeanScalar = (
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

export const LEAN_INT_BOUNDS: ReadonlyMap<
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

export const isSupportedLeanScalarType = (name: string): boolean =>
  LEAN_INT_BOUNDS.has(name) ||
  name === "Bool" ||
  name === "String" ||
  name === "Float";

export const parseLeanTypeAnnotation = (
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

export const leanParseOps = {
  parseLeanValue,
  readLeanDottedIdent,
  tokenizeLean,
  validateLeanScalarAgainstType,
};
