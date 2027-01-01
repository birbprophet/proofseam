import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Str from "effect/String";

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
import { type ParityScalarValue, schOps } from "./schema.ts";
import { canonOps, parseExactDecimalValue } from "./value-canon.ts";

const { decodeCommonEscape, extFail } = lexOps;
const { sCode, sEnds, sIdx, sSlice, sStarts } = schOps;
const { parseExactIntValue } = canonOps;

export interface RustToken {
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

export const RUST_FLOAT_SUFFIXES = ["f32", "f64"] as const;
export const RUST_INT_SUFFIXES = [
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
  src: string,
  isBlockCommentStart: (c: number, src: string, i: number) => boolean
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
    if (isBlockCommentStart(c, src, i)) {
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

export interface ParsedRustScalar {
  readonly value: ParityScalarValue;
  readonly suffix: string | undefined;
}

type IntBounds = readonly [bigint, bigint];

export const RUST_INT_BOUNDS: ReadonlyMap<string, IntBounds> = new Map([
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
]);

export const validateExactF32Decimal = (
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

export const unwrapRustParens = (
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

export const parseRustValueDetailed = (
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

export const parseRustValue = (
  rawTokens: ReadonlyArray<RustToken>
): Result.Result<ParityScalarValue, ExtractionError> => {
  const res = parseRustValueDetailed(rawTokens);
  if (Result.isFailure(res)) return Result.fail(res.failure);
  return Result.succeed(res.success.value);
};

export const parseRustConstType = (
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

export const rustLexOps = {
  parseRustNumericDetailed,
  tokenizeRust,
  validateRustScalarAgainstType,
};
