import * as Num from "effect/Number";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { MAX_CONFIG_PARITY_STRING_LENGTH, schOps } from "./schema.ts";
import { parseExactDecimalValue } from "./value-canon.ts";

const { sEnds, sIdx, sInc, sSlice, sStarts } = schOps;

export type ExtractionErrorCode =
  | "unresolved-symbol"
  | "ambiguous-definition"
  | "unparseable-expression"
  | "invalid-selector";

export type ExtractionError = {
  readonly code: ExtractionErrorCode;
  readonly message: string;
};

const extFail = (
  code: ExtractionErrorCode,
  message: string
): Result.Result<never, ExtractionError> => Result.fail({ code, message });

const inRange = (n: number, min: number, max: number): boolean =>
  Num.between({ minimum: min, maximum: max })(n);
export const isAsciiAlpha = (ch: number): boolean =>
  inRange(ch, 65, 90) || inRange(ch, 97, 122);
export const isAsciiDigit = (ch: number): boolean => inRange(ch, 48, 57);
export const isAsciiAlphaNum = (ch: number): boolean =>
  isAsciiAlpha(ch) || isAsciiDigit(ch);
export const isIdentStart = (ch: number): boolean =>
  isAsciiAlpha(ch) || ch === 95;
export const isIdentCont = (ch: number): boolean =>
  isAsciiAlphaNum(ch) || ch === 95;
export const isWs = (ch: number): boolean =>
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

export const validateDecodedString = (
  s: string
): Result.Result<string, string> => {
  if (!s.isWellFormed() || Str.includes("\0")(s))
    return Result.fail("string contains NUL or ill-formed UTF-16");
  if (s.length > MAX_CONFIG_PARITY_STRING_LENGTH)
    return Result.fail("string exceeds maximum parity length");
  return Result.succeed(s);
};

export const isDecimalLike = (raw: string): boolean =>
  !sStarts(raw, "0x") &&
  !sStarts(raw, "0X") &&
  !sStarts(raw, "0b") &&
  !sStarts(raw, "0B") &&
  !sStarts(raw, "0o") &&
  !sStarts(raw, "0O") &&
  (sInc(raw, ".") || sInc(raw, "e") || sInc(raw, "E"));

export const validateExactFloatDecimal = (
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

export const lexOps = {
  decodeCommonEscape,
  extFail,
  inRange,
};
