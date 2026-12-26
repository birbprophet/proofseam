import * as Num from "effect/Number";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

export const DEFAULT_STRICT_JSON_MAX_DEPTH = 64;

export const StrictJsonErrorCode = S.Literals([
  "empty-input",
  "invalid-json",
  "duplicate-json-key",
  "max-depth-exceeded",
  "ill-formed-string",
  "inexact-json-number",
]);
export type StrictJsonErrorCode = typeof StrictJsonErrorCode.Type;

export class StrictJsonError extends S.TaggedError<
  StrictJsonError,
  { readonly brand: unique symbol }
>()("StrictJsonError", {
  code: StrictJsonErrorCode,
  message: S.String,
  offset: S.Number,
  key: S.optionalKey(S.String),
}) {}

const mkErr = (
  code: StrictJsonErrorCode,
  message: string,
  offset: number,
  key?: string
) =>
  StrictJsonError.make({
    code,
    message,
    offset,
    ...(key === undefined ? {} : { key }),
  });

const isDigit = Num.between({ minimum: 48, maximum: 57 });
const isUpperHex = Num.between({ minimum: 65, maximum: 70 });
const isLowerHex = Num.between({ minimum: 97, maximum: 102 });
const isNonZeroDigit = Num.between({ minimum: 49, maximum: 57 });
const isHexDigit = (code: number): boolean =>
  isDigit(code) || isUpperHex(code) || isLowerHex(code);

const isWs = (code: number): boolean =>
  code === 0x20 || code === 0x09 || code === 0x0a || code === 0x0d;

const ASCII_CODES: ReadonlyMap<string, number> = new Map(
  Array.from({ length: 128 }, (_, i) => [String.fromCharCode(i), i] as const)
);
const codeAt = (raw: string, index: number): number => {
  if (index < 0 || index >= raw.length) return -1;
  const ch = raw[index];
  return ch === undefined ? -1 : (ASCII_CODES.get(ch) ?? 0x80);
};

const decimalKey = (lexeme: string): string => {
  const [mantissa, exponent = "0"] = Str.split(lexeme, /[eE]/u);
  const [whole, fraction = ""] = Str.split(mantissa, ".");
  const digits = Str.replace("-", "")(`${whole}${fraction}`);
  let start = 0;
  while (start < digits.length && digits[start] === "0") start += 1;
  if (start === digits.length) return "0";
  let end = digits.length;
  while (digits[end - 1] === "0") end -= 1;
  const scale = Number(exponent) - fraction.length + digits.length - end;
  return `${Str.slice(start, end)(digits)}e${String(scale)}`;
};

const survivesDouble = (lexeme: string, num: number): boolean =>
  !Object.is(num, -0) &&
  (!Number.isInteger(num) || Number.isSafeInteger(num)) &&
  decimalKey(lexeme) === decimalKey(String(num));

const parseStrictJsonInternal = (
  raw: string,
  maxDepth: number
): Result.Result<S.Json, StrictJsonError> => {
  if (typeof raw !== "string")
    return Result.fail(mkErr("invalid-json", "JSON input must be a string", 0));
  if (!raw.isWellFormed() || Str.includes("\0")(raw))
    return Result.fail(
      mkErr("ill-formed-string", "JSON input contains NUL or lone surrogate", 0)
    );
  if (!Number.isSafeInteger(maxDepth) || maxDepth < 1)
    return Result.fail(
      mkErr("invalid-json", "maxDepth must be a positive safe integer", 0)
    );
  const len = raw.length;
  let pos = 0;

  const skipWs = () => {
    while (pos < len && isWs(codeAt(raw, pos))) pos += 1;
  };

  const fail = (code: StrictJsonErrorCode, message: string, key?: string) =>
    Result.fail(mkErr(code, message, pos, key));

  const parseString = (): Result.Result<string, StrictJsonError> => {
    if (codeAt(raw, pos) !== 0x22)
      return fail("invalid-json", "Expected string opening quote");
    pos += 1;
    let out = "";
    let chunkStart = pos;
    while (pos < len) {
      const code = codeAt(raw, pos);
      if (code === 0x22) {
        if (pos > chunkStart) out += Str.slice(chunkStart, pos)(raw);
        pos += 1;
        if (!out.isWellFormed())
          return fail(
            "ill-formed-string",
            "Decoded JSON string is not well-formed UTF-16"
          );
        return Result.succeed(out);
      }
      if (code < 0x20)
        return fail("invalid-json", "Unescaped control character in string");
      if (code === 0x5c) {
        if (pos > chunkStart) out += Str.slice(chunkStart, pos)(raw);
        pos += 1;
        if (pos >= len) return fail("invalid-json", "Unterminated escape");
        const esc = codeAt(raw, pos);
        pos += 1;
        if (esc === 0x22) out += '"';
        else if (esc === 0x5c) out += "\\";
        else if (esc === 0x2f) out += "/";
        else if (esc === 0x62) out += "\b";
        else if (esc === 0x66) out += "\f";
        else if (esc === 0x6e) out += "\n";
        else if (esc === 0x72) out += "\r";
        else if (esc === 0x74) out += "\t";
        else if (esc === 0x75) {
          if (pos + 4 > len)
            return fail("invalid-json", "Truncated unicode escape");
          for (let i = 0; i < 4; i += 1) {
            if (!isHexDigit(codeAt(raw, pos + i)))
              return fail("invalid-json", "Invalid hex digit in \\u escape");
          }
          const hex = Str.slice(pos, pos + 4)(raw);
          pos += 4;
          out += String.fromCharCode(Number.parseInt(hex, 16));
        } else return fail("invalid-json", "Invalid escape character");
        chunkStart = pos;
        continue;
      }
      pos += 1;
    }
    return fail("invalid-json", "Unterminated string literal");
  };

  const parseNumber = (): Result.Result<number, StrictJsonError> => {
    const start = pos;
    if (codeAt(raw, pos) === 0x2d) pos += 1;
    if (pos >= len) return fail("invalid-json", "Invalid number");
    const first = codeAt(raw, pos);
    if (first === 0x30) {
      pos += 1;
      if (pos < len && isDigit(codeAt(raw, pos)))
        return fail("invalid-json", "Leading zero in JSON number");
    } else if (isNonZeroDigit(first)) {
      pos += 1;
      while (pos < len && isDigit(codeAt(raw, pos))) pos += 1;
    } else return fail("invalid-json", "Invalid JSON number");
    if (pos < len && codeAt(raw, pos) === 0x2e) {
      pos += 1;
      if (pos >= len || !isDigit(codeAt(raw, pos)))
        return fail("invalid-json", "Expected digit after decimal point");
      while (pos < len && isDigit(codeAt(raw, pos))) pos += 1;
    }
    if (pos < len && (codeAt(raw, pos) === 0x65 || codeAt(raw, pos) === 0x45)) {
      pos += 1;
      if (pos < len && (codeAt(raw, pos) === 0x2b || codeAt(raw, pos) === 0x2d))
        pos += 1;
      if (pos >= len || !isDigit(codeAt(raw, pos)))
        return fail("invalid-json", "Expected digit in exponent");
      while (pos < len && isDigit(codeAt(raw, pos))) pos += 1;
    }
    const lexeme = Str.slice(start, pos)(raw);
    const num = Number(lexeme);
    if (!Number.isFinite(num))
      return fail("invalid-json", "Non-finite JSON number");
    if (!survivesDouble(lexeme, num))
      return fail(
        "inexact-json-number",
        `JSON number ${lexeme} does not survive IEEE-754 conversion; encode it as a string or IEEE-754 bits`
      );
    return Result.succeed(num);
  };

  const parseValue = (
    depth: number
  ): Result.Result<S.Json, StrictJsonError> => {
    skipWs();
    if (pos >= len) return fail("invalid-json", "Unexpected end of JSON");
    const ch = codeAt(raw, pos);
    if (ch === 0x7b) return parseObject(depth + 1);
    if (ch === 0x5b) return parseArray(depth + 1);
    if (ch === 0x22) return parseString();
    if (ch === 0x2d || isDigit(ch)) return parseNumber();
    if (Str.startsWith("true", pos)(raw)) {
      pos += 4;
      return Result.succeed(true);
    }
    if (Str.startsWith("false", pos)(raw)) {
      pos += 5;
      return Result.succeed(false);
    }
    if (Str.startsWith("null", pos)(raw)) {
      pos += 4;
      return Result.succeed(null);
    }
    return fail("invalid-json", `Unexpected token at offset ${String(pos)}`);
  };

  const parseArray = (
    depth: number
  ): Result.Result<S.JsonArray, StrictJsonError> => {
    if (depth > maxDepth)
      return fail("max-depth-exceeded", "JSON nesting depth limit exceeded");
    pos += 1;
    skipWs();
    const out: Array<S.Json> = [];
    if (pos < len && codeAt(raw, pos) === 0x5d) {
      pos += 1;
      return Result.succeed(out);
    }
    while (pos < len) {
      const val = parseValue(depth);
      if (Result.isFailure(val)) return Result.fail(val.failure);
      out.push(val.success);
      skipWs();
      if (pos < len && codeAt(raw, pos) === 0x2c) {
        pos += 1;
        continue;
      }
      if (pos < len && codeAt(raw, pos) === 0x5d) {
        pos += 1;
        return Result.succeed(out);
      }
      return fail("invalid-json", "Expected ',' or ']' in JSON array");
    }
    return fail("invalid-json", "Unterminated JSON array");
  };

  const parseObject = (
    depth: number
  ): Result.Result<S.JsonObject, StrictJsonError> => {
    if (depth > maxDepth)
      return fail("max-depth-exceeded", "JSON nesting depth limit exceeded");
    pos += 1;
    skipWs();
    const out: Record<string, S.Json> = {};
    const seen = new Set<string>();
    if (pos < len && codeAt(raw, pos) === 0x7d) {
      pos += 1;
      return Result.succeed(out);
    }
    while (pos < len) {
      skipWs();
      const keyOffset = pos;
      const keyRes = parseString();
      if (Result.isFailure(keyRes)) return Result.fail(keyRes.failure);
      const key = keyRes.success;
      if (seen.has(key))
        return Result.fail(
          mkErr(
            "duplicate-json-key",
            `Duplicate JSON object key: ${key}`,
            keyOffset,
            key
          )
        );
      seen.add(key);
      skipWs();
      if (pos >= len || codeAt(raw, pos) !== 0x3a)
        return fail("invalid-json", "Expected ':' after JSON object key");
      pos += 1;
      const valRes = parseValue(depth);
      if (Result.isFailure(valRes)) return Result.fail(valRes.failure);
      Object.defineProperty(out, key, {
        value: valRes.success,
        enumerable: true,
        configurable: true,
        writable: true,
      });
      skipWs();
      if (pos < len && codeAt(raw, pos) === 0x2c) {
        pos += 1;
        continue;
      }
      if (pos < len && codeAt(raw, pos) === 0x7d) {
        pos += 1;
        return Result.succeed(out);
      }
      return fail("invalid-json", "Expected ',' or '}' in JSON object");
    }
    return fail("invalid-json", "Unterminated JSON object");
  };

  skipWs();
  if (pos >= len) return fail("empty-input", "JSON input is empty");
  const root = parseValue(0);
  if (Result.isFailure(root)) return root;
  skipWs();
  if (pos !== len)
    return fail("invalid-json", "Trailing characters after JSON value");
  return root;
};

export const parseStrictJson = (
  raw: string
): Result.Result<S.Json, StrictJsonError> =>
  parseStrictJsonInternal(raw, DEFAULT_STRICT_JSON_MAX_DEPTH);

export const parseStrictJsonWithLimit = (input: {
  readonly raw: string;
  readonly maxDepth: number;
}): Result.Result<S.Json, StrictJsonError> =>
  parseStrictJsonInternal(input.raw, input.maxDepth);
