import * as Num from "effect/Number";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as Str from "effect/String";

export type RustToken =
  | {
      readonly kind: "ident";
      readonly value: string;
      readonly line: number;
      readonly col: number;
      readonly raw: boolean;
    }
  | {
      readonly kind: "string";
      readonly value: string;
      readonly line: number;
      readonly col: number;
    }
  | {
      readonly kind: "punct";
      readonly value: string;
      readonly line: number;
      readonly col: number;
    }
  | {
      readonly kind: "lifetime";
      readonly value: string;
      readonly line: number;
      readonly col: number;
    }
  | {
      readonly kind: "number";
      readonly value: string;
      readonly line: number;
      readonly col: number;
    };

const isUpper = Num.between({ minimum: 0x41, maximum: 0x5a });
const isLower = Num.between({ minimum: 0x61, maximum: 0x7a });
const isDigit = Num.between({ minimum: 0x30, maximum: 0x39 });

const RUST_IDENT_START_RE = /^[\p{XID_Start}_]$/u;
const RUST_IDENT_CONT_RE = /^\p{XID_Continue}$/u;

const codePointAt = (source: string, index: number): number =>
  O.getOrElse(Str.codePointAt(index)(source), () => -1);

const codePointWidth = (cp: number): number => (cp > 0xffff ? 2 : 1);

const isRustIdentStart = (cp: number): boolean => {
  if (cp < 0) return false;
  if (cp < 0x80) return isUpper(cp) || isLower(cp) || cp === 0x5f;
  return RUST_IDENT_START_RE.test(String.fromCodePoint(cp));
};

const isRustIdentCont = (cp: number): boolean => {
  if (cp < 0) return false;
  if (cp < 0x80)
    return isUpper(cp) || isLower(cp) || isDigit(cp) || cp === 0x5f;
  return RUST_IDENT_CONT_RE.test(String.fromCodePoint(cp));
};

const expectedOpenDelimiter = (close: string): string | undefined => {
  if (close === ")") return "(";
  if (close === "]") return "[";
  if (close === "}") return "{";
  return undefined;
};

const checkBalancedDelimiters = (
  file: string,
  tokens: ReadonlyArray<RustToken>
): R.Result<void, string> => {
  const stack: Array<{ readonly open: string; readonly line: number }> = [];
  for (const tok of tokens) {
    if (tok.kind !== "punct") continue;
    if (tok.value === "(" || tok.value === "[" || tok.value === "{") {
      stack.push({ open: tok.value, line: tok.line });
      continue;
    }
    const expected = expectedOpenDelimiter(tok.value);
    if (expected === undefined) continue;
    const top = stack.pop();
    if (top === undefined || top.open !== expected)
      return R.fail(
        `Lex error in ${file}:${String(tok.line)}: unmatched delimiter "${tok.value}"`
      );
  }
  const unclosed = stack.pop();
  if (unclosed !== undefined)
    return R.fail(
      `Lex error in ${file}:${String(unclosed.line)}: unclosed delimiter "${unclosed.open}"`
    );
  return R.succeed(undefined);
};

const lexRust = (
  file: string,
  source: string
): R.Result<ReadonlyArray<RustToken>, string> => {
  const tokens: Array<RustToken> = [];
  const len = source.length;
  let pos = 0;
  let line = 1;
  let col = 1;

  const advance = (): number => {
    const cp = codePointAt(source, pos);
    pos += codePointWidth(cp);
    if (cp === 0x0a) {
      line += 1;
      col = 1;
    } else {
      col += 1;
    }
    return cp;
  };

  const peek = (offset = 0): number =>
    pos + offset < len ? codePointAt(source, pos + offset) : -1;

  const skipLineComment = (): void => {
    advance();
    advance();
    while (pos < len) {
      const ch = advance();
      if (ch === 0x0a) break;
    }
  };

  const skipBlockComment = (): R.Result<void, string> => {
    const startLine = line;
    advance();
    advance();
    let depth = 1;
    while (pos < len && depth > 0) {
      const ch = peek(0);
      const nx = peek(1);
      if (ch === 0x2f && nx === 0x2a) {
        advance();
        advance();
        depth += 1;
      } else if (ch === 0x2a && nx === 0x2f) {
        advance();
        advance();
        depth -= 1;
      } else {
        advance();
      }
    }
    if (depth !== 0)
      return R.fail(
        `Lex error in ${file}:${String(startLine)}: unterminated block comment`
      );
    return R.succeed(undefined);
  };

  const readNormalString = (startLine: number): R.Result<string, string> => {
    advance();
    let out = "";
    while (pos < len) {
      const ch = advance();
      if (ch === 0x5c) {
        if (pos >= len)
          return R.fail(
            `Lex error in ${file}:${String(startLine)}: unterminated string escape`
          );
        const esc = advance();
        out += String.fromCodePoint(esc);
        continue;
      }
      if (ch === 0x22) return R.succeed(out);
      out += String.fromCodePoint(ch);
    }
    return R.fail(
      `Lex error in ${file}:${String(startLine)}: unterminated string literal`
    );
  };

  const tryRawString = (): R.Result<RustToken | null, string> => {
    const startPos = pos;
    const startLine = line;
    const startCol = col;
    const c0 = peek(0);
    let offset = 0;
    if (c0 === 0x62 || c0 === 0x63) offset = 1;
    if (peek(offset) !== 0x72) return R.succeed(null);
    offset += 1;
    let hashes = 0;
    while (peek(offset) === 0x23) {
      hashes += 1;
      offset += 1;
    }
    if (peek(offset) !== 0x22) return R.succeed(null);
    while (pos < startPos + offset + 1) advance();
    const contentStart = pos;
    while (pos < len) {
      const ch = advance();
      if (ch === 0x22) {
        let matched = 0;
        while (matched < hashes && peek(matched) === 0x23) matched += 1;
        if (matched === hashes) {
          const value = Str.slice(contentStart, pos - 1)(source);
          for (let h = 0; h < hashes; h += 1) advance();
          return R.succeed({
            kind: "string",
            value,
            line: startLine,
            col: startCol,
          });
        }
      }
    }
    return R.fail(
      `Lex error in ${file}:${String(startLine)}: unterminated raw string literal`
    );
  };

  const readCharOrLifetime = (): R.Result<RustToken, string> => {
    const startLine = line;
    const startCol = col;
    advance();
    if (pos >= len)
      return R.fail(
        `Lex error in ${file}:${String(startLine)}: unterminated character or lifetime literal`
      );
    const first = peek(0);
    if (first === 0x5c) {
      advance();
      if (pos >= len)
        return R.fail(
          `Lex error in ${file}:${String(startLine)}: unterminated char escape`
        );
      const esc = advance();
      if (esc === 0x78) {
        for (let i = 0; i < 2 && pos < len && peek(0) !== 0x27; i += 1)
          advance();
      } else if (esc === 0x75 && peek(0) === 0x7b) {
        while (pos < len && peek(0) !== 0x7d) advance();
        if (pos < len) advance();
      }
      if (peek(0) !== 0x27)
        return R.fail(
          `Lex error in ${file}:${String(startLine)}: unterminated char literal`
        );
      advance();
      return R.succeed({
        kind: "string",
        value: "",
        line: startLine,
        col: startCol,
      });
    }
    if (isRustIdentStart(first)) {
      const identStart = pos;
      const firstEnd = identStart + codePointWidth(first);
      advance();
      while (pos < len && isRustIdentCont(peek(0))) advance();
      if (pos === firstEnd && peek(0) === 0x27) {
        const value = Str.slice(identStart, pos)(source);
        advance();
        return R.succeed({
          kind: "string",
          value,
          line: startLine,
          col: startCol,
        });
      }
      const value = Str.slice(identStart, pos)(source);
      return R.succeed({
        kind: "lifetime",
        value,
        line: startLine,
        col: startCol,
      });
    }
    const ch = advance();
    if (peek(0) !== 0x27)
      return R.fail(
        `Lex error in ${file}:${String(startLine)}: unterminated char literal`
      );
    advance();
    return R.succeed({
      kind: "string",
      value: String.fromCodePoint(ch),
      line: startLine,
      col: startCol,
    });
  };

  while (pos < len) {
    const ch = peek(0);
    if (ch === 0x20 || ch === 0x09 || ch === 0x0d || ch === 0x0a) {
      advance();
      continue;
    }
    if (ch === 0x2f && peek(1) === 0x2f) {
      skipLineComment();
      continue;
    }
    if (ch === 0x2f && peek(1) === 0x2a) {
      const res = skipBlockComment();
      if (R.isFailure(res)) return R.fail(res.failure);
      continue;
    }
    const rawStr = tryRawString();
    if (R.isFailure(rawStr)) return R.fail(rawStr.failure);
    if (rawStr.success !== null) {
      tokens.push(rawStr.success);
      continue;
    }
    if (ch === 0x22) {
      const startLine = line;
      const startCol = col;
      const strRes = readNormalString(startLine);
      if (R.isFailure(strRes)) return R.fail(strRes.failure);
      tokens.push({
        kind: "string",
        value: strRes.success,
        line: startLine,
        col: startCol,
      });
      continue;
    }
    if ((ch === 0x62 || ch === 0x63) && peek(1) === 0x22) {
      const startLine = line;
      const startCol = col;
      advance();
      const strRes = readNormalString(startLine);
      if (R.isFailure(strRes)) return R.fail(strRes.failure);
      tokens.push({
        kind: "string",
        value: strRes.success,
        line: startLine,
        col: startCol,
      });
      continue;
    }
    if (ch === 0x62 && peek(1) === 0x27) {
      advance();
      const chRes = readCharOrLifetime();
      if (R.isFailure(chRes)) return R.fail(chRes.failure);
      tokens.push(chRes.success);
      continue;
    }
    if (ch === 0x27) {
      const chRes = readCharOrLifetime();
      if (R.isFailure(chRes)) return R.fail(chRes.failure);
      tokens.push(chRes.success);
      continue;
    }
    if (ch === 0x72 && peek(1) === 0x23 && isRustIdentStart(peek(2))) {
      const startLine = line;
      const startCol = col;
      advance();
      advance();
      const start = pos;
      while (pos < len && isRustIdentCont(peek(0))) advance();
      tokens.push({
        kind: "ident",
        value: Str.slice(start, pos)(source),
        line: startLine,
        col: startCol,
        raw: true,
      });
      continue;
    }
    if (isRustIdentStart(ch)) {
      const startLine = line;
      const startCol = col;
      const start = pos;
      while (pos < len && isRustIdentCont(peek(0))) advance();
      tokens.push({
        kind: "ident",
        value: Str.slice(start, pos)(source),
        line: startLine,
        col: startCol,
        raw: false,
      });
      continue;
    }
    if (ch === 0x3a && peek(1) === 0x3a) {
      tokens.push({ kind: "punct", value: "::", line, col });
      advance();
      advance();
      continue;
    }
    const nextCh = peek(1);
    if (
      (ch === 0x2d && nextCh === 0x3e) ||
      (ch === 0x3d && nextCh === 0x3e) ||
      (ch === 0x3c && nextCh === 0x3d) ||
      (ch === 0x3e && nextCh === 0x3d) ||
      (ch === 0x3d && nextCh === 0x3d) ||
      (ch === 0x21 && nextCh === 0x3d) ||
      (ch === 0x26 && nextCh === 0x26) ||
      (ch === 0x7c && nextCh === 0x7c)
    ) {
      tokens.push({
        kind: "punct",
        value: String.fromCodePoint(ch, nextCh),
        line,
        col,
      });
      advance();
      advance();
      continue;
    }
    if (isDigit(ch)) {
      const startLine = line;
      const startCol = col;
      const start = pos;
      while (pos < len) {
        const cur = peek(0);
        if (isDigit(cur) || isUpper(cur) || isLower(cur) || cur === 0x5f) {
          advance();
        } else {
          break;
        }
      }
      tokens.push({
        kind: "number",
        value: Str.slice(start, pos)(source),
        line: startLine,
        col: startCol,
      });
      continue;
    }
    if (
      ch === 0x23 ||
      ch === 0x21 ||
      ch === 0x28 ||
      ch === 0x29 ||
      ch === 0x5b ||
      ch === 0x5d ||
      ch === 0x7b ||
      ch === 0x7d ||
      ch === 0x3b ||
      ch === 0x3a ||
      ch === 0x2c ||
      ch === 0x3d ||
      ch === 0x2a ||
      ch === 0x3c ||
      ch === 0x3e ||
      ch === 0x2b ||
      ch === 0x2d ||
      ch === 0x2f ||
      ch === 0x25 ||
      ch === 0x26 ||
      ch === 0x7c ||
      ch === 0x5e ||
      ch === 0x7e ||
      ch === 0x2e ||
      ch === 0x3f ||
      ch === 0x40
    ) {
      tokens.push({
        kind: "punct",
        value: String.fromCodePoint(ch),
        line,
        col,
      });
      advance();
      continue;
    }
    advance();
  }
  const balanced = checkBalancedDelimiters(file, tokens);
  if (R.isFailure(balanced)) return R.fail(balanced.failure);
  return R.succeed(tokens);
};

export const coverageRustLexOps = {
  lexRust,
};
