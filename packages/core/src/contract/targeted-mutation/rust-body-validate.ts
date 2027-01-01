import * as Result from "effect/Result";

import {
  RUST_BODY_BINARY_OPS,
  RUST_BODY_EXPR_STOP_PUNCT,
  rustBodyExprOps,
  type RustBodyParserCtx,
} from "./rust-body-expr.ts";
import { rustLexerOps, type RustToken } from "./rust-lexer.ts";

const RUST_BODY_BLOCK_KW = new Set(["if", "while", "for", "loop", "match"]);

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
  if (!rustLexerOps.checkRustBalancedDelims(bodyCode))
    return "Rust replacement body has unbalanced delimiters";
  const closeIdx = rustLexerOps.findMatchingBrace(bodyCode, 0);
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

  const state = { pos: 0, depth: 0 };
  const MAX_DEPTH = 64;

  const peek = (offset = 0): RustToken | undefined => inner[state.pos + offset];
  const isPunct = (text: string, offset = 0): boolean => {
    const t = peek(offset);
    return t?.kind === "punct" && t.text === text;
  };
  const isKw = (text: string, offset = 0): boolean => {
    const t = peek(offset);
    return t?.kind === "ident" && t.text === text;
  };
  const atEnd = (): boolean => state.pos >= inner.length;

  const skipDelim = (): string | undefined => {
    const close = rustLexerOps.skipDelimAt(inner, state.pos);
    if (close === undefined) return "Unmatched delimiter in Rust body";
    state.pos = close + 1;
    return undefined;
  };

  const skipGenericArgsAtPos = (): string | undefined => {
    if (!isPunct("<")) return undefined;
    const nextIdx = rustLexerOps.skipRustGenericArgs(
      inner,
      state.pos,
      inner.length
    );
    if (nextIdx <= state.pos) return "Malformed generic arguments in Rust body";
    state.pos = nextIdx;
    return undefined;
  };

  const skipType = (stopAt: ReadonlySet<string>): string | undefined => {
    const startPos = state.pos;
    let p = 0;
    let b = 0;
    let a = 0;
    while (state.pos < inner.length) {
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
      state.pos += 1;
    }
    return state.pos === startPos
      ? "Expected type annotation in Rust body"
      : undefined;
  };

  const parseBlock = (): string | undefined => {
    if (!isPunct("{")) return "Expected '{' in Rust body";
    if (state.depth >= MAX_DEPTH)
      return "Rust body nesting exceeds maximum depth";
    const closeIdxBlock = rustLexerOps.findMatchingBrace(inner, state.pos);
    if (closeIdxBlock < state.pos) return "Unmatched '{' in Rust body";
    const savedInnerEnd = closeIdxBlock;
    state.pos += 1;
    state.depth += 1;
    const err = parseBlockContent(savedInnerEnd, true);
    state.depth -= 1;
    if (err !== undefined) return err;
    if (state.pos !== savedInnerEnd || !isPunct("}"))
      return "Unexpected tokens inside Rust block";
    state.pos += 1;
    return undefined;
  };

  const parseLetStmt = (end: number): string | undefined => {
    state.pos += 1;
    if (state.pos >= end) return "Rust let statement is incomplete";
    if (isKw("mut")) state.pos += 1;
    const patStart = state.pos;
    let p = 0;
    let b = 0;
    let br = 0;
    while (state.pos < end) {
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
      state.pos += 1;
    }
    if (state.pos === patStart) return "Rust let binding is missing a pattern";
    if (state.pos < end && isPunct(":")) {
      state.pos += 1;
      const typeErr = skipType(new Set(["=", ";"]));
      if (typeErr !== undefined)
        return "Rust let binding is missing a type annotation";
    }
    if (state.pos < end && isPunct("=")) {
      state.pos += 1;
      if (state.pos >= end || isPunct(";"))
        return "Rust let binding is missing an initializer expression";
      const initErr = parseExpr(end, false);
      if (initErr !== undefined) return initErr;
      if (state.pos < end && isKw("else")) {
        state.pos += 1;
        const elseErr = parseBlock();
        if (elseErr !== undefined) return elseErr;
      }
    }
    if (state.pos >= end || !isPunct(";"))
      return "Rust let statement must end with ';'";
    state.pos += 1;
    return undefined;
  };

  const parseIfExpr = (end: number): string | undefined => {
    state.pos += 1;
    if (state.pos >= end || isPunct("{"))
      return "Rust if expression is missing a condition";
    if (isKw("let")) {
      state.pos += 1;
      const patStart = state.pos;
      let p = 0;
      let b = 0;
      while (state.pos < end) {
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
        state.pos += 1;
      }
      if (state.pos === patStart || !isPunct("="))
        return "Rust if let expression is malformed";
      state.pos += 1;
      if (state.pos >= end || isPunct("{"))
        return "Rust if let expression is missing a scrutinee";
      const err = parseExpr(end, true);
      if (err !== undefined) return err;
    } else {
      const err = parseExpr(end, true);
      if (err !== undefined) return err;
    }
    const thenErr = parseBlock();
    if (thenErr !== undefined) return thenErr;
    if (state.pos < end && isKw("else")) {
      state.pos += 1;
      if (state.pos < end && isKw("if")) return parseIfExpr(end);
      return parseBlock();
    }
    return undefined;
  };

  const parseWhileExpr = (end: number): string | undefined => {
    state.pos += 1;
    if (state.pos >= end || isPunct("{"))
      return "Rust while expression is missing a condition";
    if (isKw("let")) {
      state.pos += 1;
      const patStart = state.pos;
      let p = 0;
      let b = 0;
      while (state.pos < end) {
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
        state.pos += 1;
      }
      if (state.pos === patStart || !isPunct("="))
        return "Rust while let expression is malformed";
      state.pos += 1;
      if (state.pos >= end || isPunct("{"))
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
    state.pos += 1;
    const patStart = state.pos;
    let p = 0;
    let b = 0;
    while (state.pos < end) {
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
      state.pos += 1;
    }
    if (state.pos === patStart || !isKw("in"))
      return "Rust for loop is missing pattern or 'in'";
    state.pos += 1;
    if (state.pos >= end || isPunct("{"))
      return "Rust for loop is missing iterator expression";
    const err = parseExpr(end, true);
    if (err !== undefined) return err;
    return parseBlock();
  };

  const parseMatchExpr = (end: number): string | undefined => {
    state.pos += 1;
    if (state.pos >= end || isPunct("{"))
      return "Rust match expression is missing a scrutinee";
    const scrErr = parseExpr(end, true);
    if (scrErr !== undefined) return scrErr;
    if (!isPunct("{")) return "Rust match expression is missing '{'";
    const closeMatch = rustLexerOps.findMatchingBrace(inner, state.pos);
    if (closeMatch < state.pos) return "Unmatched '{' in Rust match expression";
    state.pos += 1;
    while (state.pos < closeMatch) {
      const patStart = state.pos;
      let p = 0;
      let b = 0;
      let br = 0;
      while (state.pos < closeMatch) {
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
        state.pos += 1;
      }
      if (state.pos === patStart || state.pos >= closeMatch || !isPunct("=>"))
        return "Malformed Rust match arm";
      state.pos += 1;
      if (state.pos >= closeMatch) return "Missing Rust match arm body";
      const armStartTok = peek();
      const isBlockArm =
        armStartTok !== undefined &&
        ((armStartTok.kind === "punct" && armStartTok.text === "{") ||
          (armStartTok.kind === "ident" &&
            RUST_BODY_BLOCK_KW.has(armStartTok.text)));
      const armErr = parseExpr(closeMatch, false);
      if (armErr !== undefined) return armErr;
      if (state.pos < closeMatch) {
        if (isPunct(",")) state.pos += 1;
        else if (!isBlockArm) return "Expected ',' after Rust match arm";
      }
    }
    if (state.pos !== closeMatch || !isPunct("}"))
      return "Malformed Rust match block";
    state.pos += 1;
    return undefined;
  };

  const ctx: RustBodyParserCtx = {
    inner,
    state,
    peek,
    isPunct,
    isKw,
    skipDelim,
    skipGenericArgsAtPos,
    skipType,
    parseBlock,
    parseIfExpr,
    parseWhileExpr,
    parseForExpr,
    parseMatchExpr,
    parseExpr: (end, stopBeforeBrace) => parseExpr(end, stopBeforeBrace),
    parseExprWithInfo: (end, stopBeforeBrace) =>
      parseExprWithInfo(end, stopBeforeBrace),
  };

  const parseAtomExpr = (
    end: number,
    stopBeforeBrace: boolean
  ): Result.Result<boolean, string> =>
    rustBodyExprOps.parseAtomExpr(ctx, end, stopBeforeBrace);

  const parseExprWithInfo = (
    end: number,
    stopBeforeBrace: boolean
  ): Result.Result<boolean, string> => {
    const first = parseAtomExpr(end, stopBeforeBrace);
    if (Result.isFailure(first)) return first;
    let endedWithBlock = first.success;
    while (state.pos < end) {
      const t = peek();
      if (t?.kind !== "punct" || !RUST_BODY_BINARY_OPS.has(t.text)) break;
      const op = t.text;
      state.pos += 1;
      if (
        (op === ".." || op === "..=") &&
        (state.pos >= end ||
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
    while (state.pos < end) {
      if (isPunct(";")) {
        state.pos += 1;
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
      if (state.pos < end && isPunct(";")) {
        state.pos += 1;
        continue;
      }
      if (state.pos >= end && allowTailExpr) return undefined;
      if (endedWithBlock) continue;
      const next = peek();
      return `Unexpected token '${next?.text ?? ""}' in Rust replacement body`;
    }
    return atEnd() || state.pos === end
      ? undefined
      : "Unexpected trailing tokens in Rust replacement body";
  };

  return parseBlockContent(inner.length, true);
};

export const rustBodyValidateOps = {
  validateRustBodyTokens,
};
