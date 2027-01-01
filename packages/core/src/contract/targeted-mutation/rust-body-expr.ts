import * as Result from "effect/Result";

import { rustLexerOps, type RustToken } from "./rust-lexer.ts";

export const RUST_BODY_BINARY_OPS = new Set([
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

export const RUST_BODY_EXPR_STOP_PUNCT = new Set([
  ";",
  ",",
  ")",
  "]",
  "}",
  "=>",
]);

const MAX_DEPTH = 64;

export interface RustBodyParserCtx {
  readonly inner: ReadonlyArray<RustToken>;
  readonly state: { pos: number; depth: number };
  readonly peek: (offset?: number) => RustToken | undefined;
  readonly isPunct: (text: string, offset?: number) => boolean;
  readonly isKw: (text: string, offset?: number) => boolean;
  readonly skipDelim: () => string | undefined;
  readonly skipGenericArgsAtPos: () => string | undefined;
  readonly skipType: (stopAt: ReadonlySet<string>) => string | undefined;
  readonly parseBlock: () => string | undefined;
  readonly parseIfExpr: (end: number) => string | undefined;
  readonly parseWhileExpr: (end: number) => string | undefined;
  readonly parseForExpr: (end: number) => string | undefined;
  readonly parseMatchExpr: (end: number) => string | undefined;
  readonly parseExpr: (
    end: number,
    stopBeforeBrace: boolean
  ) => string | undefined;
  readonly parseExprWithInfo: (
    end: number,
    stopBeforeBrace: boolean
  ) => Result.Result<boolean, string>;
}

const parseAtomExpr = (
  ctx: RustBodyParserCtx,
  end: number,
  stopBeforeBrace: boolean
): Result.Result<boolean, string> => {
  if (ctx.state.pos >= end)
    return Result.fail("Unexpected end of Rust expression");
  if (ctx.state.depth >= MAX_DEPTH)
    return Result.fail("Rust expression nesting exceeds maximum depth");

  let sawReturnLike = false;
  while (ctx.state.pos < end) {
    const t = ctx.peek();
    if (t === undefined) break;
    if (t.kind === "punct" && RUST_BODY_UNARY_PREFIX_PUNCT.has(t.text)) {
      const op = t.text;
      ctx.state.pos += 1;
      if (op === "&" && ctx.state.pos < end && ctx.isKw("mut"))
        ctx.state.pos += 1;
      if (
        (op === ".." || op === "..=") &&
        (ctx.state.pos >= end ||
          (ctx.peek()?.kind === "punct" &&
            RUST_BODY_EXPR_STOP_PUNCT.has(ctx.peek()?.text ?? "")) ||
          (stopBeforeBrace && ctx.isPunct("{")))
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
      ctx.state.pos += 1;
      if (
        ctx.state.pos >= end ||
        (ctx.peek()?.kind === "punct" &&
          RUST_BODY_EXPR_STOP_PUNCT.has(ctx.peek()?.text ?? "")) ||
        (stopBeforeBrace && ctx.isPunct("{"))
      ) {
        return Result.succeed(false);
      }
      continue;
    }
    if (
      t.kind === "ident" &&
      (t.text === "move" || t.text === "async" || t.text === "const")
    ) {
      if ((t.text === "async" || t.text === "const") && ctx.isPunct("{", 1)) {
        ctx.state.pos += 1;
        const bErr = ctx.parseBlock();
        if (bErr !== undefined) return Result.fail(bErr);
        return Result.succeed(true);
      }
      if (t.text === "move" || t.text === "async") {
        ctx.state.pos += 1;
        continue;
      }
    }
    break;
  }

  if (ctx.state.pos >= end)
    return sawReturnLike
      ? Result.succeed(false)
      : Result.fail("Incomplete Rust expression after prefix operator");

  const tok = ctx.peek();
  if (tok === undefined)
    return Result.fail("Unexpected end of Rust expression");

  let endedWithBlock = false;

  if (tok.kind === "number" || tok.kind === "string" || tok.kind === "char") {
    ctx.state.pos += 1;
  } else if (tok.kind === "ident" && RUST_BODY_LITERAL_KW.has(tok.text)) {
    ctx.state.pos += 1;
  } else if (tok.kind === "punct" && tok.text === "||") {
    ctx.state.pos += 1;
    if (ctx.state.pos < end && ctx.isPunct("->")) {
      ctx.state.pos += 1;
      const tErr = ctx.skipType(new Set(["{"]));
      if (tErr !== undefined) return Result.fail(tErr);
    }
    const bErr = ctx.parseExpr(end, stopBeforeBrace);
    if (bErr !== undefined) return Result.fail(bErr);
    return Result.succeed(false);
  } else if (tok.kind === "punct" && tok.text === "|") {
    ctx.state.pos += 1;
    while (ctx.state.pos < end && !ctx.isPunct("|")) {
      if (ctx.isPunct("(") || ctx.isPunct("[") || ctx.isPunct("{")) {
        const sErr = ctx.skipDelim();
        if (sErr !== undefined) return Result.fail(sErr);
      } else {
        ctx.state.pos += 1;
      }
    }
    if (ctx.state.pos >= end || !ctx.isPunct("|"))
      return Result.fail("Unterminated Rust closure parameter list");
    ctx.state.pos += 1;
    if (ctx.state.pos < end && ctx.isPunct("->")) {
      ctx.state.pos += 1;
      const tErr = ctx.skipType(new Set(["{"]));
      if (tErr !== undefined) return Result.fail(tErr);
    }
    const bErr = ctx.parseExpr(end, stopBeforeBrace);
    if (bErr !== undefined) return Result.fail(bErr);
    return Result.succeed(false);
  } else if (tok.kind === "punct" && tok.text === "(") {
    const closeP = rustLexerOps.findMatchingDelim(
      ctx.inner,
      ctx.state.pos,
      "(",
      ")"
    );
    if (closeP < ctx.state.pos)
      return Result.fail("Unmatched '(' in Rust body");
    ctx.state.pos += 1;
    ctx.state.depth += 1;
    while (ctx.state.pos < closeP) {
      const eErr = ctx.parseExpr(closeP, false);
      if (eErr !== undefined) {
        ctx.state.depth -= 1;
        return Result.fail(eErr);
      }
      if (ctx.state.pos < closeP) {
        if (!ctx.isPunct(",")) {
          ctx.state.depth -= 1;
          return Result.fail("Expected ',' in Rust tuple or group");
        }
        ctx.state.pos += 1;
      }
    }
    ctx.state.depth -= 1;
    ctx.state.pos = closeP + 1;
  } else if (tok.kind === "punct" && tok.text === "[") {
    const closeB = rustLexerOps.findMatchingDelim(
      ctx.inner,
      ctx.state.pos,
      "[",
      "]"
    );
    if (closeB < ctx.state.pos)
      return Result.fail("Unmatched '[' in Rust body");
    ctx.state.pos += 1;
    ctx.state.depth += 1;
    if (ctx.state.pos < closeB) {
      const firstErr = ctx.parseExpr(closeB, false);
      if (firstErr !== undefined) {
        ctx.state.depth -= 1;
        return Result.fail(firstErr);
      }
      if (ctx.state.pos < closeB && ctx.isPunct(";")) {
        ctx.state.pos += 1;
        const countErr = ctx.parseExpr(closeB, false);
        if (countErr !== undefined) {
          ctx.state.depth -= 1;
          return Result.fail(countErr);
        }
      } else {
        while (ctx.state.pos < closeB) {
          if (!ctx.isPunct(",")) {
            ctx.state.depth -= 1;
            return Result.fail("Expected ',' in Rust array literal");
          }
          ctx.state.pos += 1;
          if (ctx.state.pos >= closeB) break;
          const elemErr = ctx.parseExpr(closeB, false);
          if (elemErr !== undefined) {
            ctx.state.depth -= 1;
            return Result.fail(elemErr);
          }
        }
      }
    }
    ctx.state.depth -= 1;
    ctx.state.pos = closeB + 1;
  } else if (tok.kind === "punct" && tok.text === "{") {
    const bErr = ctx.parseBlock();
    if (bErr !== undefined) return Result.fail(bErr);
    endedWithBlock = true;
  } else if (
    tok.kind === "ident" &&
    tok.text === "unsafe" &&
    ctx.isPunct("{", 1)
  ) {
    ctx.state.pos += 1;
    const bErr = ctx.parseBlock();
    if (bErr !== undefined) return Result.fail(bErr);
    endedWithBlock = true;
  } else if (tok.kind === "ident" && tok.text === "if") {
    const iErr = ctx.parseIfExpr(end);
    if (iErr !== undefined) return Result.fail(iErr);
    endedWithBlock = true;
  } else if (tok.kind === "ident" && tok.text === "while") {
    const wErr = ctx.parseWhileExpr(end);
    if (wErr !== undefined) return Result.fail(wErr);
    endedWithBlock = true;
  } else if (tok.kind === "ident" && tok.text === "for") {
    const fErr = ctx.parseForExpr(end);
    if (fErr !== undefined) return Result.fail(fErr);
    endedWithBlock = true;
  } else if (tok.kind === "ident" && tok.text === "loop") {
    ctx.state.pos += 1;
    const lErr = ctx.parseBlock();
    if (lErr !== undefined) return Result.fail(lErr);
    endedWithBlock = true;
  } else if (tok.kind === "ident" && tok.text === "match") {
    const mErr = ctx.parseMatchExpr(end);
    if (mErr !== undefined) return Result.fail(mErr);
    endedWithBlock = true;
  } else if (
    (tok.kind === "ident" && !RUST_BODY_INVALID_PRIMARY_KW.has(tok.text)) ||
    (tok.kind === "punct" && tok.text === "::")
  ) {
    if (ctx.isPunct("::")) ctx.state.pos += 1;
    if (ctx.peek()?.kind !== "ident")
      return Result.fail("Expected identifier in Rust path");
    ctx.state.pos += 1;
    while (ctx.state.pos < end && ctx.isPunct("::")) {
      ctx.state.pos += 1;
      if (ctx.state.pos < end && ctx.isPunct("<")) {
        const gErr = ctx.skipGenericArgsAtPos();
        if (gErr !== undefined) return Result.fail(gErr);
        continue;
      }
      if (ctx.peek()?.kind !== "ident")
        return Result.fail("Expected path segment after '::' in Rust body");
      ctx.state.pos += 1;
    }
    if (
      ctx.state.pos < end &&
      ctx.isPunct("!") &&
      (ctx.isPunct("(", 1) || ctx.isPunct("[", 1) || ctx.isPunct("{", 1))
    ) {
      ctx.state.pos += 1;
      const sErr = ctx.skipDelim();
      if (sErr !== undefined) return Result.fail(sErr);
    } else if (!stopBeforeBrace && ctx.state.pos < end && ctx.isPunct("{")) {
      const sErr = ctx.skipDelim();
      if (sErr !== undefined) return Result.fail(sErr);
    }
  } else {
    return Result.fail(
      `Unexpected token '${tok.text}' in Rust replacement body`
    );
  }

  while (ctx.state.pos < end) {
    if (ctx.isPunct("?")) {
      ctx.state.pos += 1;
      endedWithBlock = false;
      continue;
    }
    if (ctx.isPunct(".")) {
      ctx.state.pos += 1;
      const field = ctx.peek();
      if (
        field === undefined ||
        (field.kind !== "ident" && field.kind !== "number")
      )
        return Result.fail("Expected field or method name after '.'");
      ctx.state.pos += 1;
      if (ctx.state.pos + 1 < end && ctx.isPunct("::") && ctx.isPunct("<", 1)) {
        ctx.state.pos += 1;
        const gErr = ctx.skipGenericArgsAtPos();
        if (gErr !== undefined) return Result.fail(gErr);
      }
      endedWithBlock = false;
      continue;
    }
    if (ctx.isPunct("(")) {
      const closeP = rustLexerOps.findMatchingDelim(
        ctx.inner,
        ctx.state.pos,
        "(",
        ")"
      );
      if (closeP < ctx.state.pos)
        return Result.fail("Unmatched '(' in Rust call");
      ctx.state.pos += 1;
      ctx.state.depth += 1;
      while (ctx.state.pos < closeP) {
        const aErr = ctx.parseExpr(closeP, false);
        if (aErr !== undefined) {
          ctx.state.depth -= 1;
          return Result.fail(aErr);
        }
        if (ctx.state.pos < closeP) {
          if (!ctx.isPunct(",")) {
            ctx.state.depth -= 1;
            return Result.fail("Expected ',' in Rust call arguments");
          }
          ctx.state.pos += 1;
        }
      }
      ctx.state.depth -= 1;
      ctx.state.pos = closeP + 1;
      endedWithBlock = false;
      continue;
    }
    if (ctx.isPunct("[")) {
      const closeB = rustLexerOps.findMatchingDelim(
        ctx.inner,
        ctx.state.pos,
        "[",
        "]"
      );
      if (closeB < ctx.state.pos)
        return Result.fail("Unmatched '[' in Rust index");
      ctx.state.pos += 1;
      ctx.state.depth += 1;
      if (ctx.state.pos >= closeB) {
        ctx.state.depth -= 1;
        return Result.fail("Empty Rust index expression");
      }
      const iErr = ctx.parseExpr(closeB, false);
      ctx.state.depth -= 1;
      if (iErr !== undefined) return Result.fail(iErr);
      if (ctx.state.pos !== closeB)
        return Result.fail("Unexpected tokens in Rust index expression");
      ctx.state.pos = closeB + 1;
      endedWithBlock = false;
      continue;
    }
    if (ctx.isKw("as")) {
      ctx.state.pos += 1;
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
      const tErr = ctx.skipType(stopSet);
      if (tErr !== undefined) return Result.fail(tErr);
      endedWithBlock = false;
      continue;
    }
    break;
  }

  return Result.succeed(endedWithBlock);
};

export const rustBodyExprOps = {
  parseAtomExpr,
};
