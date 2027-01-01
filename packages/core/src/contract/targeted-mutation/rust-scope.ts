import { rustLexerOps, type RustToken } from "./rust-lexer.ts";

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
          k = rustLexerOps.skipRustGenericArgs(code, k, end);
          continue;
        } else if (c.text === "{" && d === 0) break;
      }
      k += 1;
    }
  }
  if (code[k]?.kind === "punct" && code[k]?.text === "{") {
    const closeIdx = rustLexerOps.findMatchingBrace(code, k);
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
      const closeIdx = rustLexerOps.skipDelimAt(code, idx + 3);
      if (closeIdx !== undefined && closeIdx < end) return closeIdx;
    }
  }
  if (
    tok.kind === "ident" &&
    !RUST_NON_MACRO_KEYWORDS.has(tok.text) &&
    code[idx + 1]?.kind === "punct" &&
    code[idx + 1]?.text === "!"
  ) {
    const closeIdx = rustLexerOps.skipDelimAt(code, idx + 2);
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
          const closeIdx = rustLexerOps.findMatchingBrace(code, j);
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
          const closeIdx = rustLexerOps.findMatchingBrace(code, j);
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

export const RUST_BINARY_OPS = new Set([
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

export const rustScopeOps = {
  trySkipRustNestedScope,
};
