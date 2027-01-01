import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { jsAstOps } from "./js-ast.ts";
import type { ReplacementSpan } from "./schema.ts";

export interface RustToken {
  readonly kind: "ident" | "number" | "punct" | "string" | "char" | "comment";
  readonly text: string;
  readonly start: number;
  readonly end: number;
}

const isRustIdentStart = (ch: string): boolean => /[A-Za-z_]/u.test(ch);
const isRustIdentPart = (ch: string): boolean => /[A-Za-z0-9_]/u.test(ch);
const isRustDigit = (ch: string): boolean => /[0-9]/u.test(ch);

const RUST_MULTI_PUNCT: ReadonlyArray<string> = [
  "..=",
  "<<=",
  ">>=",
  "...",
  "..",
  "::",
  "->",
  "=>",
  "<=",
  ">=",
  "==",
  "!=",
  "&&",
  "||",
  "<<",
  ">>",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "&=",
  "|=",
  "^=",
];

const scanRustTokens = (
  source: string
): Result.Result<ReadonlyArray<RustToken>, string> => {
  const tokens: Array<RustToken> = [];
  const len = source.length;
  let i = 0;

  while (i < len) {
    const ch = source[i] ?? "";
    if (jsAstOps.isJsWs(ch)) {
      i += 1;
      continue;
    }
    const two = Str.slice(i, i + 2)(source);
    if (two === "//") {
      const start = i;
      i += 2;
      while (i < len && source[i] !== "\n") i += 1;
      tokens.push({
        kind: "comment",
        text: Str.slice(start, i)(source),
        start,
        end: i,
      });
      continue;
    }
    if (two === "/*") {
      const start = i;
      let depth = 1;
      i += 2;
      while (i < len && depth > 0) {
        const pair = Str.slice(i, i + 2)(source);
        if (pair === "/*") {
          depth += 1;
          i += 2;
        } else if (pair === "*/") {
          depth -= 1;
          i += 2;
        } else i += 1;
      }
      if (depth !== 0) return Result.fail("Unterminated Rust block comment");
      tokens.push({
        kind: "comment",
        text: Str.slice(start, i)(source),
        start,
        end: i,
      });
      continue;
    }
    if (
      (ch === "r" || (ch === "b" && source[i + 1] === "r")) &&
      (source[i + (ch === "b" ? 2 : 1)] === "#" ||
        source[i + (ch === "b" ? 2 : 1)] === '"')
    ) {
      const start = i;
      i += ch === "b" ? 2 : 1;
      let hashes = 0;
      while (source[i] === "#") {
        hashes += 1;
        i += 1;
      }
      if (source[i] !== '"') {
        i = start;
      } else {
        i += 1;
        const closing = `"${Str.repeat(hashes)("#")}`;
        const closeIdx = Str.indexOf(closing, i)(source);
        if (Option.isNone(closeIdx))
          return Result.fail("Unterminated Rust raw string literal");
        i = closeIdx.value + closing.length;
        tokens.push({
          kind: "string",
          text: Str.slice(start, i)(source),
          start,
          end: i,
        });
        continue;
      }
    }
    if (ch === '"' || (ch === "b" && source[i + 1] === '"')) {
      const start = i;
      i += ch === "b" ? 2 : 1;
      let closed = false;
      while (i < len) {
        if (source[i] === "\\") {
          i += 2;
          continue;
        }
        if (source[i] === '"') {
          i += 1;
          closed = true;
          break;
        }
        i += 1;
      }
      if (!closed) return Result.fail("Unterminated Rust string literal");
      tokens.push({
        kind: "string",
        text: Str.slice(start, i)(source),
        start,
        end: i,
      });
      continue;
    }
    if (ch === "'" || (ch === "b" && source[i + 1] === "'")) {
      const start = i;
      const offset = ch === "b" ? 2 : 1;
      if (source[i + offset] === "\\") {
        let j = i + offset + 1;
        if (source[j] === "u" && source[j + 1] === "{") {
          j += 2;
          while (j < len && source[j] !== "}" && source[j] !== "\n") j += 1;
          if (source[j] === "}") j += 1;
        } else if (source[j] === "x") {
          j += 3;
        } else {
          j += 1;
        }
        if (source[j] === "'") {
          i = j + 1;
          tokens.push({
            kind: "char",
            text: Str.slice(start, i)(source),
            start,
            end: i,
          });
          continue;
        }
      } else if (source[i + offset + 1] === "'") {
        i = i + offset + 2;
        tokens.push({
          kind: "char",
          text: Str.slice(start, i)(source),
          start,
          end: i,
        });
        continue;
      }
      tokens.push({ kind: "punct", text: ch, start, end: start + 1 });
      i += 1;
      continue;
    }
    if (isRustDigit(ch)) {
      const start = i;
      if (
        ch === "0" &&
        (source[i + 1] === "x" ||
          source[i + 1] === "X" ||
          source[i + 1] === "b" ||
          source[i + 1] === "B" ||
          source[i + 1] === "o" ||
          source[i + 1] === "O")
      ) {
        i += 2;
        while (i < len && /[0-9a-fA-F_]/u.test(source[i] ?? "")) i += 1;
      } else {
        while (i < len && (isRustDigit(source[i] ?? "") || source[i] === "_"))
          i += 1;
        if (source[i] === "." && isRustDigit(source[i + 1] ?? "")) {
          i += 1;
          while (i < len && (isRustDigit(source[i] ?? "") || source[i] === "_"))
            i += 1;
        }
        if (source[i] === "e" || source[i] === "E") {
          let j = i + 1;
          if (source[j] === "+" || source[j] === "-") j += 1;
          if (isRustDigit(source[j] ?? "")) {
            i = j;
            while (
              i < len &&
              (isRustDigit(source[i] ?? "") || source[i] === "_")
            )
              i += 1;
          }
        }
      }
      if (isRustIdentStart(source[i] ?? "")) {
        while (i < len && isRustIdentPart(source[i] ?? "")) i += 1;
      }
      tokens.push({
        kind: "number",
        text: Str.slice(start, i)(source),
        start,
        end: i,
      });
      continue;
    }
    if (isRustIdentStart(ch)) {
      const start = i;
      i += 1;
      while (i < len && isRustIdentPart(source[i] ?? "")) i += 1;
      tokens.push({
        kind: "ident",
        text: Str.slice(start, i)(source),
        start,
        end: i,
      });
      continue;
    }
    let matchedMulti: string | undefined;
    for (const op of RUST_MULTI_PUNCT) {
      if (Str.startsWith(op, i)(source)) {
        matchedMulti = op;
        break;
      }
    }
    if (matchedMulti !== undefined) {
      tokens.push({
        kind: "punct",
        text: matchedMulti,
        start: i,
        end: i + matchedMulti.length,
      });
      i += matchedMulti.length;
      continue;
    }
    tokens.push({ kind: "punct", text: ch, start: i, end: i + 1 });
    i += 1;
  }

  return Result.succeed(tokens);
};

const codeTokensOf = (
  tokens: ReadonlyArray<RustToken>
): ReadonlyArray<RustToken> => Arr.filter(tokens, (t) => t.kind !== "comment");

const checkRustBalancedDelims = (code: ReadonlyArray<RustToken>): boolean => {
  const stack: Array<string> = [];
  for (const t of code) {
    if (t.kind !== "punct") continue;
    if (t.text === "{" || t.text === "(" || t.text === "[") stack.push(t.text);
    else if (t.text === "}" || t.text === ")" || t.text === "]") {
      const top = stack.pop();
      if (
        (t.text === "}" && top !== "{") ||
        (t.text === ")" && top !== "(") ||
        (t.text === "]" && top !== "[")
      )
        return false;
    }
  }
  return stack.length === 0;
};

export interface RustFnTarget {
  readonly openBraceIdx: number;
  readonly closeBraceIdx: number;
  readonly bodySpan: ReplacementSpan;
}

const findMatchingDelim = (
  code: ReadonlyArray<RustToken>,
  openIdx: number,
  open: string,
  close: string
): number => {
  let depth = 0;
  for (let i = openIdx; i < code.length; i += 1) {
    const t = code[i];
    if (t?.kind !== "punct") continue;
    if (t.text === open) depth += 1;
    else if (t.text === close) {
      depth -= 1;
      if (depth === 0) return i;
    }
  }
  return -1;
};

const findMatchingBrace = (
  code: ReadonlyArray<RustToken>,
  openIdx: number
): number => findMatchingDelim(code, openIdx, "{", "}");

const skipRustGenericArgs = (
  code: ReadonlyArray<RustToken>,
  openIdx: number,
  end: number
): number => {
  let depth = 1;
  let i = openIdx + 1;
  while (i < end && depth > 0) {
    const t = code[i];
    if (t?.kind === "punct") {
      if (t.text === "<") depth += 1;
      else if (t.text === ">") depth -= 1;
      else if (t.text === ">>") depth = Math.max(0, depth - 2);
    }
    i += 1;
  }
  return i;
};

const skipDelimAt = (
  code: ReadonlyArray<RustToken>,
  idx: number
): number | undefined => {
  const t = code[idx];
  if (t?.kind !== "punct") return undefined;
  if (t.text === "(") {
    const c = findMatchingDelim(code, idx, "(", ")");
    return c >= idx ? c : undefined;
  }
  if (t.text === "[") {
    const c = findMatchingDelim(code, idx, "[", "]");
    return c >= idx ? c : undefined;
  }
  if (t.text === "{") {
    const c = findMatchingDelim(code, idx, "{", "}");
    return c >= idx ? c : undefined;
  }
  return undefined;
};

const findRustTargets = (
  code: ReadonlyArray<RustToken>,
  symbol: string
): {
  readonly matches: ReadonlyArray<RustFnTarget>;
  readonly nonFunctionHits: number;
} => {
  const selector = jsAstOps.parseSymbolSelector(symbol);
  const matches: Array<RustFnTarget> = [];
  let nonFunctionHits = 0;
  const implOwnerByDepth = new Map<number, string>();
  let braceDepth = 0;
  const pendingImplCloseDepths: Array<number> = [];

  for (let i = 0; i < code.length; i += 1) {
    const tok = code[i];
    if (tok === undefined) continue;
    if (
      tok.kind === "ident" &&
      tok.text === "macro_rules" &&
      code[i + 1]?.kind === "punct" &&
      code[i + 1]?.text === "!"
    ) {
      let j = i + 2;
      if (code[j]?.kind === "ident") j += 1;
      const closeIdx = skipDelimAt(code, j);
      if (closeIdx !== undefined) {
        i = closeIdx;
        continue;
      }
    }
    if (
      tok.kind === "ident" &&
      tok.text === "macro" &&
      code[i + 1]?.kind === "ident"
    ) {
      let j = i + 2;
      if (code[j]?.kind === "punct" && code[j]?.text === "(") {
        const pClose = findMatchingDelim(code, j, "(", ")");
        if (pClose >= j) j = pClose + 1;
      }
      const closeIdx = skipDelimAt(code, j);
      if (closeIdx !== undefined) {
        i = closeIdx;
        continue;
      }
    }
    if (
      tok.kind === "ident" &&
      code[i + 1]?.kind === "punct" &&
      code[i + 1]?.text === "!"
    ) {
      const closeIdx = skipDelimAt(code, i + 2);
      if (closeIdx !== undefined) {
        i = closeIdx;
        continue;
      }
    }
    if (tok.kind === "punct" && tok.text === "{") {
      braceDepth += 1;
      continue;
    }
    if (tok.kind === "punct" && tok.text === "}") {
      if (
        pendingImplCloseDepths.length > 0 &&
        pendingImplCloseDepths[pendingImplCloseDepths.length - 1] === braceDepth
      ) {
        pendingImplCloseDepths.pop();
        implOwnerByDepth.delete(braceDepth);
      }
      braceDepth = Math.max(0, braceDepth - 1);
      continue;
    }
    if (tok.kind === "ident" && tok.text === "impl") {
      let j = i + 1;
      if (code[j]?.kind === "punct" && code[j]?.text === "<") {
        j = skipRustGenericArgs(code, j, code.length);
      }
      let ownerName: string | undefined;
      while (j < code.length) {
        const cur = code[j];
        if (cur === undefined) break;
        if (cur.kind === "punct" && cur.text === "{") {
          if (ownerName !== undefined) {
            implOwnerByDepth.set(braceDepth + 1, ownerName);
            pendingImplCloseDepths.push(braceDepth + 1);
          }
          break;
        }
        if (cur.kind === "punct" && cur.text === "<") {
          j = skipRustGenericArgs(code, j, code.length);
          continue;
        }
        if (cur.kind === "ident" && cur.text === "for") {
          ownerName = undefined;
          j += 1;
          if (code[j]?.kind === "ident") ownerName = code[j]?.text;
          j += 1;
          continue;
        }
        if (cur.kind === "ident" && cur.text === "where") {
          while (
            j < code.length &&
            !(code[j]?.kind === "punct" && code[j]?.text === "{")
          )
            j += 1;
          continue;
        }
        if (cur.kind === "ident" && ownerName === undefined) {
          ownerName = cur.text;
        }
        j += 1;
      }
      continue;
    }

    if (
      tok.kind === "ident" &&
      (tok.text === "const" ||
        tok.text === "static" ||
        tok.text === "struct" ||
        tok.text === "enum" ||
        tok.text === "type")
    ) {
      const next = code[i + 1];
      if (
        selector.owner === undefined &&
        next?.kind === "ident" &&
        next.text === selector.name
      ) {
        nonFunctionHits += 1;
      }
      continue;
    }

    if (tok.kind === "ident" && tok.text === "fn") {
      const nameTok = code[i + 1];
      if (nameTok?.kind !== "ident") continue;
      let currentOwner: string | undefined;
      if (pendingImplCloseDepths.length > 0) {
        const topDepth =
          pendingImplCloseDepths[pendingImplCloseDepths.length - 1];
        if (topDepth !== undefined)
          currentOwner = implOwnerByDepth.get(topDepth);
      }
      const matchesName = nameTok.text === selector.name;
      const matchesOwner =
        selector.owner === undefined || currentOwner === selector.owner;
      if (!matchesName || !matchesOwner) continue;
      let j = i + 2;
      let parenDepth = 0;
      let bracketDepth = 0;
      let angleDepth = 0;
      while (j < code.length) {
        const t = code[j];
        if (t === undefined) break;
        if (t.kind === "punct") {
          if (t.text === "(") parenDepth += 1;
          else if (t.text === ")") parenDepth = Math.max(0, parenDepth - 1);
          else if (t.text === "[") bracketDepth += 1;
          else if (t.text === "]") bracketDepth = Math.max(0, bracketDepth - 1);
          else if (t.text === "<" && parenDepth === 0 && bracketDepth === 0)
            angleDepth += 1;
          else if (
            t.text === ">" &&
            parenDepth === 0 &&
            bracketDepth === 0 &&
            angleDepth > 0
          )
            angleDepth -= 1;
          else if (
            t.text === ">>" &&
            parenDepth === 0 &&
            bracketDepth === 0 &&
            angleDepth > 0
          )
            angleDepth = Math.max(0, angleDepth - 2);
          else if (
            t.text === ";" &&
            parenDepth === 0 &&
            bracketDepth === 0 &&
            angleDepth === 0
          )
            break;
          else if (
            t.text === "{" &&
            parenDepth === 0 &&
            bracketDepth === 0 &&
            angleDepth === 0
          ) {
            const closeIdx = findMatchingBrace(code, j);
            if (closeIdx > j) {
              const closeTok = code[closeIdx];
              if (closeTok !== undefined) {
                matches.push({
                  openBraceIdx: j,
                  closeBraceIdx: closeIdx,
                  bodySpan: { start: t.start, end: closeTok.end },
                });
              }
            }
            break;
          }
        }
        j += 1;
      }
    }
  }

  return { matches, nonFunctionHits };
};

export const rustLexerOps = {
  checkRustBalancedDelims,
  codeTokensOf,
  findMatchingBrace,
  findMatchingDelim,
  findRustTargets,
  scanRustTokens,
  skipDelimAt,
  skipRustGenericArgs,
};
