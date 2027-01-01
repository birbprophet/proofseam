import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { FLIP_OP, jsAstOps } from "./js-ast.ts";
import {
  type RustFnTarget,
  rustLexerOps,
  type RustToken,
} from "./rust-lexer.ts";
import { RUST_BINARY_OPS, rustScopeOps } from "./rust-scope.ts";
import {
  type FlipGuardMode,
  type NormalizedNumeric,
  type ReplacementEdit,
  type ReplacementSpan,
  schemaOps,
} from "./schema.ts";

const hasTopLevelLet = (tokens: ReadonlyArray<RustToken>): boolean => {
  let p = 0;
  let b = 0;
  let br = 0;
  for (const t of tokens) {
    if (t.kind === "punct") {
      if (t.text === "(") p += 1;
      else if (t.text === ")") p = Math.max(0, p - 1);
      else if (t.text === "[") b += 1;
      else if (t.text === "]") b = Math.max(0, b - 1);
      else if (t.text === "{") br += 1;
      else if (t.text === "}") br = Math.max(0, br - 1);
    } else if (
      t.kind === "ident" &&
      t.text === "let" &&
      p === 0 &&
      b === 0 &&
      br === 0
    ) {
      return true;
    }
  }
  return false;
};

const isTopLevelNegation = (tokens: ReadonlyArray<RustToken>): boolean => {
  if (tokens.length < 2) return false;
  const first = tokens[0];
  if (first?.kind !== "punct" || first.text !== "!") return false;
  const second = tokens[1];
  if (second?.kind === "punct" && second.text === "(") {
    const closeIdx = rustLexerOps.findMatchingDelim(tokens, 1, "(", ")");
    return closeIdx === tokens.length - 1;
  }
  let p = 0;
  let b = 0;
  let br = 0;
  for (let i = 1; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined) break;
    if (t.kind === "punct") {
      if (t.text === "(") p += 1;
      else if (t.text === ")") p = Math.max(0, p - 1);
      else if (t.text === "[") b += 1;
      else if (t.text === "]") b = Math.max(0, b - 1);
      else if (t.text === "{") br += 1;
      else if (t.text === "}") br = Math.max(0, br - 1);
      else if (p === 0 && b === 0 && br === 0 && RUST_BINARY_OPS.has(t.text))
        return false;
    } else if (
      t.kind === "ident" &&
      t.text === "as" &&
      p === 0 &&
      b === 0 &&
      br === 0
    ) {
      return false;
    }
  }
  return true;
};

const RUST_LOGIC_LEFT_STOP_PUNCT = new Set([
  ";",
  ",",
  "=>",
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
  ":",
  "..",
  "..=",
]);

const RUST_LOGIC_LEFT_STOP_KW = new Set([
  "if",
  "while",
  "match",
  "return",
  "let",
  "else",
  "in",
  "yield",
  "break",
  "loop",
  "move",
]);

const RUST_LOGIC_RIGHT_STOP_PUNCT = new Set([
  ";",
  ",",
  "=>",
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
  "..",
  "..=",
]);

const findMatchingOpenDelimBack = (
  code: ReadonlyArray<RustToken>,
  closeIdx: number,
  open: string,
  close: string,
  minIdx: number
): number => {
  let depth = 0;
  for (let i = closeIdx; i >= minIdx; i -= 1) {
    const t = code[i];
    if (t?.kind !== "punct") continue;
    if (t.text === close) depth += 1;
    else if (t.text === open) {
      depth -= 1;
      if (depth === 0) return i;
    }
  }
  return -1;
};

const rustLogicalFlipEdit = (
  source: string,
  code: ReadonlyArray<RustToken>,
  opIdx: number,
  opText: "&&" | "||",
  flipped: "&&" | "||",
  minIdx: number,
  maxIdx: number,
  inCond: boolean
): Result.Result<ReplacementEdit, string> => {
  const opTok = code[opIdx];
  if (opTok === undefined)
    return Result.fail("Missing logical operator token for Rust flipGuard");

  let leftStart = opIdx;
  let hasLeftSame = false;
  let l = opIdx - 1;
  while (l >= minIdx) {
    const c = code[l];
    if (c === undefined) break;
    if (c.kind === "punct") {
      if (c.text === ")") {
        const o = findMatchingOpenDelimBack(code, l, "(", ")", minIdx);
        if (o < minIdx)
          return Result.fail(
            "Cannot determine left operand boundary for flipGuard"
          );
        leftStart = o;
        l = o - 1;
        continue;
      }
      if (c.text === "]") {
        const o = findMatchingOpenDelimBack(code, l, "[", "]", minIdx);
        if (o < minIdx)
          return Result.fail(
            "Cannot determine left operand boundary for flipGuard"
          );
        leftStart = o;
        l = o - 1;
        continue;
      }
      if (c.text === "}") {
        const o = findMatchingOpenDelimBack(code, l, "{", "}", minIdx);
        if (o < minIdx)
          return Result.fail(
            "Cannot determine left operand boundary for flipGuard"
          );
        leftStart = o;
        l = o - 1;
        continue;
      }
      if (c.text === "(" || c.text === "[" || c.text === "{") break;
      if (RUST_LOGIC_LEFT_STOP_PUNCT.has(c.text)) break;
      if (opText === "&&" && c.text === "||") break;
      if (c.text === opText) hasLeftSame = true;
    } else if (c.kind === "ident" && RUST_LOGIC_LEFT_STOP_KW.has(c.text)) {
      break;
    }
    leftStart = l;
    l -= 1;
  }

  let rightEnd = opIdx;
  let hasRightSame = false;
  let r = opIdx + 1;
  while (r < maxIdx) {
    const c = code[r];
    if (c === undefined) break;
    if (c.kind === "punct") {
      if (c.text === "(" || c.text === "[") {
        const closeIdx = rustLexerOps.skipDelimAt(code, r);
        if (closeIdx === undefined || closeIdx >= maxIdx)
          return Result.fail(
            "Cannot determine right operand boundary for flipGuard"
          );
        rightEnd = closeIdx;
        r = closeIdx + 1;
        continue;
      }
      if (c.text === "{") {
        if (inCond) break;
        const prev = code[r - 1];
        const isStructLit =
          prev !== undefined &&
          prev.kind === "ident" &&
          /^[A-Z]/u.test(prev.text);
        if (!isStructLit) break;
        const closeIdx = rustLexerOps.findMatchingBrace(code, r);
        if (closeIdx < r || closeIdx >= maxIdx)
          return Result.fail(
            "Cannot determine right operand boundary for flipGuard"
          );
        rightEnd = closeIdx;
        r = closeIdx + 1;
        continue;
      }
      if (c.text === ")" || c.text === "]" || c.text === "}") break;
      if (RUST_LOGIC_RIGHT_STOP_PUNCT.has(c.text)) break;
      if (opText === "&&" && c.text === "||") break;
      if (c.text === opText) {
        hasRightSame = true;
        break;
      }
      if (opText === "||" && c.text === "&&") break;
    }
    rightEnd = r;
    r += 1;
  }

  if (leftStart >= opIdx || rightEnd <= opIdx)
    return Result.fail(
      `Cannot cleanly determine operand boundaries for Rust '${opText}' flipGuard`
    );

  const leftTok = code[leftStart];
  const rightTok = code[rightEnd];
  if (leftTok === undefined || rightTok === undefined)
    return Result.fail(
      `Cannot cleanly determine operand boundaries for Rust '${opText}' flipGuard`
    );

  if (opText === "&&" && hasRightSame) {
    const inner = `${Str.slice(leftTok.start, opTok.start)(source)}${flipped}${Str.slice(opTok.end, rightTok.end)(source)}`;
    return Result.succeed({
      span: { start: leftTok.start, end: rightTok.end },
      text: `(${inner})`,
    });
  }
  if (opText === "||" && hasLeftSame) {
    const prevOpEnd = opTok.start;
    let prevLeftEnd = opIdx - 1;
    while (prevLeftEnd >= leftStart && code[prevLeftEnd] === undefined)
      prevLeftEnd -= 1;
    const prevEndTok = code[prevLeftEnd];
    if (prevEndTok === undefined || prevEndTok.end > prevOpEnd)
      return Result.fail(
        "Cannot cleanly determine left operand boundary for Rust '||' flipGuard"
      );
    const leftInner = Str.trim(
      Str.slice(leftTok.start, prevEndTok.end)(source)
    );
    const sep = Str.slice(prevEndTok.end, opTok.start)(source);
    return Result.succeed({
      span: { start: leftTok.start, end: opTok.end },
      text: `(${leftInner})${sep}${flipped}`,
    });
  }
  return Result.succeed({
    span: { start: opTok.start, end: opTok.end },
    text: flipped,
  });
};

const collectRustGuardEdits = (
  source: string,
  code: ReadonlyArray<RustToken>,
  target: RustFnTarget,
  mode: FlipGuardMode
): Result.Result<ReadonlyArray<ReplacementEdit>, string> => {
  const edits: Array<ReplacementEdit> = [];
  const start = target.openBraceIdx + 1;
  const end = target.closeBraceIdx;
  let condEndIdx = -1;

  for (let i = start; i < end; i += 1) {
    const tok = code[i];
    if (tok === undefined) continue;

    const skipped = rustScopeOps.trySkipRustNestedScope(code, i, start, end);
    if (skipped !== undefined) {
      i = skipped;
      continue;
    }

    if (tok.kind === "ident" && (tok.text === "if" || tok.text === "while")) {
      const condStartIdx = i + 1;
      let j = condStartIdx;
      let hasOp = false;
      let paren = 0;
      let bracket = 0;
      const condStart = code[j]?.start;
      let condEnd: number | undefined;
      while (j < end) {
        const c = code[j];
        if (c === undefined) break;
        if (c.kind === "punct" && c.text === "(") paren += 1;
        else if (c.kind === "punct" && c.text === ")") paren -= 1;
        else if (c.kind === "punct" && c.text === "[") bracket += 1;
        else if (c.kind === "punct" && c.text === "]") bracket -= 1;
        else if (
          c.kind === "punct" &&
          c.text === "{" &&
          paren === 0 &&
          bracket === 0
        )
          break;
        else if (c.kind === "punct" && c.text === "<") {
          const prev = code[j - 1];
          const isGeneric =
            prev !== undefined &&
            ((prev.kind === "punct" && prev.text === "::") ||
              (prev.kind === "ident" && /^[A-Z]/u.test(prev.text)));
          if (isGeneric) {
            j = rustLexerOps.skipRustGenericArgs(code, j, end);
            condEnd = code[j - 1]?.end;
            continue;
          }
          hasOp = true;
        } else if (c.kind === "punct" && FLIP_OP.has(c.text)) hasOp = true;
        condEnd = c.end;
        j += 1;
      }
      condEndIdx = j;
      const condTokens = code.slice(condStartIdx, j);
      if (hasTopLevelLet(condTokens)) {
        i = j - 1;
        continue;
      }
      if (
        condStart !== undefined &&
        condEnd !== undefined &&
        condEnd > condStart &&
        (mode === "negate" || (mode === "auto" && !hasOp))
      ) {
        const condText = Str.trim(Str.slice(condStart, condEnd)(source));
        const flippedText = isTopLevelNegation(condTokens)
          ? Str.trim(Str.slice(1)(condText))
          : `!(${condText})`;
        edits.push({
          span: { start: condStart, end: condEnd },
          text: flippedText,
        });
      }
      continue;
    }

    if (mode !== "negate" && tok.kind === "punct") {
      if (tok.text === "<") {
        const prev = code[i - 1];
        const isGeneric =
          prev !== undefined &&
          ((prev.kind === "punct" && prev.text === "::") ||
            (prev.kind === "ident" && /^[A-Z]/u.test(prev.text)));
        if (isGeneric) {
          i = rustLexerOps.skipRustGenericArgs(code, i, end) - 1;
          continue;
        }
      }
      const flipped = FLIP_OP.get(tok.text);
      if (flipped !== undefined) {
        if (
          (tok.text === "&&" || tok.text === "||") &&
          (flipped === "&&" || flipped === "||")
        ) {
          const inCond = i < condEndIdx;
          const logicalEdit = rustLogicalFlipEdit(
            source,
            code,
            i,
            tok.text,
            flipped,
            start,
            inCond ? condEndIdx : end,
            inCond
          );
          if (Result.isFailure(logicalEdit))
            return Result.fail(logicalEdit.failure);
          edits.push(logicalEdit.success);
          continue;
        }
        edits.push({
          span: { start: tok.start, end: tok.end },
          text: flipped,
        });
        continue;
      }
    }
  }

  return Result.succeed(Arr.sort(edits, jsAstOps.bySpanStart));
};

const RUST_UNARY_MINUS_PREV_PUNCT = new Set([
  "(",
  "[",
  "{",
  ",",
  ";",
  ":",
  "=",
  "=>",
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

const RUST_UNARY_MINUS_PREV_KEYWORDS = new Set([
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
]);

const collectRustNumericEdits = (
  code: ReadonlyArray<RustToken>,
  target: RustFnTarget,
  fromNorm: NormalizedNumeric,
  toRaw: string,
  toNorm: NormalizedNumeric,
  matchesFrom: (lit: NormalizedNumeric, from: NormalizedNumeric) => boolean
): ReadonlyArray<ReplacementEdit> => {
  const edits: Array<ReplacementEdit> = [];
  const start = target.openBraceIdx + 1;
  const end = target.closeBraceIdx;

  for (let i = start; i < end; i += 1) {
    const tok = code[i];
    if (tok === undefined) continue;
    const skipped = rustScopeOps.trySkipRustNestedScope(code, i, start, end);
    if (skipped !== undefined) {
      i = skipped;
      continue;
    }
    if (tok.kind !== "number") continue;
    const prev = i > start ? code[i - 1] : undefined;
    if (prev !== undefined && prev.kind === "punct" && prev.text === ".")
      continue;
    const prevPrev = i - 1 > start ? code[i - 2] : undefined;
    const isUnaryMinus =
      prev !== undefined &&
      prev.kind === "punct" &&
      prev.text === "-" &&
      (prevPrev === undefined ||
        (prevPrev.kind === "punct" &&
          RUST_UNARY_MINUS_PREV_PUNCT.has(prevPrev.text)) ||
        (prevPrev.kind === "ident" &&
          RUST_UNARY_MINUS_PREV_KEYWORDS.has(prevPrev.text)));
    const span: ReplacementSpan = isUnaryMinus
      ? { start: prev.start, end: tok.end }
      : { start: tok.start, end: tok.end };
    const fullText = isUnaryMinus ? `-${tok.text}` : tok.text;
    const litNorm = schemaOps.parseNormalizedNumeric(fullText, "rust");
    if (litNorm !== undefined && matchesFrom(litNorm, fromNorm)) {
      const replacement =
        toNorm.suffix === "" && litNorm.suffix !== ""
          ? `${toRaw}${litNorm.suffix}`
          : toRaw;
      edits.push({ span, text: replacement });
    }
  }

  return Arr.sort(edits, jsAstOps.bySpanStart);
};

export const rustEditsOps = {
  collectRustGuardEdits,
  collectRustNumericEdits,
};
