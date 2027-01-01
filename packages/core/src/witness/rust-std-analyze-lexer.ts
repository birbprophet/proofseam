import * as Option from "effect/Option";
import * as Str from "effect/String";

import type { RustToken } from "./rust-std-analyze-types.ts";

const IDENT_START_RE = /^[\p{L}_]$/u;
const IDENT_CONT_RE = /^[\p{L}\p{N}_]$/u;
const DIGIT_RE = /^[0-9]$/u;
const HEX_RE = /^[0-9a-fA-F_]$/u;
const BIN_RE = /^[01_]$/u;
const OCT_RE = /^[0-7_]$/u;
const NUM_SUFFIX_RE = /^(?:f32|f64|[iu](?:8|16|32|64|128|size))/u;
const PUNCT3 = new Set(["..=", "<<=", ">>=", "..."]);
const PUNCT2 = new Set([
  "::",
  "==",
  "!=",
  "<=",
  ">=",
  "->",
  "=>",
  "&&",
  "||",
  "..",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "&=",
  "|=",
  "^=",
  "<<",
  ">>",
]);

const isIdentStart = (ch: string): boolean =>
  ch.length > 0 && IDENT_START_RE.test(ch);
const isIdentCont = (ch: string): boolean =>
  ch.length > 0 && IDENT_CONT_RE.test(ch);


export interface LexCursor {
  readonly source: string;
  readonly n: number;
  readonly tokens: Array<RustToken>;
  i: number;
  line: number;
  col: number;
}

const step = (cur: LexCursor, count: number): void => {
  for (let k = 0; k < count && cur.i < cur.n; k += 1) {
    if (cur.source[cur.i] === "\n") {
      cur.line += 1;
      cur.col = 1;
    } else {
      cur.col += 1;
    }
    cur.i += 1;
  }
};

const scanQuotedStringAt = (
  cur: LexCursor,
  prefixLen: number,
  startLine: number,
  startCol: number
): boolean => {
  const startIdx = cur.i;
  step(cur, prefixLen + 1);
  while (cur.i < cur.n) {
    const ch = cur.source[cur.i] ?? "";
    if (ch === "\\") {
      if (cur.i + 1 >= cur.n) return false;
      step(cur, 2);
      continue;
    }
    if (ch === '"') {
      step(cur, 1);
      cur.tokens.push({
        kind: "str",
        text: Str.slice(startIdx, cur.i)(cur.source),
        line: startLine,
        column: startCol,
      });
      return true;
    }
    step(cur, 1);
  }
  return false;
};

const scanEscapedCharBody = (cur: LexCursor): boolean => {
  if (cur.i >= cur.n || cur.source[cur.i] !== "\\") return false;
  step(cur, 1);
  if (cur.i >= cur.n) return false;
  const esc = cur.source[cur.i] ?? "";
  if (esc === "u" && cur.source[cur.i + 1] === "{") {
    step(cur, 2);
    while (
      cur.i < cur.n &&
      cur.source[cur.i] !== "}" &&
      cur.source[cur.i] !== "\n"
    )
      step(cur, 1);
    if (cur.i >= cur.n || cur.source[cur.i] !== "}") return false;
    step(cur, 1);
  } else if (esc === "x") {
    step(cur, 1);
    if (cur.i + 1 >= cur.n) return false;
    step(cur, 2);
  } else {
    if (esc === "\n") return false;
    step(cur, 1);
  }
  if (cur.i >= cur.n || cur.source[cur.i] !== "'") return false;
  step(cur, 1);
  return true;
};

const scanCharOrLifetime = (
  cur: LexCursor,
  startLine: number,
  startCol: number
): string | null => {
  const startIdx = cur.i;
  if (cur.source[cur.i + 1] === "\\") {
    step(cur, 1);
    if (!scanEscapedCharBody(cur)) return "Unclosed char literal";
    cur.tokens.push({
      kind: "char",
      text: Str.slice(startIdx, cur.i)(cur.source),
      line: startLine,
      column: startCol,
    });
    return null;
  }
  const nextCp = Str.codePointAt(cur.i + 1)(cur.source);
  const nextWidth = Option.isSome(nextCp) && nextCp.value > 0xffff ? 2 : 1;
  if (
    Option.isSome(nextCp) &&
    cur.source[cur.i + 1] !== "'" &&
    cur.source[cur.i + 1] !== "\n" &&
    cur.source[cur.i + 1 + nextWidth] === "'"
  ) {
    step(cur, 1 + nextWidth + 1);
    cur.tokens.push({
      kind: "char",
      text: Str.slice(startIdx, cur.i)(cur.source),
      line: startLine,
      column: startCol,
    });
    return null;
  }
  if (
    cur.source[cur.i + 1] === "r" &&
    cur.source[cur.i + 2] === "#" &&
    isIdentStart(cur.source[cur.i + 3] ?? "")
  ) {
    step(cur, 3);
    while (cur.i < cur.n && isIdentCont(cur.source[cur.i] ?? "")) step(cur, 1);
    cur.tokens.push({
      kind: "lifetime",
      text: Str.slice(startIdx, cur.i)(cur.source),
      line: startLine,
      column: startCol,
    });
    return null;
  }
  if (isIdentStart(cur.source[cur.i + 1] ?? "")) {
    step(cur, 2);
    while (cur.i < cur.n && isIdentCont(cur.source[cur.i] ?? "")) step(cur, 1);
    cur.tokens.push({
      kind: "lifetime",
      text: Str.slice(startIdx, cur.i)(cur.source),
      line: startLine,
      column: startCol,
    });
    return null;
  }
  return "Unclosed char literal";
};

const scanNumber = (
  cur: LexCursor,
  c: string,
  startLine: number,
  startCol: number
): void => {
  const startIdx = cur.i;
  let isFloat = false;
  if (
    c === "0" &&
    (cur.source[cur.i + 1] === "x" ||
      cur.source[cur.i + 1] === "X" ||
      cur.source[cur.i + 1] === "b" ||
      cur.source[cur.i + 1] === "B" ||
      cur.source[cur.i + 1] === "o" ||
      cur.source[cur.i + 1] === "O")
  ) {
    const baseCh = Str.toLowerCase(cur.source[cur.i + 1] ?? "");
    let re = OCT_RE;
    if (baseCh === "x") re = HEX_RE;
    else if (baseCh === "b") re = BIN_RE;
    step(cur, 2);
    while (cur.i < cur.n && re.test(cur.source[cur.i] ?? "")) step(cur, 1);
  } else {
    while (
      cur.i < cur.n &&
      (DIGIT_RE.test(cur.source[cur.i] ?? "") || cur.source[cur.i] === "_")
    )
      step(cur, 1);
    if (cur.source[cur.i] === ".") {
      const afterDot = cur.source[cur.i + 1] ?? "";
      if (
        DIGIT_RE.test(afterDot) ||
        (afterDot !== "." && !isIdentStart(afterDot))
      ) {
        isFloat = true;
        step(cur, 1);
        while (
          cur.i < cur.n &&
          (DIGIT_RE.test(cur.source[cur.i] ?? "") || cur.source[cur.i] === "_")
        )
          step(cur, 1);
      }
    }
    if (cur.source[cur.i] === "e" || cur.source[cur.i] === "E") {
      const expNext = cur.source[cur.i + 1] ?? "";
      const expDigit =
        expNext === "+" || expNext === "-"
          ? (cur.source[cur.i + 2] ?? "")
          : expNext;
      if (DIGIT_RE.test(expDigit)) {
        isFloat = true;
        step(cur, expNext === "+" || expNext === "-" ? 2 : 1);
        while (
          cur.i < cur.n &&
          (DIGIT_RE.test(cur.source[cur.i] ?? "") || cur.source[cur.i] === "_")
        )
          step(cur, 1);
      }
    }
  }
  const sfxMatch = NUM_SUFFIX_RE.exec(Str.slice(cur.i, cur.i + 8)(cur.source));
  if (sfxMatch !== null) {
    const sfx = sfxMatch[0];
    if (sfx === "f32" || sfx === "f64") isFloat = true;
    step(cur, sfx.length);
  }
  cur.tokens.push({
    kind: "number",
    text: Str.slice(startIdx, cur.i)(cur.source),
    line: startLine,
    column: startCol,
    isFloat,
  });
};

const scanByteChar = (
  cur: LexCursor,
  startLine: number,
  startCol: number
): boolean => {
  const startIdx = cur.i;
  step(cur, 2);
  if (cur.i < cur.n && cur.source[cur.i] === "\\") {
    if (!scanEscapedCharBody(cur)) return false;
  } else if (
    cur.i + 1 < cur.n &&
    cur.source[cur.i] !== "'" &&
    cur.source[cur.i] !== "\n" &&
    cur.source[cur.i + 1] === "'"
  ) {
    step(cur, 2);
  } else {
    return false;
  }
  cur.tokens.push({
    kind: "char",
    text: Str.slice(startIdx, cur.i)(cur.source),
    line: startLine,
    column: startCol,
  });
  return true;
};

const scanIdentOrPunct = (
  cur: LexCursor,
  c: string,
  startLine: number,
  startCol: number
): void => {
  if (isIdentStart(c)) {
    const startIdx = cur.i;
    step(cur, 1);
    while (cur.i < cur.n && isIdentCont(cur.source[cur.i] ?? "")) step(cur, 1);
    cur.tokens.push({
      kind: "ident",
      text: Str.slice(startIdx, cur.i)(cur.source),
      line: startLine,
      column: startCol,
    });
    return;
  }
  const p3 = Str.slice(cur.i, cur.i + 3)(cur.source);
  if (PUNCT3.has(p3)) {
    step(cur, 3);
    cur.tokens.push({
      kind: "punct",
      text: p3,
      line: startLine,
      column: startCol,
    });
    return;
  }
  const p2 = Str.slice(cur.i, cur.i + 2)(cur.source);
  if (PUNCT2.has(p2)) {
    step(cur, 2);
    cur.tokens.push({
      kind: "punct",
      text: p2,
      line: startLine,
      column: startCol,
    });
    return;
  }
  step(cur, 1);
  cur.tokens.push({
    kind: "punct",
    text: c,
    line: startLine,
    column: startCol,
  });
};

const scanRegularToken = (
  cur: LexCursor,
  c: string,
  startLine: number,
  startCol: number
): string | null => {
  if (
    c === "r" &&
    cur.source[cur.i + 1] === "#" &&
    isIdentStart(cur.source[cur.i + 2] ?? "")
  ) {
    step(cur, 2);
    const idStart = cur.i;
    while (cur.i < cur.n && isIdentCont(cur.source[cur.i] ?? "")) step(cur, 1);
    cur.tokens.push({
      kind: "ident",
      text: Str.slice(idStart, cur.i)(cur.source),
      line: startLine,
      column: startCol,
      isRaw: true,
    });
    return null;
  }
  if ((c === "b" || c === "c") && cur.source[cur.i + 1] === '"') {
    return scanQuotedStringAt(cur, 1, startLine, startCol)
      ? null
      : "Unclosed string literal";
  }
  if (c === '"') {
    return scanQuotedStringAt(cur, 0, startLine, startCol)
      ? null
      : "Unclosed string literal";
  }
  if (c === "b" && cur.source[cur.i + 1] === "'") {
    return scanByteChar(cur, startLine, startCol)
      ? null
      : "Unclosed byte literal";
  }
  if (c === "'") return scanCharOrLifetime(cur, startLine, startCol);
  if (DIGIT_RE.test(c)) {
    scanNumber(cur, c, startLine, startCol);
    return null;
  }
  scanIdentOrPunct(cur, c, startLine, startCol);
  return null;
};

export const rustStdLexerOps = {
  scanRegularToken,
  step,
};
