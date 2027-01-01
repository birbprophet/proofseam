import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import type { AdversarialRevertCostTargetKind } from "./schema.ts";

const IDENT_CHAR_RE = /^[\p{ID_Continue}$_]$/u;

const TS_REGEX_PRECEDING_KEYWORDS: ReadonlySet<string> = new Set([
  "return",
  "throw",
  "case",
  "delete",
  "void",
  "typeof",
  "yield",
  "await",
  "in",
  "instanceof",
  "of",
  "new",
  "else",
  "do",
  "default",
  "debugger",
  "break",
  "continue",
]);

const TS_CONTROL_HEADER_KEYWORDS: ReadonlySet<string> = new Set([
  "if",
  "while",
  "for",
  "with",
]);

export const isIdentChar = (ch: string | undefined): boolean =>
  ch !== undefined && IDENT_CHAR_RE.test(ch);

export const isAsciiHex = (ch: string | undefined): boolean =>
  ch !== undefined &&
  ((ch >= "0" && ch <= "9") ||
    (ch >= "a" && ch <= "f") ||
    (ch >= "A" && ch <= "F"));

export const isTsLineTerminator = (ch: string | undefined): boolean =>
  ch === "\n" || ch === "\r" || ch === "\u2028" || ch === "\u2029";

const isLexWhitespace = (ch: string | undefined): boolean =>
  ch === " " ||
  ch === "\t" ||
  ch === "\r" ||
  ch === "\n" ||
  ch === "\v" ||
  ch === "\f" ||
  ch === "\u00a0" ||
  ch === "\ufeff" ||
  ch === "\u2028" ||
  ch === "\u2029";

const isHighSurrogate = (code: number | undefined): boolean =>
  code !== undefined && Num.between({ minimum: 0xd800, maximum: 0xdbff })(code);

const isLowSurrogate = (code: number | undefined): boolean =>
  code !== undefined && Num.between({ minimum: 0xdc00, maximum: 0xdfff })(code);

const charCode = (s: string, index: number): number | undefined =>
  Option.getOrUndefined(Str.charCodeAt(index)(s));

const codePointNum = (s: string, index: number): number | undefined =>
  Option.getOrUndefined(Str.codePointAt(index)(s));

const firstCodePoint = (s: string): string | undefined => {
  const cp = codePointNum(s, 0);
  return cp === undefined ? undefined : String.fromCodePoint(cp);
};

const lastCodePoint = (s: string): string | undefined => {
  if (s.length === 0) return undefined;
  if (
    s.length >= 2 &&
    isLowSurrogate(charCode(s, s.length - 1)) &&
    isHighSurrogate(charCode(s, s.length - 2))
  ) {
    const cp = codePointNum(s, s.length - 2);
    return cp === undefined ? undefined : String.fromCodePoint(cp);
  }
  return s[s.length - 1];
};

const codePointBefore = (s: string, index: number): string | undefined => {
  if (index <= 0) return undefined;
  if (
    index >= 2 &&
    isLowSurrogate(charCode(s, index - 1)) &&
    isHighSurrogate(charCode(s, index - 2))
  ) {
    const cp = codePointNum(s, index - 2);
    return cp === undefined ? undefined : String.fromCodePoint(cp);
  }
  return s[index - 1];
};

const codePointAt = (s: string, index: number): string | undefined => {
  if (index < 0 || index >= s.length) return undefined;
  const cp = codePointNum(s, index);
  return cp === undefined ? undefined : String.fromCodePoint(cp);
};

const rustRawStringPrefixOffset = (
  ch: string | undefined,
  next: string | undefined
): number => {
  if (ch === "r") return 0;
  if ((ch === "b" || ch === "c") && next === "r") return 1;
  return -1;
};

export interface LexCursor {
  i: number;
  inTemplate: boolean;
  regexAllowed: boolean;
  prevWasDot: boolean;
  lastKeyword: string;
  sawLineTerminator: boolean;
  readonly out: Array<string>;
  readonly templateBraceDepths: Array<number>;
  readonly parenStack: Array<boolean>;
}

const blank = (out: Array<string>, ch: string | undefined): void => {
  out.push(ch === "\n" ? "\n" : " ");
};

const stepTemplateLiteral = (
  content: string,
  n: number,
  st: LexCursor
): void => {
  const ch = content[st.i];
  if (ch === "\\" && st.i + 1 < n) {
    blank(st.out, ch);
    if (content[st.i + 1] === "\r" && content[st.i + 2] === "\n") {
      blank(st.out, "\r");
      blank(st.out, "\n");
      st.i += 3;
    } else {
      blank(st.out, content[st.i + 1]);
      st.i += 2;
    }
    return;
  }
  if (ch === "`") {
    blank(st.out, ch);
    st.i += 1;
    st.inTemplate = false;
    st.regexAllowed = false;
    st.prevWasDot = false;
    st.lastKeyword = "";
    st.sawLineTerminator = false;
    return;
  }
  if (ch === "$" && content[st.i + 1] === "{") {
    blank(st.out, ch);
    blank(st.out, content[st.i + 1]);
    st.i += 2;
    st.templateBraceDepths.push(0);
    st.inTemplate = false;
    st.regexAllowed = true;
    st.prevWasDot = false;
    st.lastKeyword = "";
    st.sawLineTerminator = false;
    return;
  }
  blank(st.out, ch);
  st.i += 1;
};

const stepTemplateBrace = (
  ch: string | undefined,
  st: LexCursor
): boolean => {
  if (ch === "{") {
    const lastIdx = st.templateBraceDepths.length - 1;
    const depth = st.templateBraceDepths[lastIdx];
    if (depth !== undefined) st.templateBraceDepths[lastIdx] = depth + 1;
    st.out.push("{");
    st.i += 1;
    st.regexAllowed = true;
    st.prevWasDot = false;
    st.lastKeyword = "";
    st.sawLineTerminator = false;
    return true;
  }
  if (ch === "}") {
    const lastIdx = st.templateBraceDepths.length - 1;
    const depth = st.templateBraceDepths[lastIdx];
    if (depth !== undefined && depth > 0) {
      st.templateBraceDepths[lastIdx] = depth - 1;
      st.out.push("}");
      st.i += 1;
      st.regexAllowed = true;
      st.prevWasDot = false;
      st.lastKeyword = "";
      st.sawLineTerminator = false;
      return true;
    }
    st.templateBraceDepths.pop();
    blank(st.out, ch);
    st.i += 1;
    st.inTemplate = true;
    return true;
  }
  return false;
};

const scanTsRegexLiteral = (
  content: string,
  n: number,
  st: LexCursor
): void => {
  blank(st.out, content[st.i]);
  st.i += 1;
  let inCharClass = false;
  while (st.i < n) {
    const c = content[st.i];
    if (c === "\\" && st.i + 1 < n) {
      const esc = content[st.i + 1];
      if (esc === "\n" || esc === "\r" || esc === "\u2028" || esc === "\u2029")
        break;
      blank(st.out, c);
      blank(st.out, esc);
      st.i += 2;
      continue;
    }
    if (c === "\n" || c === "\r" || c === "\u2028" || c === "\u2029") {
      blank(st.out, c);
      st.i += 1;
      break;
    }
    if (inCharClass) {
      if (c === "]") inCharClass = false;
      blank(st.out, c);
      st.i += 1;
      continue;
    }
    if (c === "[") {
      inCharClass = true;
      blank(st.out, c);
      st.i += 1;
      continue;
    }
    if (c === "/") {
      blank(st.out, c);
      st.i += 1;
      while (st.i < n && isIdentChar(codePointAt(content, st.i))) {
        const cp = codePointNum(content, st.i);
        const cpLen = cp !== undefined && cp > 0xffff ? 2 : 1;
        for (let k = 0; k < cpLen; k += 1) blank(st.out, content[st.i + k]);
        st.i += cpLen;
      }
      break;
    }
    blank(st.out, c);
    st.i += 1;
  }
  st.regexAllowed = false;
  st.prevWasDot = false;
  st.lastKeyword = "";
  st.sawLineTerminator = false;
};

const scanWasmBlockComment = (
  content: string,
  n: number,
  st: LexCursor
): void => {
  blank(st.out, content[st.i]);
  blank(st.out, content[st.i + 1]);
  st.i += 2;
  let depth = 1;
  while (st.i < n && depth > 0) {
    if (content[st.i] === "(" && content[st.i + 1] === ";") {
      depth += 1;
      blank(st.out, content[st.i]);
      blank(st.out, content[st.i + 1]);
      st.i += 2;
    } else if (content[st.i] === ";" && content[st.i + 1] === ")") {
      depth -= 1;
      blank(st.out, content[st.i]);
      blank(st.out, content[st.i + 1]);
      st.i += 2;
    } else {
      blank(st.out, content[st.i]);
      st.i += 1;
    }
  }
};

const tryScanRustRawString = (
  content: string,
  n: number,
  st: LexCursor
): boolean => {
  if (isIdentChar(codePointBefore(content, st.i))) return false;
  const rOffset = rustRawStringPrefixOffset(content[st.i], content[st.i + 1]);
  if (rOffset < 0) return false;
  let j = st.i + rOffset + 1;
  let hashes = 0;
  while (j < n && content[j] === "#") {
    hashes += 1;
    j += 1;
  }
  if (j >= n || content[j] !== '"') return false;
  while (st.i <= j) {
    blank(st.out, content[st.i]);
    st.i += 1;
  }
  while (st.i < n) {
    if (content[st.i] === '"') {
      let k = 0;
      while (k < hashes && content[st.i + 1 + k] === "#") k += 1;
      if (k === hashes) {
        for (let m = 0; m <= hashes; m += 1) blank(st.out, content[st.i + m]);
        st.i += hashes + 1;
        break;
      }
    }
    blank(st.out, content[st.i]);
    st.i += 1;
  }
  return true;
};

const tryScanSingleQuote = (
  content: string,
  n: number,
  isRustLike: boolean,
  isTs: boolean,
  target: AdversarialRevertCostTargetKind,
  st: LexCursor
): boolean => {
  const ch = content[st.i];
  const next = content[st.i + 1];
  if (isRustLike) {
    if (next === "\\") {
      let j = st.i + 2;
      while (
        j < n &&
        j - st.i <= 16 &&
        content[j] !== "'" &&
        content[j] !== "\n"
      ) {
        j += 1;
      }
      if (j < n && content[j] === "'") {
        while (st.i <= j) {
          blank(st.out, content[st.i]);
          st.i += 1;
        }
        return true;
      }
    } else if (st.i + 1 < n && next !== "\n" && next !== "'") {
      const cp = codePointNum(content, st.i + 1);
      const cpLen = cp !== undefined && cp > 0xffff ? 2 : 1;
      if (content[st.i + 1 + cpLen] === "'") {
        const endIdx = st.i + 1 + cpLen;
        while (st.i <= endIdx) {
          blank(st.out, content[st.i]);
          st.i += 1;
        }
        return true;
      }
    }
    st.out.push("'");
    st.i += 1;
    return true;
  }
  if (!isTs && target !== "ffi") return false;
  blank(st.out, ch);
  st.i += 1;
  while (st.i < n) {
    const c = content[st.i];
    if (c === "\\" && st.i + 1 < n) {
      blank(st.out, c);
      if (content[st.i + 1] === "\r" && content[st.i + 2] === "\n") {
        blank(st.out, "\r");
        blank(st.out, "\n");
        st.i += 3;
      } else {
        blank(st.out, content[st.i + 1]);
        st.i += 2;
      }
      continue;
    }
    if (c === "'" || c === "\n" || c === "\r") {
      blank(st.out, c);
      st.i += 1;
      break;
    }
    blank(st.out, c);
    st.i += 1;
  }
  st.regexAllowed = false;
  st.prevWasDot = false;
  st.lastKeyword = "";
  st.sawLineTerminator = false;
  return true;
};

const stepTsToken = (
  content: string,
  n: number,
  st: LexCursor
): void => {
  const ch = content[st.i];
  const next = content[st.i + 1];
  if (isLexWhitespace(ch)) {
    if (isTsLineTerminator(ch)) st.sawLineTerminator = true;
    if (ch !== undefined) st.out.push(ch);
    st.i += 1;
    return;
  }
  if (isIdentChar(codePointAt(content, st.i))) {
    const start = st.i;
    while (st.i < n && isIdentChar(codePointAt(content, st.i))) {
      const cp = codePointNum(content, st.i);
      const cpLen = cp !== undefined && cp > 0xffff ? 2 : 1;
      for (let k = 0; k < cpLen; k += 1) {
        const unit = content[st.i + k];
        if (unit !== undefined) st.out.push(unit);
      }
      st.i += cpLen;
    }
    const word = Str.slice(start, st.i)(content);
    st.regexAllowed = !st.prevWasDot && TS_REGEX_PRECEDING_KEYWORDS.has(word);
    if (st.prevWasDot) st.lastKeyword = "";
    else if (st.lastKeyword === "for" && word === "await")
      st.lastKeyword = "for";
    else st.lastKeyword = word;
    st.prevWasDot = false;
    st.sawLineTerminator = false;
    return;
  }
  st.sawLineTerminator = false;
  if (ch === "(") {
    st.parenStack.push(TS_CONTROL_HEADER_KEYWORDS.has(st.lastKeyword));
    st.regexAllowed = true;
    st.prevWasDot = false;
    st.lastKeyword = "";
    st.out.push(ch);
    st.i += 1;
    return;
  }
  if (ch === ")") {
    st.regexAllowed = st.parenStack.pop() ?? false;
    st.prevWasDot = false;
    st.lastKeyword = "";
    st.out.push(ch);
    st.i += 1;
    return;
  }
  if (ch === "]") {
    st.regexAllowed = false;
    st.prevWasDot = false;
    st.lastKeyword = "";
    st.out.push(ch);
    st.i += 1;
    return;
  }
  if (ch === ".") {
    if (content[st.i + 1] === "." && content[st.i + 2] === ".") {
      st.out.push(".", ".", ".");
      st.i += 3;
      st.regexAllowed = true;
      st.prevWasDot = false;
      st.lastKeyword = "";
      return;
    }
    st.out.push(".");
    st.i += 1;
    st.regexAllowed = false;
    st.prevWasDot = next === undefined || next < "0" || next > "9";
    st.lastKeyword = "";
    return;
  }
  if ((ch === "+" || ch === "-") && next === ch) {
    st.out.push(ch, next);
    st.i += 2;
    st.prevWasDot = false;
    st.lastKeyword = "";
    return;
  }
  if (ch === "!" && next !== "=") {
    st.out.push(ch);
    st.i += 1;
    st.prevWasDot = false;
    st.lastKeyword = "";
    return;
  }
  if (ch === "\\") {
    st.out.push(ch);
    st.i += 1;
    st.regexAllowed = false;
    st.prevWasDot = false;
    st.lastKeyword = "";
    return;
  }
  if (ch !== undefined) st.out.push(ch);
  st.i += 1;
  st.regexAllowed = true;
  st.prevWasDot = false;
  st.lastKeyword = "";
};

const containsSymbolInStripped = (
  stripped: string,
  symbol: string,
  hasTrailingUnicodeEscape: (s: string, pos: number) => boolean
): boolean => {
  const startsIdent = isIdentChar(firstCodePoint(symbol));
  const endsIdent = isIdentChar(lastCodePoint(symbol));
  let offset = 0;
  while (offset <= stripped.length) {
    const found = Str.indexOf(symbol)(Str.slice(offset)(stripped));
    if (Option.isNone(found)) return false;
    const pos = offset + found.value;
    const end = pos + symbol.length;
    const leftOk =
      !startsIdent ||
      (!isIdentChar(codePointBefore(stripped, pos)) &&
        !hasTrailingUnicodeEscape(stripped, pos));
    const rightOk =
      !endsIdent ||
      (!isIdentChar(codePointAt(stripped, end)) &&
        !Str.startsWith("\\u", end)(stripped));
    if (leftOk && rightOk) return true;
    offset = pos + 1;
  }
  return false;
};

export interface StripHooks {
  readonly scanLineComment: (
    content: string,
    n: number,
    isFfi: boolean,
    isTs: boolean,
    isSlashLineComment: boolean,
    startIdx: number,
    pushBlank: (ch: string | undefined) => void
  ) => number;
  readonly scanBlockComment: (
    content: string,
    n: number,
    isRustLike: boolean,
    isTs: boolean,
    startIdx: number,
    pushBlank: (ch: string | undefined) => void,
    onLineTerm: () => void
  ) => number;
  readonly shouldScanTsRegex: (
    isTs: boolean,
    ch: string | undefined,
    regexAllowed: boolean,
    sawLineTerminator: boolean,
    content: string,
    i: number
  ) => boolean;
  readonly scanDoubleQuote: (
    content: string,
    n: number,
    isRustLike: boolean,
    startIdx: number,
    pushBlank: (ch: string | undefined) => void
  ) => number;
}

const runStripCommentsAndStrings = (
  content: string,
  target: AdversarialRevertCostTargetKind,
  hooks: StripHooks
): string => {
  const n = content.length;
  const isRustLike = target === "rust" || target === "solana";
  const isTs = target === "ts";
  const isWasm = target === "wasm";
  const isFfi = target === "ffi";
  const st: LexCursor = {
    i: 0,
    inTemplate: false,
    regexAllowed: true,
    prevWasDot: false,
    lastKeyword: "",
    sawLineTerminator: false,
    out: [],
    templateBraceDepths: [],
    parenStack: [],
  };
  const pushBlank = (ch: string | undefined): void => {
    st.out.push(ch === "\n" ? "\n" : " ");
  };

  while (st.i < n) {
    if (st.inTemplate) {
      stepTemplateLiteral(content, n, st);
      continue;
    }
    const ch = content[st.i];
    const next = content[st.i + 1];
    if (isTs && st.templateBraceDepths.length > 0) {
      if (stepTemplateBrace(ch, st)) continue;
    }
    if (
      (ch === "/" && next === "/") ||
      (isWasm && ch === ";" && next === ";")
    ) {
      st.i = hooks.scanLineComment(
        content,
        n,
        isFfi,
        isTs,
        ch === "/" && next === "/",
        st.i,
        pushBlank
      );
      continue;
    }
    if (ch === "/" && next === "*") {
      st.i = hooks.scanBlockComment(
        content,
        n,
        isRustLike,
        isTs,
        st.i,
        pushBlank,
        () => {
          st.sawLineTerminator = true;
        }
      );
      continue;
    }
    if (
      hooks.shouldScanTsRegex(
        isTs,
        ch,
        st.regexAllowed,
        st.sawLineTerminator,
        content,
        st.i
      )
    ) {
      scanTsRegexLiteral(content, n, st);
      continue;
    }
    if (isWasm && ch === "(" && next === ";") {
      scanWasmBlockComment(content, n, st);
      continue;
    }
    if (isRustLike && tryScanRustRawString(content, n, st)) continue;
    if (ch === '"') {
      st.i = hooks.scanDoubleQuote(content, n, isRustLike, st.i, pushBlank);
      st.regexAllowed = false;
      st.prevWasDot = false;
      st.lastKeyword = "";
      st.sawLineTerminator = false;
      continue;
    }
    if (isTs && ch === "`") {
      pushBlank(ch);
      st.i += 1;
      st.inTemplate = true;
      continue;
    }
    if (
      ch === "'" &&
      tryScanSingleQuote(content, n, isRustLike, isTs, target, st)
    ) {
      continue;
    }
    if (isTs) {
      stepTsToken(content, n, st);
      continue;
    }
    if (ch !== undefined) st.out.push(ch);
    st.i += 1;
  }
  return Arr.join("")(st.out);
};

export const lexerOps = {
  containsSymbolInStripped,
  runStripCommentsAndStrings,
  scanTsRegexLiteral,
  scanWasmBlockComment,
  stepTemplateBrace,
  stepTemplateLiteral,
  stepTsToken,
  tryScanRustRawString,
  tryScanSingleQuote,
};
