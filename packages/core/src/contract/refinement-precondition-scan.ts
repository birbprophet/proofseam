import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import {
  type RefinementPreconditionFinding,
  type RefinementTargetKind,
} from "./refinement-precondition-schema.ts";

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
]);

const TS_CONTROL_HEADER_KEYWORDS: ReadonlySet<string> = new Set([
  "if",
  "while",
  "for",
  "with",
]);

const isIdentChar = (ch: string | undefined): boolean =>
  ch !== undefined && IDENT_CHAR_RE.test(ch);

const isAsciiHex = (ch: string | undefined): boolean =>
  ch !== undefined &&
  ((ch >= "0" && ch <= "9") ||
    (ch >= "a" && ch <= "f") ||
    (ch >= "A" && ch <= "F"));

const isLexWhitespace = (ch: string | undefined): boolean =>
  ch === " " ||
  ch === "\t" ||
  ch === "\r" ||
  ch === "\n" ||
  ch === "\v" ||
  ch === "\f" ||
  ch === "\u00a0" ||
  ch === "\ufeff";

const hasTrailingUnicodeEscape = (s: string, pos: number): boolean => {
  if (pos >= 6 && s[pos - 6] === "\\" && s[pos - 5] === "u") {
    if (
      isAsciiHex(s[pos - 4]) &&
      isAsciiHex(s[pos - 3]) &&
      isAsciiHex(s[pos - 2]) &&
      isAsciiHex(s[pos - 1])
    ) {
      return true;
    }
  }
  if (pos >= 4 && s[pos - 1] === "}") {
    let j = pos - 2;
    let hexCount = 0;
    while (j >= 0 && isAsciiHex(s[j])) {
      hexCount += 1;
      j -= 1;
    }
    if (
      hexCount > 0 &&
      j >= 2 &&
      s[j] === "{" &&
      s[j - 1] === "u" &&
      s[j - 2] === "\\"
    ) {
      return true;
    }
  }
  return false;
};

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

interface StripState {
  readonly out: Array<string>;
  readonly content: string;
  readonly n: number;
  readonly target: RefinementTargetKind;
  readonly isRustLike: boolean;
  readonly isTs: boolean;
  readonly isWasm: boolean;
  readonly templateBraceDepths: Array<number>;
  readonly parenStack: Array<boolean>;
  inTemplate: boolean;
  regexAllowed: boolean;
  prevWasDot: boolean;
  lastKeyword: string;
  i: number;
}

const createStripState = (
  content: string,
  target: RefinementTargetKind
): StripState => ({
  out: [],
  content,
  n: content.length,
  target,
  isRustLike: target === "rust" || target === "solana",
  isTs: target === "ts",
  isWasm: target === "wasm",
  templateBraceDepths: [],
  parenStack: [],
  inTemplate: false,
  regexAllowed: true,
  prevWasDot: false,
  lastKeyword: "",
  i: 0,
});

const pushBlank = (st: StripState, ch: string | undefined): void => {
  st.out.push(ch === "\n" ? "\n" : " ");
};

const consumeTsRegex = (st: StripState): void => {
  const { content, n } = st;
  pushBlank(st, content[st.i]);
  st.i += 1;
  let inCharClass = false;
  while (st.i < n) {
    const c = content[st.i];
    if (c === "\\" && st.i + 1 < n) {
      const esc = content[st.i + 1];
      if (esc === "\n" || esc === "\r" || esc === "\u2028" || esc === "\u2029")
        break;
      pushBlank(st, c);
      pushBlank(st, esc);
      st.i += 2;
      continue;
    }
    if (c === "\n" || c === "\r" || c === "\u2028" || c === "\u2029") {
      pushBlank(st, c);
      st.i += 1;
      break;
    }
    if (inCharClass) {
      if (c === "]") inCharClass = false;
      pushBlank(st, c);
      st.i += 1;
      continue;
    }
    if (c === "[") {
      inCharClass = true;
      pushBlank(st, c);
      st.i += 1;
      continue;
    }
    if (c === "/") {
      pushBlank(st, c);
      st.i += 1;
      while (st.i < n && isIdentChar(codePointAt(content, st.i))) {
        const cp = codePointNum(content, st.i);
        const cpLen = cp !== undefined && cp > 0xffff ? 2 : 1;
        for (let k = 0; k < cpLen; k += 1) pushBlank(st, content[st.i + k]);
        st.i += cpLen;
      }
      break;
    }
    pushBlank(st, c);
    st.i += 1;
  }
  st.regexAllowed = false;
  st.prevWasDot = false;
  st.lastKeyword = "";
};

const stepBeforeRegex = (st: StripState): boolean => {
  const { content, n, isRustLike, isTs, isWasm } = st;
  if (st.inTemplate) {
    const ch = content[st.i];
    if (ch === "\\" && st.i + 1 < n) {
      pushBlank(st, ch);
      if (content[st.i + 1] === "\r" && content[st.i + 2] === "\n") {
        pushBlank(st, "\r");
        pushBlank(st, "\n");
        st.i += 3;
      } else {
        pushBlank(st, content[st.i + 1]);
        st.i += 2;
      }
      return true;
    }
    if (ch === "`") {
      pushBlank(st, ch);
      st.i += 1;
      st.inTemplate = false;
      st.regexAllowed = false;
      st.prevWasDot = false;
      st.lastKeyword = "";
      return true;
    }
    if (ch === "$" && content[st.i + 1] === "{") {
      pushBlank(st, ch);
      pushBlank(st, content[st.i + 1]);
      st.i += 2;
      st.templateBraceDepths.push(0);
      st.inTemplate = false;
      st.regexAllowed = true;
      st.prevWasDot = false;
      st.lastKeyword = "";
      return true;
    }
    pushBlank(st, ch);
    st.i += 1;
    return true;
  }
  const ch = content[st.i];
  const next = content[st.i + 1];
  if (isTs && st.templateBraceDepths.length > 0) {
    if (ch === "{") {
      const lastIdx = st.templateBraceDepths.length - 1;
      const depth = st.templateBraceDepths[lastIdx];
      if (depth !== undefined) st.templateBraceDepths[lastIdx] = depth + 1;
      st.out.push("{");
      st.i += 1;
      st.regexAllowed = true;
      st.prevWasDot = false;
      st.lastKeyword = "";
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
        return true;
      }
      st.templateBraceDepths.pop();
      pushBlank(st, ch);
      st.i += 1;
      st.inTemplate = true;
      return true;
    }
  }
  if (
    (ch === "/" && next === "/") ||
    (isWasm && ch === ";" && next === ";")
  ) {
    pushBlank(st, ch);
    pushBlank(st, next);
    st.i += 2;
    while (st.i < n && content[st.i] !== "\n" && content[st.i] !== "\r") {
      pushBlank(st, content[st.i]);
      st.i += 1;
    }
    return true;
  }
  if (ch === "/" && next === "*") {
    pushBlank(st, ch);
    pushBlank(st, next);
    st.i += 2;
    let depth = 1;
    while (st.i < n && depth > 0) {
      if (isRustLike && content[st.i] === "/" && content[st.i + 1] === "*") {
        depth += 1;
        pushBlank(st, content[st.i]);
        pushBlank(st, content[st.i + 1]);
        st.i += 2;
      } else if (content[st.i] === "*" && content[st.i + 1] === "/") {
        depth -= 1;
        pushBlank(st, content[st.i]);
        pushBlank(st, content[st.i + 1]);
        st.i += 2;
      } else {
        pushBlank(st, content[st.i]);
        st.i += 1;
      }
    }
    return true;
  }
  return false;
};

const stepAfterRegex = (st: StripState): void => {
  const { content, n, isRustLike, isTs, isWasm, target } = st;
  const ch = content[st.i];
  const next = content[st.i + 1];
  if (isWasm && ch === "(" && next === ";") {
    pushBlank(st, ch);
    pushBlank(st, next);
    st.i += 2;
    let depth = 1;
    while (st.i < n && depth > 0) {
      if (content[st.i] === "(" && content[st.i + 1] === ";") {
        depth += 1;
        pushBlank(st, content[st.i]);
        pushBlank(st, content[st.i + 1]);
        st.i += 2;
      } else if (content[st.i] === ";" && content[st.i + 1] === ")") {
        depth -= 1;
        pushBlank(st, content[st.i]);
        pushBlank(st, content[st.i + 1]);
        st.i += 2;
      } else {
        pushBlank(st, content[st.i]);
        st.i += 1;
      }
    }
    return;
  }
  if (isRustLike && !isIdentChar(codePointBefore(content, st.i))) {
    const rOffset = rustRawStringPrefixOffset(ch, next);
    if (rOffset >= 0) {
      let j = st.i + rOffset + 1;
      let hashes = 0;
      while (j < n && content[j] === "#") {
        hashes += 1;
        j += 1;
      }
      if (j < n && content[j] === '"') {
        while (st.i <= j) {
          pushBlank(st, content[st.i]);
          st.i += 1;
        }
        while (st.i < n) {
          if (content[st.i] === '"') {
            let k = 0;
            while (k < hashes && content[st.i + 1 + k] === "#") k += 1;
            if (k === hashes) {
              for (let m = 0; m <= hashes; m += 1)
                pushBlank(st, content[st.i + m]);
              st.i += hashes + 1;
              break;
            }
          }
          pushBlank(st, content[st.i]);
          st.i += 1;
        }
        return;
      }
    }
  }
  if (ch === '"') {
    pushBlank(st, ch);
    st.i += 1;
    while (st.i < n) {
      const c = content[st.i];
      if (c === "\\" && st.i + 1 < n) {
        pushBlank(st, c);
        if (content[st.i + 1] === "\r" && content[st.i + 2] === "\n") {
          pushBlank(st, "\r");
          pushBlank(st, "\n");
          st.i += 3;
        } else {
          pushBlank(st, content[st.i + 1]);
          st.i += 2;
        }
        continue;
      }
      if (c === '"') {
        pushBlank(st, c);
        st.i += 1;
        break;
      }
      if (!isRustLike && (c === "\n" || c === "\r")) {
        pushBlank(st, c);
        st.i += 1;
        break;
      }
      pushBlank(st, c);
      st.i += 1;
    }
    st.regexAllowed = false;
    st.prevWasDot = false;
    st.lastKeyword = "";
    return;
  }
  if (isTs && ch === "`") {
    pushBlank(st, ch);
    st.i += 1;
    st.inTemplate = true;
    return;
  }
  if (ch === "'") {
    if (isRustLike) {
      if (next === "\\") {
        let j = st.i + 2;
        while (
          j < n &&
          j - st.i <= 16 &&
          content[j] !== "'" &&
          content[j] !== "\n"
        )
          j += 1;
        if (j < n && content[j] === "'") {
          while (st.i <= j) {
            pushBlank(st, content[st.i]);
            st.i += 1;
          }
          return;
        }
      } else if (st.i + 1 < n && next !== "\n" && next !== "'") {
        const cp = codePointNum(content, st.i + 1);
        const cpLen = cp !== undefined && cp > 0xffff ? 2 : 1;
        if (content[st.i + 1 + cpLen] === "'") {
          const endIdx = st.i + 1 + cpLen;
          while (st.i <= endIdx) {
            pushBlank(st, content[st.i]);
            st.i += 1;
          }
          return;
        }
      }
      st.out.push("'");
      st.i += 1;
      return;
    }
    if (isTs || target === "ffi") {
      pushBlank(st, ch);
      st.i += 1;
      while (st.i < n) {
        const c = content[st.i];
        if (c === "\\" && st.i + 1 < n) {
          pushBlank(st, c);
          if (content[st.i + 1] === "\r" && content[st.i + 2] === "\n") {
            pushBlank(st, "\r");
            pushBlank(st, "\n");
            st.i += 3;
          } else {
            pushBlank(st, content[st.i + 1]);
            st.i += 2;
          }
          continue;
        }
        if (c === "'" || c === "\n" || c === "\r") {
          pushBlank(st, c);
          st.i += 1;
          break;
        }
        pushBlank(st, c);
        st.i += 1;
      }
      st.regexAllowed = false;
      st.prevWasDot = false;
      st.lastKeyword = "";
      return;
    }
  }
  if (isTs) {
    if (isLexWhitespace(ch)) {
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
      return;
    }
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
    return;
  }
  if (ch !== undefined) st.out.push(ch);
  st.i += 1;
};

const finishStrip = (st: StripState): string => Arr.join("")(st.out);

const pushViolation = (
  violations: Array<RefinementPreconditionFinding>,
  finding: RefinementPreconditionFinding
): void => {
  violations.push(finding);
};

export const refinementScanOps = {
  isIdentChar,
  hasTrailingUnicodeEscape,
  firstCodePoint,
  lastCodePoint,
  codePointBefore,
  codePointAt,
  createStripState,
  stepBeforeRegex,
  consumeTsRegex,
  stepAfterRegex,
  finishStrip,
  pushViolation,
};
