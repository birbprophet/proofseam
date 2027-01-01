import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import type {
  AlertStateTransition,
  CacheScopeSeverityClass,
  CacheScopeSign,
  CacheScopeTargetKind,
} from "./cache-scope-key-seam-schema.ts";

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

export const isIdentChar = (ch: string | undefined): boolean =>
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

export const firstCodePoint = (s: string): string | undefined => {
  const cp = codePointNum(s, 0);
  return cp === undefined ? undefined : String.fromCodePoint(cp);
};

export const lastCodePoint = (s: string): string | undefined => {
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

interface LexState {
  readonly content: string;
  readonly n: number;
  readonly isRustLike: boolean;
  readonly isTs: boolean;
  readonly isWasm: boolean;
  readonly stripStrings: boolean;
  readonly out: Array<string>;
  readonly templateBraceDepths: Array<number>;
  readonly parenStack: Array<boolean>;
  inTemplate: boolean;
  regexAllowed: boolean;
  prevWasDot: boolean;
  lastKeyword: string;
  i: number;
}

const createLexState = (
  content: string,
  target: CacheScopeTargetKind,
  stripStrings: boolean
): LexState => ({
  content,
  n: content.length,
  isRustLike: target === "rust" || target === "solana",
  isTs: target === "ts",
  isWasm: target === "wasm",
  stripStrings,
  out: [],
  templateBraceDepths: [],
  parenStack: [],
  inTemplate: false,
  regexAllowed: true,
  prevWasDot: false,
  lastKeyword: "",
  i: 0,
});

const pushBlank = (st: LexState, ch: string | undefined): void => {
  st.out.push(ch === "\n" ? "\n" : " ");
};

const emit = (st: LexState, ch: string | undefined): void => {
  if (st.stripStrings) pushBlank(st, ch);
  else if (ch !== undefined) st.out.push(ch);
};

const stepTemplate = (st: LexState): void => {
  const { content, n } = st;
  const ch = content[st.i];
  if (ch === "\\" && st.i + 1 < n) {
    emit(st, ch);
    if (content[st.i + 1] === "\r" && content[st.i + 2] === "\n") {
      emit(st, "\r");
      emit(st, "\n");
      st.i += 3;
    } else {
      emit(st, content[st.i + 1]);
      st.i += 2;
    }
    return;
  }
  if (ch === "`") {
    emit(st, ch);
    st.i += 1;
    st.inTemplate = false;
    st.regexAllowed = false;
    st.prevWasDot = false;
    st.lastKeyword = "";
    return;
  }
  if (ch === "$" && content[st.i + 1] === "{") {
    emit(st, ch);
    emit(st, content[st.i + 1]);
    st.i += 2;
    st.inTemplate = false;
    st.templateBraceDepths.push(0);
    st.regexAllowed = true;
    st.prevWasDot = false;
    st.lastKeyword = "";
    return;
  }
  emit(st, ch);
  st.i += 1;
};

const scanQuotedString = (st: LexState, quote: '"' | "'"): void => {
  const { content, n } = st;
  if (st.stripStrings) {
    pushBlank(st, quote);
    st.i += 1;
    while (st.i < n) {
      if (content[st.i] === "\\" && st.i + 1 < n) {
        pushBlank(st, content[st.i]);
        pushBlank(st, content[st.i + 1]);
        st.i += 2;
        continue;
      }
      const c = content[st.i];
      pushBlank(st, c);
      st.i += 1;
      if (c === quote) break;
    }
  } else {
    st.out.push(quote);
    st.i += 1;
    while (st.i < n) {
      if (content[st.i] === "\\" && st.i + 1 < n) {
        st.out.push(content[st.i] ?? "", content[st.i + 1] ?? "");
        st.i += 2;
        continue;
      }
      const c = content[st.i] ?? "";
      st.out.push(c);
      st.i += 1;
      if (c === quote) break;
    }
  }
  st.regexAllowed = false;
  st.prevWasDot = false;
  st.lastKeyword = "";
};

const stepNonBlockComment = (st: LexState): void => {
  const { content, n, isRustLike, isTs, isWasm, stripStrings } = st;
  const ch = content[st.i];
  const next = content[st.i + 1];

  if (ch === "/" && next === "/") {
    pushBlank(st, ch);
    pushBlank(st, next);
    st.i += 2;
    while (st.i < n && content[st.i] !== "\n") {
      pushBlank(st, content[st.i]);
      st.i += 1;
    }
    return;
  }

  if (isWasm && ch === ";" && next === ";") {
    pushBlank(st, ch);
    pushBlank(st, next);
    st.i += 2;
    while (st.i < n && content[st.i] !== "\n") {
      pushBlank(st, content[st.i]);
      st.i += 1;
    }
    return;
  }

  if (isWasm && ch === "(" && next === ";") {
    pushBlank(st, ch);
    pushBlank(st, next);
    st.i += 2;
    let depth = 1;
    while (st.i < n && depth > 0) {
      if (content[st.i] === "(" && content[st.i + 1] === ";") {
        pushBlank(st, "(");
        pushBlank(st, ";");
        st.i += 2;
        depth += 1;
      } else if (content[st.i] === ";" && content[st.i + 1] === ")") {
        pushBlank(st, ";");
        pushBlank(st, ")");
        st.i += 2;
        depth -= 1;
      } else {
        pushBlank(st, content[st.i]);
        st.i += 1;
      }
    }
    return;
  }

  if (isRustLike && stripStrings) {
    const prefixOff = rustRawStringPrefixOffset(ch, next);
    if (prefixOff >= 0) {
      const prev = codePointBefore(content, st.i);
      if (!isIdentChar(prev)) {
        let j = st.i + prefixOff + 1;
        let hashes = 0;
        while (j < n && content[j] === "#") {
          hashes += 1;
          j += 1;
        }
        if (content[j] === '"') {
          while (st.i <= j) {
            pushBlank(st, content[st.i]);
            st.i += 1;
          }
          while (st.i < n) {
            if (content[st.i] === '"') {
              let matched = 0;
              while (matched < hashes && content[st.i + 1 + matched] === "#")
                matched += 1;
              if (matched === hashes) {
                for (let k = 0; k <= hashes; k += 1) {
                  pushBlank(st, content[st.i]);
                  st.i += 1;
                }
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
  }

  if (ch === '"') {
    scanQuotedString(st, '"');
    return;
  }

  if (ch === "'" && !isRustLike) {
    scanQuotedString(st, "'");
    return;
  }

  if (isRustLike && ch === "'") {
    if (stripStrings) {
      if (content[st.i + 1] === "\\") {
        pushBlank(st, ch);
        st.i += 1;
        while (st.i < n && content[st.i] !== "'") {
          pushBlank(st, content[st.i]);
          st.i += 1;
        }
        if (st.i < n) {
          pushBlank(st, content[st.i]);
          st.i += 1;
        }
        return;
      }
      if (content[st.i + 2] === "'") {
        pushBlank(st, ch);
        pushBlank(st, content[st.i + 1]);
        pushBlank(st, content[st.i + 2]);
        st.i += 3;
        return;
      }
    }
    st.out.push(ch);
    st.i += 1;
    return;
  }

  if (isTs && ch === "`") {
    emit(st, ch);
    st.i += 1;
    st.inTemplate = true;
    st.regexAllowed = false;
    st.prevWasDot = false;
    st.lastKeyword = "";
    return;
  }

  if (isTs && ch === "/" && st.regexAllowed) {
    emit(st, ch);
    st.i += 1;
    let inClass = false;
    while (st.i < n) {
      const c = content[st.i];
      if (c === "\n") break;
      if (c === "\\" && st.i + 1 < n) {
        emit(st, c);
        emit(st, content[st.i + 1]);
        st.i += 2;
        continue;
      }
      if (c === "[") inClass = true;
      else if (c === "]") inClass = false;
      emit(st, c);
      st.i += 1;
      if (c === "/" && !inClass) break;
    }
    st.regexAllowed = false;
    st.prevWasDot = false;
    st.lastKeyword = "";
    return;
  }

  if (isTs && ch === "{") {
    if (st.templateBraceDepths.length > 0) {
      const top =
        st.templateBraceDepths[st.templateBraceDepths.length - 1] ?? 0;
      st.templateBraceDepths[st.templateBraceDepths.length - 1] = top + 1;
    }
    st.out.push(ch);
    st.i += 1;
    st.regexAllowed = true;
    st.prevWasDot = false;
    st.lastKeyword = "";
    return;
  }

  if (isTs && ch === "}") {
    if (st.templateBraceDepths.length > 0) {
      const top =
        st.templateBraceDepths[st.templateBraceDepths.length - 1] ?? 0;
      if (top === 0) {
        st.templateBraceDepths.pop();
        emit(st, ch);
        st.i += 1;
        st.inTemplate = true;
        return;
      }
      st.templateBraceDepths[st.templateBraceDepths.length - 1] = top - 1;
    }
    st.out.push(ch);
    st.i += 1;
    st.regexAllowed = true;
    st.prevWasDot = false;
    st.lastKeyword = "";
    return;
  }

  if (isTs && ch === "(") {
    st.parenStack.push(
      !st.prevWasDot && TS_CONTROL_HEADER_KEYWORDS.has(st.lastKeyword)
    );
    st.out.push(ch);
    st.i += 1;
    st.regexAllowed = true;
    st.prevWasDot = false;
    st.lastKeyword = "";
    return;
  }

  if (isTs && ch === ")") {
    const isCtrl = st.parenStack.pop() ?? false;
    st.out.push(ch);
    st.i += 1;
    st.regexAllowed = isCtrl;
    st.prevWasDot = false;
    st.lastKeyword = "";
    return;
  }

  if (isTs) {
    if (isLexWhitespace(ch)) {
      if (ch !== undefined) st.out.push(ch);
      st.i += 1;
      return;
    }
    const cp = codePointAt(content, st.i);
    if (cp !== undefined && isIdentChar(cp)) {
      const start = st.i;
      st.i += cp.length;
      while (st.i < n) {
        const nextCp = codePointAt(content, st.i);
        if (nextCp === undefined || !isIdentChar(nextCp)) break;
        st.i += nextCp.length;
      }
      const word = Str.slice(start, st.i)(content);
      st.out.push(word);
      st.regexAllowed = !st.prevWasDot && TS_REGEX_PRECEDING_KEYWORDS.has(word);
      st.lastKeyword = st.prevWasDot ? "" : word;
      st.prevWasDot = false;
      return;
    }
    if (ch === ".") {
      st.out.push(".");
      st.i += 1;
      st.regexAllowed = false;
      st.prevWasDot = next === undefined || next < "0" || next > "9";
      st.lastKeyword = "";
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

const isOppositeSignSeverityPair = (
  a: CacheScopeSeverityClass,
  b: CacheScopeSeverityClass
): boolean =>
  (a === "surplus" && b === "deficit") ||
  (a === "deficit" && b === "surplus") ||
  (a === "positive" && b === "negative") ||
  (a === "negative" && b === "positive");

export const expectedPolaritySign = (
  severity: CacheScopeSeverityClass
): CacheScopeSign | undefined => {
  switch (severity) {
    case "surplus":
    case "positive":
      return "positive";
    case "deficit":
    case "negative":
      return "negative";
    case "zero":
      return "zero";
    case "info":
    case "warn":
    case "error":
    case "critical":
    case "neutral":
    case "ok":
    case "breach":
      return undefined;
  }
};

export const hasUnseparatedOppositeSeverity = (
  transitions: ReadonlyArray<AlertStateTransition>
): boolean => {
  for (let i = 0; i < transitions.length; i += 1) {
    const a = transitions[i];
    if (a === undefined) continue;
    for (let j = i + 1; j < transitions.length; j += 1) {
      const b = transitions[j];
      if (b === undefined) continue;
      if (!isOppositeSignSeverityPair(a.severity, b.severity)) continue;
      if (a.sign === undefined || b.sign === undefined || a.sign === b.sign)
        return true;
    }
  }
  return false;
};

const scanBlockComment = (st: LexState): void => {
  const { content, n, isRustLike } = st;
  pushBlank(st, content[st.i]);
  pushBlank(st, content[st.i + 1]);
  st.i += 2;
  let depth = 1;
  while (st.i < n && depth > 0) {
    if (isRustLike && content[st.i] === "/" && content[st.i + 1] === "*") {
      pushBlank(st, "/");
      pushBlank(st, "*");
      st.i += 2;
      depth += 1;
    } else if (content[st.i] === "*" && content[st.i + 1] === "/") {
      pushBlank(st, "*");
      pushBlank(st, "/");
      st.i += 2;
      depth -= 1;
    } else {
      pushBlank(st, content[st.i]);
      st.i += 1;
    }
  }
};

const msg = {
  dupPh: (id: string, ph: string) =>
    `Template in ${id} duplicates placeholder \${${ph}}`,
  omitDim: (id: string, dim: string, scopeId: string) =>
    `Entry ${id} omits required discriminator ${dim} for scope ${scopeId}`,
  hardcodedDim: (id: string, dim: string) =>
    `Entry ${id} hardcodes required discriminator ${dim} to a constant literal`,
  emptyCache: (id: string) =>
    `Cache key entry ${id} declares no key components`,
  emptyTrans: (id: string) =>
    `Alert dedup entry ${id} declares an empty stateTransitions array`,
  unresolvedSrc: (path: string, id: string) =>
    `Source file ${path} for ${id} is missing or unreadable`,
  unwiredBuilder: (sym: string, path: string) =>
    `Builder symbol ${sym} is not present in ${path}`,
  forbiddenLit: (lit: string, path: string) =>
    `Forbidden hardcoded literal ${lit} found in ${path}`,
};

export const cacheScopeLexOps = {
  hasTrailingUnicodeEscape,
  codePointBefore,
  codePointAt,
  createLexState,
  scanBlockComment,
  stepTemplate,
  stepNonBlockComment,
  isOppositeSignSeverityPair,
  msg,
};
