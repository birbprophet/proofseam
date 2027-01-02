import * as Str from "effect/String";

const MAX_PARSE_NESTING_DEPTH = 1_024;
const EXPR_BRACE_KEYWORDS = new Set([
  "await",
  "case",
  "default",
  "delete",
  "in",
  "instanceof",
  "new",
  "of",
  "return",
  "throw",
  "typeof",
  "void",
  "yield",
]);
const REGEX_KEYWORDS = new Set([
  ...EXPR_BRACE_KEYWORDS,
  "do",
  "else",
  "export",
]);
const REGEX_AFTER_PAREN = new Set(["for", "if", "while", "with"]);

const isIdentStart = (ch: string): boolean =>
  (ch >= "a" && ch <= "z") ||
  (ch >= "A" && ch <= "Z") ||
  ch === "_" ||
  ch === "$";

const isIdentPart = (ch: string): boolean =>
  isIdentStart(ch) || (ch >= "0" && ch <= "9");

const isLineTerm = (ch: string): boolean =>
  ch === "\n" || ch === "\r" || ch === "\u2028" || ch === "\u2029";

const isSpace = (ch: string): boolean =>
  ch === " " || ch === "\t" || ch === "\f" || ch === "\v" || isLineTerm(ch);

const scanQuoted = (src: string, start: number, quote: string): number => {
  const n = src.length;
  let i = start + 1;
  while (i < n) {
    const ch = src[i] ?? "";
    if (ch === "\\") {
      i += src[i + 1] === "\r" && src[i + 2] === "\n" ? 3 : 2;
      continue;
    }
    if (ch === quote) return i + 1;
    if (ch === "\n" || ch === "\r") return i;
    i += 1;
  }
  return n;
};

interface RegexScan {
  readonly end: number;
  readonly hasV: boolean;
  readonly exceeded: boolean;
  readonly sawNestedBracket: boolean;
}

const scanRegexMode = (
  src: string,
  start: number,
  depth: number,
  vMode: boolean
): RegexScan | null => {
  const n = src.length;
  let i = start + 1;
  let inClass = false;
  let parenDepth = 0;
  let braceDepth = 0;
  let bracketDepth = 0;
  let exceeded = false;
  let sawNestedBracket = false;
  const noteDepth = (): void => {
    if (
      depth + parenDepth + braceDepth + bracketDepth >
      MAX_PARSE_NESTING_DEPTH
    )
      exceeded = true;
  };
  while (i < n) {
    const ch = src[i] ?? "";
    if (isLineTerm(ch)) return null;
    if (ch === "\\") {
      const next = src[i + 1] ?? "";
      if (i + 1 >= n || isLineTerm(next)) return null;
      i += 2;
      continue;
    }
    if (ch === "[") {
      if (inClass) {
        sawNestedBracket = true;
        if (vMode) {
          bracketDepth += 1;
          noteDepth();
        }
      } else {
        inClass = true;
        bracketDepth = 1;
        noteDepth();
      }
    } else if (ch === "]") {
      if (vMode) {
        if (bracketDepth > 0) bracketDepth -= 1;
        inClass = bracketDepth > 0;
      } else {
        bracketDepth = 0;
        inClass = false;
      }
    } else if (!inClass) {
      if (ch === "(") {
        parenDepth += 1;
        noteDepth();
      } else if (ch === ")") {
        if (parenDepth > 0) parenDepth -= 1;
      } else if (ch === "{") {
        braceDepth += 1;
        noteDepth();
      } else if (ch === "}") {
        if (braceDepth > 0) braceDepth -= 1;
      } else if (ch === "/") {
        i += 1;
        let hasV = false;
        while (i < n && isIdentStart(src[i] ?? "")) {
          if (src[i] === "v") hasV = true;
          i += 1;
        }
        return { end: i, hasV, exceeded, sawNestedBracket };
      }
    }
    i += 1;
  }
  return null;
};

const scanRegex = (src: string, start: number, depth: number): number => {
  const nonVScan = scanRegexMode(src, start, depth, false);
  if (nonVScan === null) return -1;
  if (!nonVScan.hasV || !nonVScan.sawNestedBracket) {
    if (nonVScan.exceeded)
      throw new Error("Maximum syntax nesting depth exceeded");
    return nonVScan.end;
  }
  const vScan = scanRegexMode(src, start, depth, true);
  if (vScan !== null) {
    if (vScan.exceeded)
      throw new Error("Maximum syntax nesting depth exceeded");
    return vScan.end;
  }
  if (nonVScan.exceeded)
    throw new Error("Maximum syntax nesting depth exceeded");
  return nonVScan.end;
};

export const assertParseDelimiterDepth = (source: string): void => {
  const n = source.length;
  let i = source[0] === "#" && source[1] === "!" ? 2 : 0;
  if (i === 2) {
    while (i < n && !isLineTerm(source[i] ?? "")) i += 1;
  }
  let depth = 0;
  let canRegex = true;
  let exprBrace = false;
  let afterDot = false;
  let prevWord = "";
  const templateDepths: Array<number> = [];
  const parenRegexAfter: Array<boolean> = [];
  const braceIsExpr: Array<boolean> = [];
  const pendingExprBodyDepths: Array<number> = [];
  let inTemplate = false;
  while (i < n) {
    if (inTemplate) {
      const ch = source[i] ?? "";
      if (ch === "\\") {
        i += source[i + 1] === "\r" && source[i + 2] === "\n" ? 3 : 2;
        continue;
      }
      if (ch === "`") {
        inTemplate = false;
        canRegex = false;
        exprBrace = false;
        afterDot = false;
        prevWord = "";
        i += 1;
        continue;
      }
      if (ch === "$" && source[i + 1] === "{") {
        templateDepths.push(depth);
        depth += 1;
        if (depth > MAX_PARSE_NESTING_DEPTH)
          throw new Error("Maximum syntax nesting depth exceeded");
        inTemplate = false;
        canRegex = true;
        exprBrace = true;
        afterDot = false;
        prevWord = "";
        i += 2;
        continue;
      }
      i += 1;
      continue;
    }
    const ch = source[i] ?? "";
    if (isSpace(ch)) {
      i += 1;
      continue;
    }
    if (ch === "/") {
      const next = source[i + 1] ?? "";
      if (next === "/") {
        i += 2;
        while (i < n && !isLineTerm(source[i] ?? "")) i += 1;
        continue;
      }
      if (next === "*") {
        i += 2;
        while (i + 1 < n && !(source[i] === "*" && source[i + 1] === "/"))
          i += 1;
        i = i + 1 < n ? i + 2 : n;
        continue;
      }
      if (canRegex) {
        const end = scanRegex(source, i, depth);
        if (end !== -1) {
          i = end;
          canRegex = false;
          exprBrace = false;
          afterDot = false;
          prevWord = "";
          continue;
        }
      }
      canRegex = true;
      exprBrace = true;
      afterDot = false;
      prevWord = "";
      i += 1;
      continue;
    }
    if (ch === '"' || ch === "'") {
      i = scanQuoted(source, i, ch);
      canRegex = false;
      exprBrace = false;
      afterDot = false;
      prevWord = "";
      continue;
    }
    if (ch === "`") {
      inTemplate = true;
      i += 1;
      continue;
    }
    if (ch === "(" || ch === "[" || ch === "{") {
      if (ch === "{") {
        let isExpr = exprBrace;
        if (!isExpr && pendingExprBodyDepths.at(-1) === depth) {
          pendingExprBodyDepths.pop();
          isExpr = true;
        }
        braceIsExpr.push(isExpr);
      } else if (ch === "(") {
        parenRegexAfter.push(REGEX_AFTER_PAREN.has(prevWord));
      }
      depth += 1;
      if (depth > MAX_PARSE_NESTING_DEPTH)
        throw new Error("Maximum syntax nesting depth exceeded");
      canRegex = true;
      exprBrace = ch !== "{";
      afterDot = false;
      prevWord = "";
      i += 1;
      continue;
    }
    if (ch === ")" || ch === "]" || ch === "}") {
      if (depth > 0) depth -= 1;
      while ((pendingExprBodyDepths.at(-1) ?? -1) > depth)
        pendingExprBodyDepths.pop();
      if (ch === "}" && templateDepths.at(-1) === depth) {
        templateDepths.pop();
        inTemplate = true;
        i += 1;
        continue;
      }
      if (ch === ")") canRegex = parenRegexAfter.pop() ?? false;
      else if (ch === "}") canRegex = !(braceIsExpr.pop() ?? false);
      else canRegex = false;
      exprBrace = false;
      afterDot = false;
      prevWord = "";
      i += 1;
      continue;
    }
    if (isIdentStart(ch)) {
      const start = i;
      i += 1;
      while (i < n && isIdentPart(source[i] ?? "")) i += 1;
      const word = Str.slice(start, i)(source);
      if (!afterDot && exprBrace && (word === "function" || word === "class"))
        pendingExprBodyDepths.push(depth);
      canRegex = !afterDot && REGEX_KEYWORDS.has(word);
      exprBrace =
        !afterDot &&
        (EXPR_BRACE_KEYWORDS.has(word) || (exprBrace && word === "async"));
      prevWord = afterDot ? "" : word;
      afterDot = false;
      continue;
    }
    if (ch >= "0" && ch <= "9") {
      i += 1;
      while (i < n && (isIdentPart(source[i] ?? "") || source[i] === "."))
        i += 1;
      canRegex = false;
      exprBrace = false;
      afterDot = false;
      prevWord = "";
      continue;
    }
    if ((ch === "+" || ch === "-") && source[i + 1] === ch) {
      i += 2;
      exprBrace = false;
      afterDot = false;
      prevWord = "";
      continue;
    }
    if (ch === "=" && source[i + 1] === ">") {
      i += 2;
      canRegex = true;
      exprBrace = false;
      afterDot = false;
      prevWord = "";
      continue;
    }
    if (ch === ";") {
      while ((pendingExprBodyDepths.at(-1) ?? -1) >= depth)
        pendingExprBodyDepths.pop();
    }
    afterDot = ch === ".";
    canRegex = !afterDot;
    exprBrace = !afterDot && ch !== ";";
    prevWord = "";
    i += 1;
  }
};
