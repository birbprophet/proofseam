import * as Option from "effect/Option";
import * as Str from "effect/String";

export interface LeanToken {
  readonly kind: "ident" | "punct" | "number" | "string";
  readonly text: string;
}

export const TOP_LEVEL_DECL_KEYWORDS: ReadonlySet<string> = new Set([
  "theorem",
  "lemma",
  "def",
  "abbrev",
  "structure",
  "inductive",
  "class",
  "instance",
  "axiom",
  "opaque",
  "constant",
  "end",
  "namespace",
  "section",
  "import",
  "open",
  "variable",
  "universe",
  "set_option",
  "attribute",
  "deriving",
  "#check",
  "#eval",
  "#print",
]);

const isIdentStart = (ch: string): boolean =>
  ch !== "λ" && ch !== "Π" && ch !== "Σ" && /[\p{L}_]/u.test(ch);

const isIdentCont = (ch: string): boolean =>
  /[\p{L}\p{M}\p{N}_'!?′″‴\u208A-\u208E\u207A-\u207E]/u.test(ch);

const charAt = (src: string, idx: number): string =>
  Option.getOrElse(Str.charAt(idx)(src), () => "");

const codePointCharAt = (src: string, idx: number): string => {
  const cp = Option.getOrUndefined(Str.codePointAt(idx)(src));
  return cp === undefined ? "" : String.fromCodePoint(cp);
};

const readIdentSegment = (src: string, start: number): number => {
  const n = src.length;
  const ch = codePointCharAt(src, start);
  if (ch === "«") {
    let j = start + 1;
    while (j < n && charAt(src, j) !== "»") j += 1;
    if (j >= n || j === start + 1) return -1;
    return j + 1;
  }
  if (!isIdentStart(ch)) return start;
  let j = start + ch.length;
  while (j < n) {
    const c = codePointCharAt(src, j);
    if (c === "!" && charAt(src, j + 1) === "=") break;
    if (!isIdentCont(c)) break;
    j += c.length;
  }
  return j;
};

export const tokenizeLean = (
  src: string
): { readonly tokens: ReadonlyArray<LeanToken>; readonly ok: boolean } => {
  const tokens: Array<LeanToken> = [];
  let i = 0;
  const n = src.length;
  while (i < n) {
    const ch = codePointCharAt(src, i);
    if (/\s/u.test(ch)) {
      i += ch.length;
      continue;
    }
    if (ch === "-" && charAt(src, i + 1) === "-") {
      i += 2;
      while (i < n && charAt(src, i) !== "\n") i += 1;
      continue;
    }
    if (ch === "/" && charAt(src, i + 1) === "-") {
      let depth = 1;
      i += 2;
      while (i < n && depth > 0) {
        if (charAt(src, i) === "/" && charAt(src, i + 1) === "-") {
          depth += 1;
          i += 2;
        } else if (charAt(src, i) === "-" && charAt(src, i + 1) === "/") {
          depth -= 1;
          i += 2;
        } else {
          i += 1;
        }
      }
      if (depth !== 0) return { tokens, ok: false };
      continue;
    }
    if (ch === '"') {
      const start = i;
      i += 1;
      let closed = false;
      while (i < n) {
        const c = charAt(src, i);
        if (c === "\\") {
          i += 2;
          continue;
        }
        if (c === '"') {
          i += 1;
          closed = true;
          break;
        }
        i += 1;
      }
      if (!closed) return { tokens, ok: false };
      tokens.push({ kind: "string", text: Str.slice(start, i)(src) });
      continue;
    }
    if (/[0-9]/u.test(ch)) {
      const start = i;
      while (i < n && /[0-9a-zA-Z_.]/u.test(charAt(src, i))) i += 1;
      tokens.push({ kind: "number", text: Str.slice(start, i)(src) });
      continue;
    }
    if (ch === "∀" || ch === "∃") {
      tokens.push({ kind: "ident", text: ch });
      i += ch.length;
      continue;
    }
    if (ch === "#" && /[a-z]/u.test(charAt(src, i + 1))) {
      const start = i;
      i += 1;
      while (i < n) {
        const c = codePointCharAt(src, i);
        if (!isIdentCont(c)) break;
        i += c.length;
      }
      tokens.push({ kind: "ident", text: Str.slice(start, i)(src) });
      continue;
    }
    if (ch === "«" || isIdentStart(ch)) {
      const start = i;
      let end = readIdentSegment(src, i);
      if (end < 0) return { tokens, ok: false };
      while (end < n && charAt(src, end) === ".") {
        const nextIdx = end + 1;
        if (nextIdx >= n) break;
        const nextCh = codePointCharAt(src, nextIdx);
        if (nextCh === "«" || isIdentStart(nextCh)) {
          const segEnd = readIdentSegment(src, nextIdx);
          if (segEnd < 0) return { tokens, ok: false };
          end = segEnd;
          continue;
        }
        break;
      }
      tokens.push({ kind: "ident", text: Str.slice(start, end)(src) });
      i = end;
      continue;
    }
    const two = Str.slice(i, i + 2)(src);
    const three = Str.slice(i, i + 3)(src);
    if (three === "<->") {
      tokens.push({ kind: "punct", text: three });
      i += 3;
      continue;
    }
    if (
      two === ":=" ||
      two === "->" ||
      two === "<=" ||
      two === ">=" ||
      two === "!=" ||
      two === "/\\" ||
      two === "\\/" ||
      two === "{{" ||
      two === "}}"
    ) {
      tokens.push({ kind: "punct", text: two });
      i += 2;
      continue;
    }
    tokens.push({ kind: "punct", text: ch });
    i += ch.length;
  }
  return { tokens, ok: true };
};

export const matchClose = ({
  tokens,
  openIdx,
  openText,
  closeText,
}: {
  readonly tokens: ReadonlyArray<LeanToken>;
  readonly openIdx: number;
  readonly openText: string;
  readonly closeText: string;
}): number => {
  let depth = 0;
  for (let i = openIdx; i < tokens.length; i += 1) {
    const t = tokens[i]?.text;
    if (t === openText) depth += 1;
    else if (t === closeText) {
      depth -= 1;
      if (depth === 0) return i;
    }
  }
  return -1;
};

export const closingBracket = (tk: string): string => {
  switch (tk) {
    case "(":
      return ")";
    case "{":
      return "}";
    case "[":
      return "]";
    case "{{":
      return "}}";
    default:
      return "⦄";
  }
};
