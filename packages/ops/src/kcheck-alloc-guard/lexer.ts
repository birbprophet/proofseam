import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

export const IDENT_CHAR = /[A-Za-z0-9_]/;
export const IDENT_WORD = /[A-Za-z_][A-Za-z0-9_]*/y;

const CFG_TEST_ATTR = /#\[\s*cfg\s*\(\s*test\s*\)\s*\]/y;
const WHERE_WORD = /\bwhere\b/y;
const DECL_HEADER_WORDS = new Set([
  "fn",
  "struct",
  "enum",
  "trait",
  "impl",
  "type",
  "union",
]);
const DECL_MODIFIER_WORDS = new Set([
  "const",
  "async",
  "unsafe",
  "extern",
  "default",
  "auto",
]);

const maskRange = (chars: Array<string>, from: number, to: number): void => {
  for (let k = from; k < to && k < chars.length; k += 1) {
    if (chars[k] !== "\n") {
      chars[k] = " ";
    }
  }
};

const skipLineComment = (src: string, start: number): number => {
  let i = start + 2;
  while (i < src.length && src[i] !== "\n") {
    i += 1;
  }
  return i;
};

const skipBlockComment = (src: string, start: number): number => {
  let i = start + 2;
  let depth = 1;
  while (i < src.length && depth > 0) {
    if (src[i] === "/" && src[i + 1] === "*") {
      depth += 1;
      i += 2;
      continue;
    }
    if (src[i] === "*" && src[i + 1] === "/") {
      depth -= 1;
      i += 2;
      continue;
    }
    i += 1;
  }
  return i;
};

const skipString = (src: string, start: number): number => {
  let i = start + 1;
  while (i < src.length) {
    const ch = src[i];
    if (ch === "\\") {
      i += 2;
      continue;
    }
    if (ch === '"') {
      return i + 1;
    }
    i += 1;
  }
  return src.length;
};

const rawStringPrefixLen = (src: string, start: number): number | undefined => {
  const prev = start > 0 ? src[start - 1] : undefined;
  if (prev !== undefined && IDENT_CHAR.test(prev)) {
    return undefined;
  }
  if (src[start] === "r") {
    return 1;
  }
  if ((src[start] === "b" || src[start] === "c") && src[start + 1] === "r") {
    return 2;
  }
  return undefined;
};

const skipRawString = (src: string, start: number): number | undefined => {
  const prefixLen = rawStringPrefixLen(src, start);
  if (prefixLen === undefined) {
    return undefined;
  }
  let i = start + prefixLen;
  let hashes = 0;
  while (src[i] === "#") {
    hashes += 1;
    i += 1;
  }
  if (src[i] !== '"') {
    return undefined;
  }
  const close = `"${Str.repeat("#", hashes)}`;
  const end = Str.indexOf(Str.slice(src, i + 1), close);
  return Option.isNone(end) ? src.length : i + 1 + end.value + close.length;
};

const skipCharLiteral = (src: string, start: number): number | undefined => {
  const next = src[start + 1];
  if (next === undefined) {
    return undefined;
  }
  if (next === "\\") {
    let i = start + 2;
    const esc = src[i];
    if (esc === undefined) {
      return undefined;
    }
    if (esc === "x" && src[i + 3] === "'") {
      return i + 4;
    }
    if (esc === "u" && src[i + 1] === "{") {
      i += 2;
      while (i < src.length && src[i] !== "}" && src[i] !== "\n") {
        i += 1;
      }
      if (src[i] === "}" && src[i + 1] === "'") {
        return i + 2;
      }
      return undefined;
    }
    if (src[i + 1] === "'") {
      return i + 2;
    }
    return undefined;
  }
  const cp = Str.codePointAt(src, start + 1);
  if (Option.isNone(cp)) {
    return undefined;
  }
  const width = cp.value > 0xffff ? 2 : 1;
  if (src[start + 1 + width] === "'") {
    return start + 1 + width + 1;
  }
  return undefined;
};

const stripCommentsAndLiterals = (src: string): string => {
  const chars: Array<string> = Arr.makeBy(src.length, (k) => src[k] ?? "");
  let i = 0;
  while (i < src.length) {
    const ch = src[i];
    if (ch === "/" && src[i + 1] === "/") {
      const end = skipLineComment(src, i);
      maskRange(chars, i, end);
      i = end;
      continue;
    }
    if (ch === "/" && src[i + 1] === "*") {
      const end = skipBlockComment(src, i);
      maskRange(chars, i, end);
      i = end;
      continue;
    }
    const rawEnd = skipRawString(src, i);
    if (rawEnd !== undefined) {
      maskRange(chars, i, rawEnd);
      i = rawEnd;
      continue;
    }
    if (ch === '"') {
      const end = skipString(src, i);
      maskRange(chars, i, end);
      i = end;
      continue;
    }
    if (ch === "'") {
      const end = skipCharLiteral(src, i);
      if (end !== undefined) {
        maskRange(chars, i, end);
        i = end;
        continue;
      }
    }
    i += 1;
  }
  return Arr.join(chars, "");
};

const skipWhitespace = (src: string, start: number): number => {
  let i = start;
  while (i < src.length && /\s/.test(src[i] ?? "")) {
    i += 1;
  }
  return i;
};

const skipBalanced = (
  src: string,
  start: number,
  open: string,
  close: string
): number => {
  let depth = 0;
  let i = start;
  while (i < src.length) {
    const c = src[i];
    if (c === open) {
      depth += 1;
    } else if (c === close) {
      depth -= 1;
      if (depth === 0) {
        return i + 1;
      }
    }
    i += 1;
  }
  return src.length;
};

const skipBalancedAngles = (src: string, start: number): number | undefined => {
  if (src[start] !== "<") {
    return undefined;
  }
  let depth = 1;
  let i = start + 1;
  while (i < src.length && depth > 0) {
    const c = src[i];
    if (c === "<") {
      depth += 1;
    } else if (c === ">" && src[i - 1] !== "-" && src[i - 1] !== "=") {
      depth -= 1;
      if (depth === 0) {
        return i + 1;
      }
    }
    i += 1;
  }
  return undefined;
};

const isDeclHeaderStart = (src: string, start: number): boolean => {
  let i = skipWhitespace(src, start);
  while (i < src.length) {
    IDENT_WORD.lastIndex = i;
    const match = IDENT_WORD.exec(src);
    if (match === null) {
      return false;
    }
    const word = match[0];
    i = skipWhitespace(src, match.index + word.length);
    if (word === "pub") {
      if (src[i] === "(") {
        i = skipWhitespace(src, skipBalanced(src, i, "(", ")"));
      }
      continue;
    }
    if (DECL_MODIFIER_WORDS.has(word)) {
      continue;
    }
    return DECL_HEADER_WORDS.has(word);
  }
  return false;
};

const stripCfgTest = (src: string): string => {
  const chars: Array<string> = Arr.makeBy(src.length, (k) => src[k] ?? "");
  let i = 0;
  while (i < src.length) {
    CFG_TEST_ATTR.lastIndex = i;
    const attrMatch = CFG_TEST_ATTR.exec(src);
    if (attrMatch === null) {
      i += 1;
      continue;
    }
    let j = skipWhitespace(src, i + attrMatch[0].length);
    while (Str.startsWith(src, "#[", j)) {
      j = skipWhitespace(src, skipBalanced(src, j + 1, "[", "]"));
    }
    let trackAngles = isDeclHeaderStart(src, j);
    let brace = 0;
    let paren = 0;
    let bracket = 0;
    let angle = 0;
    let sawBrace = false;
    let inWhere = false;
    while (j < src.length) {
      const c = src[j];
      if (
        trackAngles &&
        brace === 0 &&
        paren === 0 &&
        bracket === 0 &&
        angle === 0
      ) {
        WHERE_WORD.lastIndex = j;
        const prev = j > 0 ? src[j - 1] : undefined;
        if (
          (prev === undefined || !IDENT_CHAR.test(prev)) &&
          WHERE_WORD.test(src)
        ) {
          inWhere = true;
          j += "where".length;
          continue;
        }
      }
      if (c === "{") {
        brace += 1;
        sawBrace = true;
        inWhere = false;
        trackAngles = false;
        angle = 0;
      } else if (c === "}") {
        if (brace === 0) {
          break;
        }
        brace -= 1;
        if (sawBrace && brace === 0 && paren === 0 && bracket === 0) {
          j += 1;
          break;
        }
      } else if (c === "(") {
        paren += 1;
      } else if (c === ")") {
        if (paren === 0) {
          break;
        }
        paren -= 1;
      } else if (c === "[") {
        bracket += 1;
      } else if (c === "]") {
        if (bracket === 0) {
          break;
        }
        bracket -= 1;
      } else if (brace === 0 && paren === 0 && bracket === 0) {
        if (c === "=" && src[j + 1] === ">") {
          inWhere = false;
          trackAngles = false;
          angle = 0;
          j += 2;
          continue;
        }
        if (trackAngles && c === "<") {
          angle += 1;
        } else if (
          trackAngles &&
          c === ">" &&
          src[j - 1] !== "-" &&
          src[j - 1] !== "="
        ) {
          if (angle > 0) {
            angle -= 1;
          }
        } else if (c === ";") {
          j += 1;
          break;
        } else if (c === "," && angle === 0 && !inWhere) {
          j += 1;
          break;
        }
      }
      j += 1;
    }
    maskRange(chars, i, j);
    i = j;
  }
  return Arr.join(chars, "");
};

const lineAt = (src: string, index: number): number => {
  let line = 1;
  for (let i = 0; i < index; i += 1) {
    if (src[i] === "\n") {
      line += 1;
    }
  }
  return line;
};

const escapeRegex = (raw: string): string =>
  Str.replace(raw, /[.*+?^${}()|[\]\\]/g, "\\$&");

export const lexerOps = {
  stripCommentsAndLiterals,
  stripCfgTest,
  skipWhitespace,
  skipBalancedAngles,
  lineAt,
  escapeRegex,
};
