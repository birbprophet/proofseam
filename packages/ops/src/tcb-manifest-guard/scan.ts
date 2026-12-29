import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import { MARKERS, type TcbLanguage, type TcbMarker } from "./schema.ts";

const IDENT_CHAR = /[A-Za-z0-9_]/u;
const LEAN_IDENT_OR_PRIME = /[A-Za-z0-9_']/u;

const maskRange = (chars: Array<string>, from: number, to: number): void => {
  for (let i = from; i < to && i < chars.length; i += 1) {
    if (chars[i] !== "\n") {
      chars[i] = " ";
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

const skipNestedBlockComment = (
  src: string,
  start: number,
  openFirst: string,
  openSecond: string,
  closeFirst: string,
  closeSecond: string
): number => {
  let i = start + 2;
  let depth = 1;
  while (i < src.length && depth > 0) {
    if (src[i] === openFirst && src[i + 1] === openSecond) {
      depth += 1;
      i += 2;
      continue;
    }
    if (src[i] === closeFirst && src[i + 1] === closeSecond) {
      depth -= 1;
      i += 2;
      continue;
    }
    i += 1;
  }
  return i;
};

const skipQuotedString = (
  src: string,
  start: number,
  quote: string
): number => {
  let i = start + 1;
  while (i < src.length) {
    const ch = src[i];
    if (ch === "\\") {
      i += 2;
      continue;
    }
    if (ch === quote) {
      return i + 1;
    }
    i += 1;
  }
  return src.length;
};

const skipCharLiteral = (src: string, start: number): number | undefined => {
  const next = src[start + 1];
  if (next === undefined || next === "\n") {
    return undefined;
  }
  if (next === "\\") {
    let i = start + 2;
    const esc = src[i];
    if (esc === undefined || esc === "\n") {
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
      return src[i] === "}" && src[i + 1] === "'" ? i + 2 : undefined;
    }
    return src[i + 1] === "'" ? i + 2 : undefined;
  }
  return src[start + 2] === "'" ? start + 3 : undefined;
};

const rustRawStringPrefixLen = (
  src: string,
  start: number
): number | undefined => {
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

const skipRustRawString = (src: string, start: number): number | undefined => {
  const prefixLen = rustRawStringPrefixLen(src, start);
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

const isLeanInterpolatedStart = (src: string, start: number): boolean => {
  const prev = start > 0 ? src[start - 1] : undefined;
  if (prev !== undefined && LEAN_IDENT_OR_PRIME.test(prev)) {
    return false;
  }
  const ch = src[start];
  return (
    (ch === "s" || ch === "f" || ch === "m") &&
    src[start + 1] === "!" &&
    src[start + 2] === '"'
  );
};

const isLeanRawStringStart = (
  src: string,
  start: number
): number | undefined => {
  const prev = start > 0 ? src[start - 1] : undefined;
  if (prev !== undefined && LEAN_IDENT_OR_PRIME.test(prev)) {
    return undefined;
  }
  if (src[start] !== "r") {
    return undefined;
  }
  let i = start + 1;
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

const maskLean = (src: string): string => {
  const chars = Str.split("")(src);

  const scan = (
    start: number,
    stopAtBrace: boolean,
    initialDepth: number
  ): number => {
    let i = start;
    let braceDepth = initialDepth;

    const scanInterpolated = (openQuote: number): number => {
      maskRange(chars, openQuote, openQuote + 1);
      let j = openQuote + 1;
      while (j < src.length) {
        const ch = src[j];
        if (ch === "\\") {
          const end = Math.min(j + 2, src.length);
          maskRange(chars, j, end);
          j = end;
          continue;
        }
        if (ch === '"') {
          maskRange(chars, j, j + 1);
          return j + 1;
        }
        if (ch === "{") {
          maskRange(chars, j, j + 1);
          j = scan(j + 1, true, 1);
          continue;
        }
        if (chars[j] !== "\n") {
          chars[j] = " ";
        }
        j += 1;
      }
      return src.length;
    };

    while (i < src.length) {
      const ch = src[i];
      if (stopAtBrace) {
        if (ch === "{") {
          braceDepth += 1;
          i += 1;
          continue;
        }
        if (ch === "}") {
          braceDepth -= 1;
          if (braceDepth === 0) {
            maskRange(chars, i, i + 1);
            return i + 1;
          }
          i += 1;
          continue;
        }
      }
      if (ch === "-" && src[i + 1] === "-") {
        const end = skipLineComment(src, i);
        maskRange(chars, i, end);
        i = end;
        continue;
      }
      if (ch === "/" && src[i + 1] === "-") {
        const end = skipNestedBlockComment(src, i, "/", "-", "-", "/");
        maskRange(chars, i, end);
        i = end;
        continue;
      }
      if (isLeanInterpolatedStart(src, i)) {
        maskRange(chars, i, i + 2);
        i = scanInterpolated(i + 2);
        continue;
      }
      const rawEnd = isLeanRawStringStart(src, i);
      if (rawEnd !== undefined) {
        maskRange(chars, i, rawEnd);
        i = rawEnd;
        continue;
      }
      if (ch === '"') {
        const end = skipQuotedString(src, i, '"');
        maskRange(chars, i, end);
        i = end;
        continue;
      }
      if (ch === "'") {
        const prev = i > 0 ? src[i - 1] : undefined;
        if (prev === undefined || !LEAN_IDENT_OR_PRIME.test(prev)) {
          const end = skipCharLiteral(src, i);
          if (end !== undefined) {
            maskRange(chars, i, end);
            i = end;
            continue;
          }
        }
      }
      i += 1;
    }
    return i;
  };

  scan(0, false, 0);
  return Arr.join(chars, "");
};

const maskRust = (src: string): string => {
  const chars = Str.split("")(src);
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
      const end = skipNestedBlockComment(src, i, "/", "*", "*", "/");
      maskRange(chars, i, end);
      i = end;
      continue;
    }
    const rawEnd = skipRustRawString(src, i);
    if (rawEnd !== undefined) {
      maskRange(chars, i, rawEnd);
      i = rawEnd;
      continue;
    }
    if (
      (ch === "b" || ch === "c") &&
      src[i + 1] === '"' &&
      (i === 0 || !IDENT_CHAR.test(src[i - 1] ?? ""))
    ) {
      const end = skipQuotedString(src, i + 1, '"');
      maskRange(chars, i, end);
      i = end;
      continue;
    }
    if (ch === '"') {
      const end = skipQuotedString(src, i, '"');
      maskRange(chars, i, end);
      i = end;
      continue;
    }
    if (
      ch === "b" &&
      src[i + 1] === "'" &&
      (i === 0 || !IDENT_CHAR.test(src[i - 1] ?? ""))
    ) {
      const end = skipCharLiteral(src, i + 1);
      if (end !== undefined) {
        maskRange(chars, i, end);
        i = end;
        continue;
      }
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

const TS_REGEX_KEYWORDS: ReadonlySet<string> = new Set([
  "return",
  "throw",
  "case",
  "default",
  "do",
  "else",
  "in",
  "instanceof",
  "typeof",
  "void",
  "delete",
  "new",
  "await",
  "yield",
  "of",
]);

const skipTsRegex = (src: string, start: number): number | undefined => {
  let i = start + 1;
  let inClass = false;
  while (i < src.length) {
    const ch = src[i];
    if (ch === "\n") {
      return undefined;
    }
    if (ch === "\\") {
      i += 2;
      continue;
    }
    if (ch === "[") {
      inClass = true;
      i += 1;
      continue;
    }
    if (ch === "]") {
      inClass = false;
      i += 1;
      continue;
    }
    if (ch === "/" && !inClass) {
      i += 1;
      while (i < src.length && /[a-z]/u.test(src[i] ?? "")) {
        i += 1;
      }
      return i;
    }
    i += 1;
  }
  return undefined;
};

const maskTs = (src: string): string => {
  const chars = Str.split("")(src);

  const scan = (start: number, stopAtBrace: boolean): number => {
    let i = start;
    let braceDepth = stopAtBrace ? 1 : 0;
    let allowRegex = true;

    const scanTemplate = (openTick: number): number => {
      maskRange(chars, openTick, openTick + 1);
      let j = openTick + 1;
      while (j < src.length) {
        const ch = src[j];
        if (ch === "\\") {
          const end = Math.min(j + 2, src.length);
          maskRange(chars, j, end);
          j = end;
          continue;
        }
        if (ch === "`") {
          maskRange(chars, j, j + 1);
          return j + 1;
        }
        if (ch === "$" && src[j + 1] === "{") {
          maskRange(chars, j, j + 2);
          j = scan(j + 2, true);
          continue;
        }
        if (chars[j] !== "\n") {
          chars[j] = " ";
        }
        j += 1;
      }
      return src.length;
    };

    while (i < src.length) {
      const ch = src[i];
      if (ch === " " || ch === "\t" || ch === "\r" || ch === "\n") {
        i += 1;
        continue;
      }
      if (ch === "/" && src[i + 1] === "/") {
        const end = skipLineComment(src, i);
        maskRange(chars, i, end);
        i = end;
        continue;
      }
      if (ch === "/" && src[i + 1] === "*") {
        const close = Str.indexOf(Str.slice(src, i + 2), "*/");
        const end = Option.isNone(close) ? src.length : i + 2 + close.value + 2;
        maskRange(chars, i, end);
        i = end;
        continue;
      }
      if (ch === "'" || ch === '"') {
        const end = skipQuotedString(src, i, ch);
        maskRange(chars, i, end);
        i = end;
        allowRegex = false;
        continue;
      }
      if (ch === "`") {
        i = scanTemplate(i);
        allowRegex = false;
        continue;
      }
      if (ch === "/" && allowRegex) {
        const end = skipTsRegex(src, i);
        if (end !== undefined) {
          maskRange(chars, i, end);
          i = end;
          allowRegex = false;
          continue;
        }
      }
      if (ch === "{") {
        if (stopAtBrace) {
          braceDepth += 1;
        }
        allowRegex = true;
        i += 1;
        continue;
      }
      if (ch === "}") {
        if (stopAtBrace) {
          braceDepth -= 1;
          if (braceDepth === 0) {
            maskRange(chars, i, i + 1);
            return i + 1;
          }
        }
        allowRegex = true;
        i += 1;
        continue;
      }
      if (IDENT_CHAR.test(ch ?? "") || ch === "$") {
        const wordStart = i;
        while (
          i < src.length &&
          (IDENT_CHAR.test(src[i] ?? "") || src[i] === "$")
        ) {
          i += 1;
        }
        const word = Str.slice(src, wordStart, i);
        allowRegex = TS_REGEX_KEYWORDS.has(word);
        continue;
      }
      allowRegex = ch !== ")" && ch !== "]";
      i += 1;
    }
    return i;
  };

  scan(0, false);
  return Arr.join(chars, "");
};

const maskSource = (input: {
  readonly src: string;
  readonly language: TcbLanguage;
}): string => {
  switch (input.language) {
    case "lean":
      return maskLean(input.src);
    case "rust":
      return maskRust(input.src);
    case "ts":
      return maskTs(input.src);
  }
};

export const countLines = (src: string): number => {
  if (src.length === 0) {
    return 0;
  }
  const normalized = Str.replaceAll(
    "\r",
    "\n"
  )(Str.replaceAll("\r\n", "\n")(src));
  let count = 0;
  for (let i = 0; i < normalized.length; i += 1) {
    if (normalized[i] === "\n") {
      count += 1;
    }
  }
  return Str.endsWith(normalized, "\n") ? count : count + 1;
};

const WORD_PATTERNS = {
  unsafe: /(?<![A-Za-z0-9_])unsafe(?![A-Za-z0-9_])/gu,
  partial: /(?<![A-Za-z0-9_])partial(?![A-Za-z0-9_])/gu,
  axiom: /(?<![A-Za-z0-9_])axiom(?![A-Za-z0-9_])/gu,
  opaque: /(?<![A-Za-z0-9_])opaque(?![A-Za-z0-9_])/gu,
  enableInitializersExecution:
    /(?<![A-Za-z0-9_])enableInitializersExecution(?![A-Za-z0-9_])/gu,
  trustCompiler: /(?<![A-Za-z0-9_])trustCompiler(?![A-Za-z0-9_])/gu,
  native_decide: /(?<![A-Za-z0-9_])native_decide(?![A-Za-z0-9_])/gu,
  sorry: /(?<![A-Za-z0-9_])sorry(?![A-Za-z0-9_])/gu,
  admit: /(?<![A-Za-z0-9_])admit(?![A-Za-z0-9_])/gu,
} as const;

const ATTR_EXTERN = /(?<![A-Za-z0-9_])extern(?![A-Za-z0-9_])/gu;
const ATTR_IMPLEMENTED_BY = /(?<![A-Za-z0-9_])implemented_by(?![A-Za-z0-9_])/gu;

const countMatches = (text: string, pattern: RegExp): number => {
  pattern.lastIndex = 0;
  let total = 0;
  while (pattern.exec(text) !== null) {
    total += 1;
  }
  return total;
};

const extractTemplateChunks = (src: string): ReadonlyArray<string> => {
  const chunks: Array<string> = [];

  const scan = (start: number, stopAtBrace: boolean): number => {
    let i = start;
    let braceDepth = stopAtBrace ? 1 : 0;
    let allowRegex = true;

    const scanTemplate = (openTick: number): number => {
      let j = openTick + 1;
      let buf = "";
      while (j < src.length) {
        const ch = src[j];
        if (ch === "\\") {
          const next = src[j + 1];
          if (next === undefined) {
            j += 1;
            continue;
          }
          if (next === "`" || next === "$" || next === "\\") {
            buf += next;
          } else {
            buf += `\\${next}`;
          }
          j += 2;
          continue;
        }
        if (ch === "`") {
          if (buf.length > 0) {
            chunks.push(buf);
          }
          return j + 1;
        }
        if (ch === "$" && src[j + 1] === "{") {
          buf += "__INTERP__";
          j = scan(j + 2, true);
          continue;
        }
        buf += ch;
        j += 1;
      }
      if (buf.length > 0) {
        chunks.push(buf);
      }
      return src.length;
    };

    while (i < src.length) {
      const ch = src[i];
      if (ch === " " || ch === "\t" || ch === "\r" || ch === "\n") {
        i += 1;
        continue;
      }
      if (ch === "/" && src[i + 1] === "/") {
        i = skipLineComment(src, i);
        continue;
      }
      if (ch === "/" && src[i + 1] === "*") {
        const close = Str.indexOf(Str.slice(src, i + 2), "*/");
        i = Option.isNone(close) ? src.length : i + 2 + close.value + 2;
        continue;
      }
      if (ch === "'" || ch === '"') {
        i = skipQuotedString(src, i, ch);
        allowRegex = false;
        continue;
      }
      if (ch === "`") {
        i = scanTemplate(i);
        allowRegex = false;
        continue;
      }
      if (ch === "/" && allowRegex) {
        const end = skipTsRegex(src, i);
        if (end !== undefined) {
          i = end;
          allowRegex = false;
          continue;
        }
      }
      if (ch === "{") {
        if (stopAtBrace) {
          braceDepth += 1;
        }
        allowRegex = true;
        i += 1;
        continue;
      }
      if (ch === "}") {
        if (stopAtBrace) {
          braceDepth -= 1;
          if (braceDepth === 0) {
            return i + 1;
          }
        }
        allowRegex = true;
        i += 1;
        continue;
      }
      if (IDENT_CHAR.test(ch ?? "") || ch === "$") {
        const wordStart = i;
        while (
          i < src.length &&
          (IDENT_CHAR.test(src[i] ?? "") || src[i] === "$")
        ) {
          i += 1;
        }
        const word = Str.slice(src, wordStart, i);
        allowRegex = TS_REGEX_KEYWORDS.has(word);
        continue;
      }
      allowRegex = ch !== ")" && ch !== "]";
      i += 1;
    }
    return i;
  };

  scan(0, false);
  return chunks;
};

const extractAttributeBodies = (
  masked: string,
  language: TcbLanguage
): ReadonlyArray<string> => {
  const bodies: Array<string> = [];
  let i = 0;
  while (i < masked.length) {
    if (masked[i] === "@") {
      let j = i + 1;
      while (j < masked.length && /\s/u.test(masked[j] ?? "")) {
        j += 1;
      }
      if (masked[j] === "[") {
        let depth = 1;
        const bodyStart = j + 1;
        j += 1;
        while (j < masked.length && depth > 0) {
          if (masked[j] === "[") {
            depth += 1;
          } else if (masked[j] === "]") {
            depth -= 1;
          }
          j += 1;
        }
        bodies.push(Str.slice(masked, bodyStart, depth === 0 ? j - 1 : j));
        i = j;
        continue;
      }
    }
    if (
      language === "lean" &&
      Str.startsWith(masked, "attribute", i) &&
      (i === 0 || !IDENT_CHAR.test(masked[i - 1] ?? "")) &&
      !IDENT_CHAR.test(masked[i + 9] ?? "")
    ) {
      let j = i + 9;
      while (j < masked.length && /\s/u.test(masked[j] ?? "")) {
        j += 1;
      }
      if (masked[j] === "[") {
        let depth = 1;
        const bodyStart = j + 1;
        j += 1;
        while (j < masked.length && depth > 0) {
          if (masked[j] === "[") {
            depth += 1;
          } else if (masked[j] === "]") {
            depth -= 1;
          }
          j += 1;
        }
        bodies.push(Str.slice(masked, bodyStart, depth === 0 ? j - 1 : j));
        i = j;
        continue;
      }
    }
    i += 1;
  }
  return bodies;
};

export const scanMarkers = (input: {
  readonly src: string;
  readonly language: TcbLanguage;
  readonly embeddedLanguage?: "lean" | undefined;
}): Readonly<Record<TcbMarker, number>> => {
  const masked = maskSource({ src: input.src, language: input.language });
  const attrs = extractAttributeBodies(masked, input.language);
  let externCount = 0;
  let implementedByCount = 0;
  for (const body of attrs) {
    externCount += countMatches(body, ATTR_EXTERN);
    implementedByCount += countMatches(body, ATTR_IMPLEMENTED_BY);
  }
  const counts: Record<TcbMarker, number> = {
    unsafe: countMatches(masked, WORD_PATTERNS.unsafe),
    partial: countMatches(masked, WORD_PATTERNS.partial),
    axiom: countMatches(masked, WORD_PATTERNS.axiom),
    opaque: countMatches(masked, WORD_PATTERNS.opaque),
    "@[extern]": externCount,
    "@[implemented_by]": implementedByCount,
    enableInitializersExecution: countMatches(
      masked,
      WORD_PATTERNS.enableInitializersExecution
    ),
    trustCompiler: countMatches(masked, WORD_PATTERNS.trustCompiler),
    native_decide: countMatches(masked, WORD_PATTERNS.native_decide),
    sorry: countMatches(masked, WORD_PATTERNS.sorry),
    admit: countMatches(masked, WORD_PATTERNS.admit),
  };
  if (input.language === "ts" && input.embeddedLanguage === "lean") {
    const chunks = extractTemplateChunks(input.src);
    for (const chunk of chunks) {
      const inner = scanMarkers({ src: chunk, language: "lean" });
      for (const marker of MARKERS) {
        counts[marker] += inner[marker];
      }
    }
  }
  return counts;
};
