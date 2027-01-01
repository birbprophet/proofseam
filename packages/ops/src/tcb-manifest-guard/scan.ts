import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import { extractEmbeddedLeanChunks, parseTypeScript } from "./scan-ts-embed.ts";
import { MARKERS, type TcbLanguage, type TcbMarker } from "./schema.ts";

const IDENT_CHAR = /[A-Za-z0-9_]/u;
const LEAN_IDENT_OR_PRIME = /[A-Za-z0-9_']/u;

const isLineTerminator = (ch: string | undefined): boolean =>
  ch === "\n" || ch === "\r" || ch === "\u2028" || ch === "\u2029";

const maskRange = (chars: Array<string>, from: number, to: number): void => {
  for (let i = from; i < to && i < chars.length; i += 1) {
    if (!isLineTerminator(chars[i])) {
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
  if (next === undefined || next === "\n" || next === "\r") {
    return undefined;
  }
  if (next === "\\") {
    let i = start + 2;
    const esc = src[i];
    if (esc === undefined || esc === "\n" || esc === "\r") {
      return undefined;
    }
    if (esc === "x" && src[i + 3] === "'") {
      return i + 4;
    }
    if (esc === "u" && src[i + 1] === "{") {
      i += 2;
      while (
        i < src.length &&
        src[i] !== "}" &&
        src[i] !== "\n" &&
        src[i] !== "\r"
      ) {
        i += 1;
      }
      return src[i] === "}" && src[i + 1] === "'" ? i + 2 : undefined;
    }
    return src[i + 1] === "'" ? i + 2 : undefined;
  }
  return src[start + 2] === "'" ? start + 3 : undefined;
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

const skipLeanGuillemetIdent = (src: string, start: number): number => {
  const closeIdx = Str.indexOf(Str.slice(src, start + 1), "»");
  if (Option.isNone(closeIdx)) {
    throw new Error("unterminated Lean guillemet identifier");
  }
  return start + 1 + closeIdx.value + 1;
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
        if (!isLineTerminator(chars[j])) {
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
      if (ch === "«") {
        const end = skipLeanGuillemetIdent(src, i);
        maskRange(chars, i, end);
        i = end;
        continue;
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

const emptyCounts = (): Record<TcbMarker, number> => ({
  unsafe: 0,
  partial: 0,
  axiom: 0,
  opaque: 0,
  "@[extern]": 0,
  "@[implemented_by]": 0,
  enableInitializersExecution: 0,
  trustCompiler: 0,
  native_decide: 0,
  sorry: 0,
  admit: 0,
});

const scanTsMarkers = (
  src: string,
  embeddedLanguage: "lean" | undefined
): Readonly<Record<TcbMarker, number>> => {
  const counts = emptyCounts();
  if (embeddedLanguage === "lean") {
    const ast = parseTypeScript(src);
    const chunks = extractEmbeddedLeanChunks(ast.program);
    for (const chunk of chunks) {
      const inner = scanMarkers({ src: chunk, language: "lean" });
      for (const marker of MARKERS) {
        counts[marker] += inner[marker];
      }
    }
  }
  return counts;
};

export const scanMarkers = (input: {
  readonly src: string;
  readonly language: TcbLanguage;
  readonly embeddedLanguage?: "lean" | undefined;
}): Readonly<Record<TcbMarker, number>> => {
  if (input.language === "ts") {
    return scanTsMarkers(input.src, input.embeddedLanguage);
  }
  if (input.language !== "lean") {
    return emptyCounts();
  }
  const masked = maskLean(input.src);
  const attrs = extractAttributeBodies(masked, input.language);
  let externCount = 0;
  let implementedByCount = 0;
  for (const body of attrs) {
    externCount += countMatches(body, ATTR_EXTERN);
    implementedByCount += countMatches(body, ATTR_IMPLEMENTED_BY);
  }
  return {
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
};
