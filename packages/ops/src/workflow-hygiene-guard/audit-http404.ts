import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import type { ParsedGrep } from "./audit-commands.ts";

const POSIX_CHAR_CLASSES = new Map<string, string>([
  ["space", " \\t\\r\\n\\v\\f"],
  ["blank", " \\t"],
  ["digit", "0-9"],
  ["alnum", "A-Za-z0-9"],
  ["alpha", "A-Za-z"],
  ["lower", "a-z"],
  ["upper", "A-Z"],
  ["xdigit", "0-9A-Fa-f"],
]);

const ERE_ALLOWED_ESCAPES = new Set([
  "^",
  "$",
  "\\",
  ".",
  "*",
  "+",
  "?",
  "(",
  ")",
  "[",
  "]",
  "{",
  "}",
  "|",
  "/",
  "s",
  "S",
  "d",
  "D",
  "w",
  "W",
]);

const isAsciiDigit = (ch: string): boolean => ch >= "0" && ch <= "9";

const isQuantifierStart = (ch: string): boolean =>
  ch === "?" || ch === "*" || ch === "+" || ch === "{";

const compileRegex = (source: string, flags: string): RegExp | undefined => {
  const res = Result.try({
    try: () => new RegExp(source, flags),
    catch: () => undefined,
  });
  return Result.isSuccess(res) ? res.success : undefined;
};

const HTTP_404_PREFIX_POSITIVES: ReadonlyArray<string> = [
  "HTTP/2 ",
  "HTTP/1.1 ",
];

const HTTP_404_PREFIX_NEGATIVES: ReadonlyArray<string> = [
  "",
  "HTTP/2",
  "HTTP/2 500 ",
  "HTTP/2 1",
  "HTTP/2 foo ",
  "X HTTP/2 ",
];

const HTTP_404_POSITIVE_PROBES: ReadonlyArray<string> = [
  "HTTP/2 404",
  "HTTP/1.1 404 Not Found",
];

const buildHttp404NegativeProbes = (): ReadonlyArray<string> => {
  const probes: Array<string> = [
    "",
    "404",
    "HTTP/2 ",
    "HTTP/2 40",
    "HTTP/2404",
    "HTTP/2 4040",
    "HTTP/2 4041",
    "HTTP/2 4044",
    "HTTP/2 4049",
    "HTTP/2 404500",
    "HTTP/2 404404",
    "HTTP/2 1404",
    "HTTP/2 500404",
    "HTTP/2 40a",
    "HTTP/2 40x",
    "HTTP/2 404a",
    "HTTP/2 404t",
    "HTTP/2 404x",
    "HTTP/2 404-foo",
    "HTTP/2 404/bar",
    "HTTP/2 500 404",
    "HTTP/2 500 foo 404",
    "HTTP/2 500 HTTP/2 404",
    "HTTP/1.1 500 HTTP/1.1 404 Not Found",
    "X-Upstream: HTTP/2 404",
  ];
  for (let code = 0; code <= 999; code += 1) {
    if (code === 404) continue;
    const d1 = Math.floor(code / 100);
    const d2 = Math.floor((code % 100) / 10);
    const d3 = code % 10;
    const text = `${d1}${d2}${d3}`;
    probes.push(`HTTP/2 ${text}`);
    probes.push(`HTTP/1.1 ${text} Error`);
  }
  return probes;
};

const HTTP_404_NEGATIVE_PROBES = buildHttp404NegativeProbes();

const parseBraceQuantifier = (
  pattern: string,
  start: number
):
  | { readonly text: string; readonly end: number; readonly max: number }
  | undefined => {
  let closeIdx = start + 1;
  while (closeIdx < pattern.length && pattern[closeIdx] !== "}") {
    closeIdx += 1;
  }
  if (closeIdx >= pattern.length) return undefined;
  const body = Str.slice(start + 1, closeIdx)(pattern);
  const match = /^(\d+)(?:,(\d*))?$/u.exec(body);
  if (match === null) return undefined;
  const min = Number(match[1]);
  if (!Number.isInteger(min) || min > 16) return undefined;
  if (match[2] === undefined) {
    return { text: `{${min}}`, end: closeIdx + 1, max: min };
  }
  if (match[2] === "") {
    return {
      text: `{${min},}`,
      end: closeIdx + 1,
      max: Number.POSITIVE_INFINITY,
    };
  }
  const max = Number(match[2]);
  if (!Number.isInteger(max) || max > 16 || max < min) return undefined;
  return { text: `{${min},${max}}`, end: closeIdx + 1, max };
};

const parsePosixBracket = (
  pattern: string,
  start: number
): { readonly js: string; readonly end: number } | undefined => {
  let i = start + 1;
  let cls = "[";
  if (i < pattern.length && pattern[i] === "^") {
    cls += "^";
    i += 1;
  }
  if (i < pattern.length && pattern[i] === "]") {
    cls += "\\]";
    i += 1;
  }
  while (i < pattern.length) {
    const ch = pattern[i] ?? "";
    if (ch === "]") {
      return { js: `${cls}]`, end: i + 1 };
    }
    if (ch === "[") {
      const next = pattern[i + 1] ?? "";
      if (next === ":") {
        let endClass = i + 2;
        while (
          endClass + 1 < pattern.length &&
          !(pattern[endClass] === ":" && pattern[endClass + 1] === "]")
        ) {
          endClass += 1;
        }
        if (endClass + 1 >= pattern.length) return undefined;
        const name = Str.slice(i + 2, endClass)(pattern);
        const mapped = POSIX_CHAR_CLASSES.get(name);
        if (mapped === undefined) return undefined;
        cls += mapped;
        i = endClass + 2;
        continue;
      }
      if (next === "." || next === "=") return undefined;
      cls += "\\[";
      i += 1;
      continue;
    }
    if (ch === "\\") {
      cls += "\\\\";
      i += 1;
      continue;
    }
    cls += ch;
    i += 1;
  }
  return undefined;
};

const splitAndTranslateHttp404Ere = (
  pattern: string
):
  | {
      readonly prefixJs: string;
      readonly fullJs: string;
      readonly suffixRaw: string;
    }
  | undefined => {
  let i = 0;
  let out = "";
  let parenDepth = 0;
  const groupHasQuantifier: Array<boolean> = [];
  let lastAtomWasQuantifiable = false;
  let lastAtomWasQuantified = false;
  let lastGroupHadQuantifier = false;
  let prefixJs: string | undefined = undefined;
  let suffixStartRaw: number | undefined = undefined;

  while (i < pattern.length) {
    const ch = pattern[i] ?? "";
    if (
      parenDepth === 0 &&
      prefixJs === undefined &&
      ch === "4" &&
      Str.slice(i, i + 3)(pattern) === "404"
    ) {
      const prev = i > 0 ? (pattern[i - 1] ?? "") : "";
      const next = i + 3 < pattern.length ? (pattern[i + 3] ?? "") : "";
      if (
        !isAsciiDigit(prev) &&
        !isAsciiDigit(next) &&
        !isQuantifierStart(next)
      ) {
        prefixJs = out;
        suffixStartRaw = i + 3;
        out += "404";
        i += 3;
        lastAtomWasQuantifiable = false;
        lastAtomWasQuantified = false;
        lastGroupHadQuantifier = false;
        continue;
      }
    }

    if (ch === "[") {
      const parsed = parsePosixBracket(pattern, i);
      if (parsed === undefined) return undefined;
      out += parsed.js;
      i = parsed.end;
      lastAtomWasQuantifiable = true;
      lastAtomWasQuantified = false;
      lastGroupHadQuantifier = false;
      continue;
    }

    if (ch === "\\") {
      if (i + 1 >= pattern.length) return undefined;
      const next = pattern[i + 1] ?? "";
      if (!ERE_ALLOWED_ESCAPES.has(next)) return undefined;
      out += `\\${next}`;
      i += 2;
      lastAtomWasQuantifiable = true;
      lastAtomWasQuantified = false;
      lastGroupHadQuantifier = false;
      continue;
    }

    if (ch === "(") {
      if (pattern[i + 1] === "?" || parenDepth >= 3) return undefined;
      parenDepth += 1;
      groupHasQuantifier.push(false);
      out += "(";
      i += 1;
      lastAtomWasQuantifiable = false;
      lastAtomWasQuantified = false;
      lastGroupHadQuantifier = false;
      continue;
    }

    if (ch === ")") {
      if (parenDepth === 0) return undefined;
      parenDepth -= 1;
      const innerHadQ = groupHasQuantifier.pop() ?? false;
      if (innerHadQ && groupHasQuantifier.length > 0) {
        groupHasQuantifier[groupHasQuantifier.length - 1] = true;
      }
      out += ")";
      i += 1;
      lastAtomWasQuantifiable = true;
      lastAtomWasQuantified = false;
      lastGroupHadQuantifier = innerHadQ;
      continue;
    }

    if (ch === "|") {
      if (parenDepth === 0) return undefined;
      out += "|";
      i += 1;
      lastAtomWasQuantifiable = false;
      lastAtomWasQuantified = false;
      lastGroupHadQuantifier = false;
      continue;
    }

    if (isQuantifierStart(ch)) {
      if (!lastAtomWasQuantifiable || lastAtomWasQuantified) return undefined;
      if (ch === "{") {
        const parsed = parseBraceQuantifier(pattern, i);
        if (parsed === undefined) return undefined;
        if (lastGroupHadQuantifier && parsed.max > 1) return undefined;
        out += parsed.text;
        i = parsed.end;
      } else {
        if (lastGroupHadQuantifier && ch !== "?") return undefined;
        out += ch;
        i += 1;
      }
      lastAtomWasQuantified = true;
      if (groupHasQuantifier.length > 0) {
        groupHasQuantifier[groupHasQuantifier.length - 1] = true;
      }
      continue;
    }

    if (ch === "^" || ch === "$") {
      out += ch;
      i += 1;
      lastAtomWasQuantifiable = false;
      lastAtomWasQuantified = false;
      lastGroupHadQuantifier = false;
      continue;
    }

    out += ch;
    i += 1;
    lastAtomWasQuantifiable = true;
    lastAtomWasQuantified = false;
    lastGroupHadQuantifier = false;
  }

  if (
    parenDepth !== 0 ||
    prefixJs === undefined ||
    suffixStartRaw === undefined
  ) {
    return undefined;
  }

  return {
    prefixJs,
    fullJs: out,
    suffixRaw: Str.slice(suffixStartRaw)(pattern),
  };
};

const isExclusivelyHttp404Regex = (
  pattern: string,
  ignoreCase: boolean,
  lineRegexp: boolean,
  allowExact404: boolean
): boolean => {
  if (
    pattern.length === 0 ||
    pattern.length > 128 ||
    Str.includes("\n")(pattern) ||
    Str.includes("\r")(pattern)
  ) {
    return false;
  }
  if (
    allowExact404 &&
    (pattern === "^404$" || (lineRegexp && pattern === "404"))
  ) {
    return true;
  }
  if (!Str.startsWith("^")(pattern)) {
    return false;
  }
  const split = splitAndTranslateHttp404Ere(pattern);
  if (split === undefined) return false;
  if (split.suffixRaw.length === 0 || /\d/u.test(split.suffixRaw)) {
    return false;
  }
  const flags = ignoreCase ? "iu" : "u";
  const prefixRe = compileRegex(`(?:${split.prefixJs})$`, flags);
  const fullRe = compileRegex(
    lineRegexp ? `^(?:${split.fullJs})$` : split.fullJs,
    flags
  );
  if (prefixRe === undefined || fullRe === undefined) return false;
  if (
    !Arr.every(HTTP_404_PREFIX_POSITIVES, (sample) => prefixRe.test(sample))
  ) {
    return false;
  }
  if (Arr.some(HTTP_404_PREFIX_NEGATIVES, (sample) => prefixRe.test(sample))) {
    return false;
  }
  if (!Arr.every(HTTP_404_POSITIVE_PROBES, (sample) => fullRe.test(sample))) {
    return false;
  }
  if (Arr.some(HTTP_404_NEGATIVE_PROBES, (sample) => fullRe.test(sample))) {
    return false;
  }
  return true;
};

const isGrepExclusively404 = (
  grep: ParsedGrep,
  referencesStatusVar: boolean
): boolean => {
  if (
    !grep.isGrep ||
    grep.perlFlags.length > 0 ||
    grep.hasPatternFile ||
    grep.filesWithoutMatch ||
    grep.patterns.length === 0
  ) {
    return false;
  }
  if (grep.fixedStringsAny) {
    if (grep.extendedRegexp || !grep.fixedStrings || !grep.lineRegexp) {
      return false;
    }
    return (
      referencesStatusVar && Arr.every(grep.patterns, (pat) => pat === "404")
    );
  }
  if (grep.extendedRegexp) {
    return Arr.every(grep.patterns, (pat) =>
      isExclusivelyHttp404Regex(
        pat,
        grep.ignoreCase,
        grep.lineRegexp,
        referencesStatusVar
      )
    );
  }
  return (
    referencesStatusVar &&
    Arr.every(
      grep.patterns,
      (pat) => pat === "^404$" || (grep.lineRegexp && pat === "404")
    )
  );
};

export const auditHttp404Ops = {
  isExclusivelyHttp404Regex,
  isGrepExclusively404,
};
