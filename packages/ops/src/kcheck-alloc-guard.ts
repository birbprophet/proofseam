import { readdirSync, readFileSync, realpathSync } from "node:fs";
import { join, relative } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Str from "effect/String";

const IDENT_CHAR = /[A-Za-z0-9_]/;
const CFG_TEST_ATTR = /#\[\s*cfg\s*\(\s*test\s*\)\s*\]/y;
const RETURN_WORD = /(?<![.\w#])return\b/y;
const WHERE_WORD = /\bwhere\b/y;
const FN_WORD = /\bfn\b/;
const IF_EARLY_EXIT = /^if\s+([\s\S]+)$/;
const IF_POSITIVE = /^(?:else\s+)?if\s+([\s\S]+)$/;
const NON_ZERO_INT =
  /^(?:[1-9][0-9]*|0[xX][0-9a-fA-F]*[1-9a-fA-F][0-9a-fA-F]*|0[bB]0*1[01]*|0[oO]0*[1-7][0-7]*)$/;
const EXPECTED_PATH =
  /^[A-Za-z_][A-Za-z0-9_]*(?:(?:::|\.)[A-Za-z_][A-Za-z0-9_]*)*(?:\s*\.\s*len\s*\(\s*\))?$/;

const collectRustFiles = (dir: string): ReadonlyArray<string> => {
  const out: Array<string> = [];
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const full = join(dir, entry.name);
    if (entry.isDirectory()) {
      out.push(...collectRustFiles(full));
    } else if (
      entry.isFile() &&
      Str.endsWith(entry.name, ".rs") &&
      !Str.endsWith(entry.name, "_test.rs")
    ) {
      out.push(full);
    }
  }
  return Arr.sort(out, Order.String);
};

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

const skipBalancedBrackets = (src: string, start: number): number => {
  let depth = 0;
  let i = start;
  while (i < src.length) {
    const c = src[i];
    if (c === "[") {
      depth += 1;
    } else if (c === "]") {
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
      j = skipWhitespace(src, skipBalancedBrackets(src, j + 1));
    }
    let brace = 0;
    let paren = 0;
    let bracket = 0;
    let angle = 0;
    let sawBrace = false;
    let inWhere = false;
    while (j < src.length) {
      const c = src[j];
      if (brace === 0 && paren === 0 && bracket === 0 && angle === 0) {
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
        if (c === "<") {
          angle += 1;
        } else if (c === ">" && src[j - 1] !== "-" && src[j - 1] !== "=") {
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

const isValidExpected = (raw: string): boolean => {
  const expr = Str.trim(raw);
  if (expr.length === 0) {
    return false;
  }
  const normalized = Str.replace(
    Str.replace(expr, /_/g, ""),
    /(?:usize|u8|u16|u32|u64|u128|isize|i8|i16|i32|i64|i128)$/,
    ""
  );
  if (NON_ZERO_INT.test(normalized)) {
    return true;
  }
  if (/^0(?:[xXbBoO]?[0-9a-fA-F]*)?$/.test(normalized)) {
    return false;
  }
  return EXPECTED_PATH.test(expr);
};

const splitTopLevel = (
  expr: string,
  sep: "&&" | "||"
): ReadonlyArray<string> => {
  const parts: Array<string> = [];
  let paren = 0;
  let bracket = 0;
  let brace = 0;
  let start = 0;
  for (let i = 0; i < expr.length; i += 1) {
    const c = expr[i];
    if (c === "(") {
      paren += 1;
    } else if (c === ")") {
      paren = Math.max(0, paren - 1);
    } else if (c === "[") {
      bracket += 1;
    } else if (c === "]") {
      bracket = Math.max(0, bracket - 1);
    } else if (c === "{") {
      brace += 1;
    } else if (c === "}") {
      brace = Math.max(0, brace - 1);
    } else if (
      paren === 0 &&
      bracket === 0 &&
      brace === 0 &&
      Str.startsWith(expr, sep, i)
    ) {
      parts.push(Str.slice(expr, start, i));
      i += sep.length - 1;
      start = i + 1;
    }
  }
  parts.push(Str.slice(expr, start));
  return parts;
};

const isExactCapacityComparison = (
  term: string,
  op: "==" | "!=",
  receiver: string
): boolean => {
  const trimmed = Str.trim(term);
  const escaped = Str.replace(receiver, /[.*+?^${}()|[\]\\]/g, "\\$&");
  const lhsCap = new RegExp(
    `^\\b${escaped}\\s*\\.\\s*capacity\\s*\\(\\s*\\)\\s*${op}\\s*([\\s\\S]+)$`
  );
  const rhsCap = new RegExp(
    `^([\\s\\S]+?)\\s*${op}\\s*\\b${escaped}\\s*\\.\\s*capacity\\s*\\(\\s*\\)$`
  );
  const lhsMatch = lhsCap.exec(trimmed);
  if (lhsMatch !== null) {
    return isValidExpected(lhsMatch[1] ?? "");
  }
  const rhsMatch = rhsCap.exec(trimmed);
  if (rhsMatch !== null) {
    return isValidExpected(rhsMatch[1] ?? "");
  }
  return false;
};

const condGuaranteesEarlyExit = (cond: string, receiver: string): boolean => {
  const disjuncts = splitTopLevel(cond, "||");
  return Arr.some(disjuncts, (part) =>
    isExactCapacityComparison(part, "!=", receiver)
  );
};

const condGuaranteesPositiveBranch = (
  cond: string,
  receiver: string
): boolean => {
  if (splitTopLevel(cond, "||").length > 1) {
    return false;
  }
  const conjuncts = splitTopLevel(cond, "&&");
  return Arr.some(conjuncts, (part) =>
    isExactCapacityComparison(part, "==", receiver)
  );
};

const isScopeBoundaryHeader = (header: string): boolean =>
  FN_WORD.test(header) || /(?:^|[\s=(,])(?:move\s*)?\|[^|]*\|$/.test(header);

interface Frame {
  readonly header: string;
  readonly earlyExitGuards: Set<string>;
  hasTopLevelReturn: boolean;
}

const hasExactCapacityGuard = (
  cleaned: string,
  callIndex: number,
  receiver: string
): boolean => {
  const stack: Array<Frame> = [];
  let stmtStart = 0;

  for (let i = 0; i < callIndex; i += 1) {
    const c = cleaned[i];
    if (c === ";") {
      stmtStart = i + 1;
      continue;
    }
    if (c === "{") {
      const header = Str.trim(Str.slice(cleaned, stmtStart, i));
      stack.push({
        header,
        earlyExitGuards: new Set(),
        hasTopLevelReturn: false,
      });
      stmtStart = i + 1;
      continue;
    }
    if (c === "}") {
      const popped = stack.pop();
      const parent = stack[stack.length - 1];
      if (
        popped !== undefined &&
        parent !== undefined &&
        popped.hasTopLevelReturn
      ) {
        const match = IF_EARLY_EXIT.exec(popped.header);
        if (
          match !== null &&
          condGuaranteesEarlyExit(match[1] ?? "", receiver)
        ) {
          parent.earlyExitGuards.add(receiver);
        }
      }
      stmtStart = i + 1;
      continue;
    }
    const top = stack[stack.length - 1];
    if (top !== undefined && c === "r") {
      RETURN_WORD.lastIndex = i;
      if (RETURN_WORD.test(cleaned)) {
        top.hasTopLevelReturn = true;
      }
    }
  }

  for (let k = stack.length - 1; k >= 0; k -= 1) {
    const frame = stack[k];
    if (frame === undefined) {
      continue;
    }
    if (frame.earlyExitGuards.has(receiver)) {
      return true;
    }
    const posMatch = IF_POSITIVE.exec(frame.header);
    if (
      posMatch !== null &&
      condGuaranteesPositiveBranch(posMatch[1] ?? "", receiver)
    ) {
      return true;
    }
    if (isScopeBoundaryHeader(frame.header)) {
      break;
    }
  }
  return false;
};

const findSimpleReceiver = (
  cleaned: string,
  callIndex: number
): string | undefined => {
  let i = callIndex - 1;
  while (i >= 0 && /\s/.test(cleaned[i] ?? "")) {
    i -= 1;
  }
  if (i < 0 || cleaned[i] !== ".") {
    return undefined;
  }
  i -= 1;
  while (i >= 0 && /\s/.test(cleaned[i] ?? "")) {
    i -= 1;
  }
  const end = i + 1;
  while (i >= 0 && IDENT_CHAR.test(cleaned[i] ?? "")) {
    i -= 1;
  }
  const start = i + 1;
  if (start >= end) {
    return undefined;
  }
  const ident = Str.slice(cleaned, start, end);
  if (/^[0-9]/.test(ident)) {
    return undefined;
  }
  let before = start - 1;
  while (before >= 0 && /\s/.test(cleaned[before] ?? "")) {
    before -= 1;
  }
  if (
    before >= 0 &&
    (cleaned[before] === "." ||
      (cleaned[before] === ":" && cleaned[before - 1] === ":"))
  ) {
    return undefined;
  }
  return ident;
};

const findBoxNewViolations = (
  cleaned: string,
  rel: string
): ReadonlyArray<string> => {
  const errors: Array<string> = [];
  const boxPattern = /\bBox\b/g;
  const newWord = /new\b/y;
  for (
    let match = boxPattern.exec(cleaned);
    match !== null;
    match = boxPattern.exec(cleaned)
  ) {
    let i = skipWhitespace(cleaned, match.index + match[0].length);
    if (!Str.startsWith(cleaned, "::", i)) {
      continue;
    }
    i = skipWhitespace(cleaned, i + 2);
    if (cleaned[i] === "<") {
      const afterAngle = skipBalancedAngles(cleaned, i);
      if (afterAngle === undefined) {
        continue;
      }
      i = skipWhitespace(cleaned, afterAngle);
      if (!Str.startsWith(cleaned, "::", i)) {
        continue;
      }
      i = skipWhitespace(cleaned, i + 2);
    }
    newWord.lastIndex = i;
    if (newWord.test(cleaned)) {
      errors.push(`${rel}:${lineAt(cleaned, match.index)}: banned Box::new`);
    }
  }
  return errors;
};

const BANNED: ReadonlyArray<Readonly<{ name: string; pattern: RegExp }>> = [
  { name: "shrink_to_fit", pattern: /\bshrink_to_fit\s*\(/g },
  { name: "shrink_to", pattern: /\bshrink_to\s*\(/g },
];

const checkFile = (root: string, file: string): ReadonlyArray<string> => {
  const raw = readFileSync(file, "utf8");
  const cleaned = stripCfgTest(stripCommentsAndLiterals(raw));
  const rel = relative(root, file);
  const errors: Array<string> = [];

  for (const rule of BANNED) {
    rule.pattern.lastIndex = 0;
    for (
      let match = rule.pattern.exec(cleaned);
      match !== null;
      match = rule.pattern.exec(cleaned)
    ) {
      errors.push(
        `${rel}:${lineAt(cleaned, match.index)}: banned ${rule.name}`
      );
    }
  }

  errors.push(...findBoxNewViolations(cleaned, rel));

  const boxedCall = /\binto_boxed_slice\s*\(/g;
  for (
    let match = boxedCall.exec(cleaned);
    match !== null;
    match = boxedCall.exec(cleaned)
  ) {
    const receiver = findSimpleReceiver(cleaned, match.index);
    if (receiver === undefined) {
      errors.push(
        `${rel}:${lineAt(cleaned, match.index)}: unguarded into_boxed_slice()`
      );
    } else if (!hasExactCapacityGuard(cleaned, match.index, receiver)) {
      errors.push(
        `${rel}:${lineAt(cleaned, match.index)}: unguarded ${receiver}.into_boxed_slice()`
      );
    }
  }

  return errors;
};

const root = realpathSync(
  process.argv[2] ?? fileURLToPath(new URL("../../../", import.meta.url))
);
const nbeDir = join(root, "rust", "proofseam-kcheck-core", "src", "nbe");
const files = collectRustFiles(nbeDir);

if (files.length === 0) {
  process.stdout.write(
    `kcheck alloc guard: no Rust source files found under ${relative(root, nbeDir)}\n`
  );
  process.exitCode = 1;
} else {
  const violations = Arr.flatMap(files, (file) => checkFile(root, file));
  if (violations.length > 0) {
    process.stdout.write(
      Arr.join(
        Arr.map(violations, (line) => `kcheck alloc guard: ${line}\n`),
        ""
      )
    );
    process.exitCode = 1;
  } else {
    process.stdout.write(`kcheck alloc guard: ok (${files.length} files)\n`);
    process.exitCode = 0;
  }
}
