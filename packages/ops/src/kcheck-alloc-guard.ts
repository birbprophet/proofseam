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
const INT_SUFFIX = /(?:usize|u8|u16|u32|u64|u128|isize|i8|i16|i32|i64|i128)$/;
const EXPECTED_PATH =
  /^[A-Za-z_][A-Za-z0-9_]*(?:(?:::|\.)[A-Za-z_][A-Za-z0-9_]*)*(?:\s*\.\s*len\s*\(\s*\))?$/;
const LEN_CALL_PATH = /^([A-Za-z_][A-Za-z0-9_]*)\s*\.\s*len\s*\(\s*\)$/;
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
const READ_ONLY_METHODS = new Set([
  "len",
  "capacity",
  "is_empty",
  "as_slice",
  "as_ptr",
  "get",
  "first",
  "last",
  "iter",
  "binary_search",
  "contains",
  "starts_with",
  "ends_with",
]);
const ELEM_MUT_METHODS = new Set([
  "get_mut",
  "as_mut_slice",
  "first_mut",
  "last_mut",
  "iter_mut",
  "fill",
  "fill_with",
  "swap",
  "reverse",
  "sort",
  "sort_unstable",
]);
const RESERVE_METHODS = new Set([
  "reserve",
  "reserve_exact",
  "try_reserve",
  "try_reserve_exact",
]);
const QUALIFIED_BOX_PREFIX =
  /^(?:::\s*)?(?:[A-Za-z_][A-Za-z0-9_]*\s*::\s*)*Box\b/;
const IDENT_WORD = /[A-Za-z_][A-Za-z0-9_]*/y;
const AS_WORD = /as\b/y;
const NEW_WORD = /new\b/y;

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

const normalizeExpr = (raw: string): string =>
  Str.replace(Str.trim(raw), /\s+/g, "");

const normalizeExpected = (raw: string): string => {
  const expr = Str.trim(raw);
  const intNorm = Str.replace(Str.replace(expr, /_/g, ""), INT_SUFFIX, "");
  if (NON_ZERO_INT.test(intNorm)) {
    return BigInt(intNorm).toString(10);
  }
  return normalizeExpr(expr);
};

const isValidExpected = (raw: string): boolean => {
  const expr = Str.trim(raw);
  if (expr.length === 0) {
    return false;
  }
  const normalized = Str.replace(Str.replace(expr, /_/g, ""), INT_SUFFIX, "");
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

interface GuardTarget {
  readonly kind: "len" | "expr";
  readonly expected: string;
  readonly expectedBase: string | undefined;
}

const makeGuardTarget = (
  raw: string,
  receiver: string
): GuardTarget | undefined => {
  if (!isValidExpected(raw)) {
    return undefined;
  }
  const trimmed = Str.trim(raw);
  const norm = normalizeExpected(trimmed);
  if (norm === `${receiver}.len()`) {
    return { kind: "len", expected: norm, expectedBase: undefined };
  }
  const lenMatch = LEN_CALL_PATH.exec(trimmed);
  return {
    kind: "expr",
    expected: norm,
    expectedBase: lenMatch !== null ? lenMatch[1] : undefined,
  };
};

const extractExactCapacityTarget = (
  term: string,
  op: "==" | "!=",
  receiver: string
): GuardTarget | undefined => {
  const trimmed = Str.trim(term);
  const escaped = escapeRegex(receiver);
  const lhsCap = new RegExp(
    `^\\b${escaped}\\s*\\.\\s*capacity\\s*\\(\\s*\\)\\s*${op}\\s*([\\s\\S]+)$`
  );
  const rhsCap = new RegExp(
    `^([\\s\\S]+?)\\s*${op}\\s*\\b${escaped}\\s*\\.\\s*capacity\\s*\\(\\s*\\)$`
  );
  const lhsMatch = lhsCap.exec(trimmed);
  if (lhsMatch !== null) {
    return makeGuardTarget(lhsMatch[1] ?? "", receiver);
  }
  const rhsMatch = rhsCap.exec(trimmed);
  if (rhsMatch !== null) {
    return makeGuardTarget(rhsMatch[1] ?? "", receiver);
  }
  return undefined;
};

const extractEarlyExitTargets = (
  cond: string,
  receiver: string
): ReadonlyArray<GuardTarget> => {
  const targets: Array<GuardTarget> = [];
  for (const part of splitTopLevel(cond, "||")) {
    const target = extractExactCapacityTarget(part, "!=", receiver);
    if (target !== undefined) {
      targets.push(target);
    }
  }
  return targets;
};

const extractPositiveTargets = (
  cond: string,
  receiver: string
): ReadonlyArray<GuardTarget> => {
  if (splitTopLevel(cond, "||").length > 1) {
    return [];
  }
  const targets: Array<GuardTarget> = [];
  for (const part of splitTopLevel(cond, "&&")) {
    const target = extractExactCapacityTarget(part, "==", receiver);
    if (target !== undefined) {
      targets.push(target);
    }
  }
  return targets;
};

const isScopeBoundaryHeader = (header: string): boolean =>
  FN_WORD.test(header) || /(?:^|[\s=(,])(?:move\s*)?\|[^|]*\|$/.test(header);

const readCallArgs = (
  src: string,
  openParen: number
): ReadonlyArray<string> | undefined => {
  if (src[openParen] !== "(") {
    return undefined;
  }
  const args: Array<string> = [];
  let paren = 1;
  let bracket = 0;
  let brace = 0;
  let start = openParen + 1;
  for (let i = openParen + 1; i < src.length; i += 1) {
    const c = src[i];
    if (c === "(") {
      paren += 1;
    } else if (c === ")") {
      paren -= 1;
      if (paren === 0) {
        const tail = Str.trim(Str.slice(src, start, i));
        if (tail.length > 0 || args.length > 0) {
          args.push(tail);
        }
        return args;
      }
    } else if (c === "[") {
      bracket += 1;
    } else if (c === "]") {
      bracket = Math.max(0, bracket - 1);
    } else if (c === "{") {
      brace += 1;
    } else if (c === "}") {
      brace = Math.max(0, brace - 1);
    } else if (c === "," && paren === 1 && bracket === 0 && brace === 0) {
      args.push(Str.trim(Str.slice(src, start, i)));
      start = i + 1;
    }
  }
  return undefined;
};

const isPrecededByMemberOrPath = (src: string, index: number): boolean => {
  let prev = index - 1;
  while (prev >= 0 && /\s/.test(src[prev] ?? "")) {
    prev -= 1;
  }
  return (
    prev >= 0 &&
    (src[prev] === "." || (src[prev] === ":" && src[prev - 1] === ":"))
  );
};

const isMutBorrowAt = (src: string, index: number): boolean => {
  const before = Str.slice(src, Math.max(0, index - 32), index);
  return /&\s*mut\s+$/.test(before);
};

const isReserveCallMutBorrow = (src: string, index: number): boolean => {
  const before = Str.slice(src, Math.max(0, index - 64), index);
  return /\breserve\w*\s*\(\s*&\s*mut\s+$/.test(before);
};

const isAssignmentAt = (src: string, endIndex: number): boolean => {
  const after = skipWhitespace(src, endIndex);
  const c = src[after];
  const next = src[after + 1];
  if (c === "=" && next !== "=" && next !== ">") {
    return true;
  }
  if (
    (c === "+" ||
      c === "-" ||
      c === "*" ||
      c === "/" ||
      c === "%" ||
      c === "&" ||
      c === "|" ||
      c === "^") &&
    next === "="
  ) {
    return true;
  }
  return false;
};

const isLetShadowAt = (src: string, index: number): boolean => {
  const before = Str.slice(src, Math.max(0, index - 32), index);
  return /\blet\s+(?:mut\s+)?$/.test(before);
};

const readMethodCallAt = (
  src: string,
  endIndex: number
):
  | Readonly<{ name: string; nameIndex: number; openParen: number }>
  | undefined => {
  let i = skipWhitespace(src, endIndex);
  if (src[i] !== ".") {
    return undefined;
  }
  i = skipWhitespace(src, i + 1);
  IDENT_WORD.lastIndex = i;
  const match = IDENT_WORD.exec(src);
  if (match === null) {
    return undefined;
  }
  const openParen = skipWhitespace(src, match.index + match[0].length);
  if (src[openParen] !== "(") {
    return undefined;
  }
  return { name: match[0], nameIndex: match.index, openParen };
};

const buildDepthTracker = (
  src: string,
  from: number,
  to: number
): ((idx: number) => Readonly<{ depth: number; atStmtStart: boolean }>) => {
  const depths: Array<number> = [];
  const stmtStarts: Array<number> = [];
  let depth = 0;
  let paren = 0;
  let bracket = 0;
  let stmtStart = from;
  for (let i = from; i < to; i += 1) {
    depths.push(depth);
    stmtStarts.push(stmtStart);
    const c = src[i];
    if (c === "(") {
      paren += 1;
    } else if (c === ")") {
      paren = Math.max(0, paren - 1);
    } else if (c === "[") {
      bracket += 1;
    } else if (c === "]") {
      bracket = Math.max(0, bracket - 1);
    } else if (c === "{") {
      depth += 1;
      paren = 0;
      bracket = 0;
      stmtStart = i + 1;
    } else if (c === "}") {
      depth = Math.max(0, depth - 1);
      stmtStart = i + 1;
    } else if (c === ";" && paren === 0 && bracket === 0) {
      stmtStart = i + 1;
    }
  }
  return (idx: number) => {
    const offset = idx - from;
    const d = depths[offset] ?? 1;
    const s = stmtStarts[offset] ?? from;
    return {
      depth: d,
      atStmtStart: Str.trim(Str.slice(src, s, idx)).length === 0,
    };
  };
};

const verifyExpectedBaseUnmutated = (
  cleaned: string,
  base: string,
  from: number,
  to: number
): boolean => {
  const escaped = escapeRegex(base);
  const pattern = new RegExp(`\\b${escaped}\\b`, "g");
  pattern.lastIndex = from;
  for (
    let match = pattern.exec(cleaned);
    match !== null && match.index < to;
    match = pattern.exec(cleaned)
  ) {
    const idx = match.index;
    const end = idx + match[0].length;
    if (isPrecededByMemberOrPath(cleaned, idx)) {
      continue;
    }
    if (isLetShadowAt(cleaned, idx)) {
      return false;
    }
    if (isAssignmentAt(cleaned, end)) {
      return false;
    }
    if (isMutBorrowAt(cleaned, idx)) {
      return false;
    }
    const method = readMethodCallAt(cleaned, end);
    if (method !== undefined && !READ_ONLY_METHODS.has(method.name)) {
      return false;
    }
  }
  return true;
};

interface ProofRange {
  readonly target: GuardTarget;
  readonly initFrameStart: number;
  readonly guardStart: number;
  readonly guardEnd: number;
  readonly isPositiveBranch: boolean;
  readonly callIndex: number;
}

const verifyGuardProof = (
  cleaned: string,
  receiver: string,
  proof: ProofRange
): boolean => {
  const { target, guardStart, guardEnd, callIndex } = proof;
  const escaped = escapeRegex(receiver);

  if (
    target.expectedBase !== undefined &&
    !verifyExpectedBaseUnmutated(
      cleaned,
      target.expectedBase,
      guardStart,
      callIndex
    )
  ) {
    return false;
  }

  if (target.kind === "len") {
    const pattern = new RegExp(`\\b${escaped}\\b`, "g");
    pattern.lastIndex = guardStart;
    for (
      let match = pattern.exec(cleaned);
      match !== null && match.index < callIndex;
      match = pattern.exec(cleaned)
    ) {
      const idx = match.index;
      const end = idx + match[0].length;
      if (isPrecededByMemberOrPath(cleaned, idx)) {
        continue;
      }
      if (isLetShadowAt(cleaned, idx)) {
        return false;
      }
      if (isAssignmentAt(cleaned, end)) {
        return false;
      }
      if (isMutBorrowAt(cleaned, idx)) {
        return false;
      }
      const method = readMethodCallAt(cleaned, end);
      if (method !== undefined) {
        if (
          method.name === "into_boxed_slice" &&
          method.nameIndex === callIndex
        ) {
          continue;
        }
        if (
          !READ_ONLY_METHODS.has(method.name) &&
          !ELEM_MUT_METHODS.has(method.name)
        ) {
          return false;
        }
      }
    }
    return true;
  }

  const initPattern = new RegExp(
    `\\blet\\s+(?:mut\\s+)?${escaped}\\b(?:\\s*:\\s*[^=;]+)?\\s*=\\s*(?:::\\s*)?(?:(?:alloc|std|core)\\s*::\\s*)?(?:vec\\s*::\\s*)?Vec(?:\\s*::\\s*<[^>]*>)?\\s*::\\s*new\\s*\\(\\s*\\)`,
    "g"
  );
  initPattern.lastIndex = proof.initFrameStart;
  let initMatch: RegExpExecArray | null = null;
  for (
    let m = initPattern.exec(cleaned);
    m !== null && m.index < guardEnd;
    m = initPattern.exec(cleaned)
  ) {
    initMatch = m;
  }
  if (initMatch === null) {
    return false;
  }

  const initEnd = initMatch.index + initMatch[0].length;
  const initTrack = buildDepthTracker(cleaned, proof.initFrameStart, callIndex);
  const initPos = initTrack(initMatch.index);
  if (initPos.depth !== 0 || !initPos.atStmtStart) {
    return false;
  }

  const allowedFillDepth = proof.isPositiveBranch ? 1 : 0;
  let pushCount = 0;
  let resizedExact = false;
  let extendedExact = false;

  const pattern = new RegExp(`\\b${escaped}\\b`, "g");
  pattern.lastIndex = initEnd;
  for (
    let match = pattern.exec(cleaned);
    match !== null && match.index < callIndex;
    match = pattern.exec(cleaned)
  ) {
    const idx = match.index;
    const end = idx + match[0].length;
    if (isPrecededByMemberOrPath(cleaned, idx)) {
      continue;
    }
    if (isLetShadowAt(cleaned, idx)) {
      return false;
    }
    if (isAssignmentAt(cleaned, end)) {
      return false;
    }
    if (isMutBorrowAt(cleaned, idx)) {
      if (idx < guardEnd && isReserveCallMutBorrow(cleaned, idx)) {
        continue;
      }
      return false;
    }
    const method = readMethodCallAt(cleaned, end);
    if (method === undefined) {
      continue;
    }
    if (method.name === "into_boxed_slice" && method.nameIndex === callIndex) {
      continue;
    }
    if (
      READ_ONLY_METHODS.has(method.name) ||
      ELEM_MUT_METHODS.has(method.name)
    ) {
      continue;
    }
    if (RESERVE_METHODS.has(method.name)) {
      if (idx < guardEnd) {
        continue;
      }
      return false;
    }
    const pos = initTrack(idx);
    const inAllowedBlock =
      pos.atStmtStart &&
      (pos.depth === 0 ||
        (proof.isPositiveBranch &&
          idx >= guardEnd &&
          pos.depth === allowedFillDepth));
    if (!inAllowedBlock) {
      return false;
    }
    if (method.name === "resize" || method.name === "resize_with") {
      const args = readCallArgs(cleaned, method.openParen);
      if (
        args === undefined ||
        args.length < 2 ||
        normalizeExpected(args[0] ?? "") !== target.expected
      ) {
        return false;
      }
      resizedExact = true;
      continue;
    }
    if (method.name === "extend_from_slice") {
      const args = readCallArgs(cleaned, method.openParen);
      if (
        args === undefined ||
        args.length !== 1 ||
        pushCount !== 0 ||
        resizedExact ||
        extendedExact ||
        `${normalizeExpr(args[0] ?? "")}.len()` !== target.expected
      ) {
        return false;
      }
      extendedExact = true;
      continue;
    }
    if (method.name === "push") {
      if (target.expected !== "1" || resizedExact || extendedExact) {
        return false;
      }
      pushCount += 1;
      if (pushCount > 1) {
        return false;
      }
      continue;
    }
    return false;
  }

  if (resizedExact) {
    return pushCount === 0 && !extendedExact;
  }
  if (extendedExact) {
    return pushCount === 0;
  }
  return target.expected === "1" && pushCount === 1;
};

interface EarlyExitRecord {
  readonly target: GuardTarget;
  readonly guardStart: number;
  readonly guardEnd: number;
}

interface Frame {
  readonly header: string;
  readonly headerStart: number;
  readonly bodyStart: number;
  readonly earlyExitGuards: Array<EarlyExitRecord>;
  stmtStart: number;
  paren: number;
  bracket: number;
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
    const top = stack[stack.length - 1];
    if (c === "(") {
      if (top !== undefined) {
        top.paren += 1;
      }
      continue;
    }
    if (c === ")") {
      if (top !== undefined) {
        top.paren = Math.max(0, top.paren - 1);
      }
      continue;
    }
    if (c === "[") {
      if (top !== undefined) {
        top.bracket += 1;
      }
      continue;
    }
    if (c === "]") {
      if (top !== undefined) {
        top.bracket = Math.max(0, top.bracket - 1);
      }
      continue;
    }
    if (c === ";") {
      if (top === undefined || (top.paren === 0 && top.bracket === 0)) {
        stmtStart = i + 1;
        if (top !== undefined) {
          top.stmtStart = i + 1;
        }
      }
      continue;
    }
    if (c === "{") {
      const headerStart = skipWhitespace(cleaned, stmtStart);
      const header = Str.trim(Str.slice(cleaned, headerStart, i));
      stack.push({
        header,
        headerStart,
        bodyStart: i + 1,
        earlyExitGuards: [],
        stmtStart: i + 1,
        paren: 0,
        bracket: 0,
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
        if (match !== null) {
          for (const target of extractEarlyExitTargets(
            match[1] ?? "",
            receiver
          )) {
            parent.earlyExitGuards.push({
              target,
              guardStart: popped.headerStart,
              guardEnd: i + 1,
            });
          }
        }
      }
      stmtStart = i + 1;
      if (parent !== undefined && parent.paren === 0 && parent.bracket === 0) {
        parent.stmtStart = i + 1;
      }
      continue;
    }
    if (
      top !== undefined &&
      top.paren === 0 &&
      top.bracket === 0 &&
      c === "r"
    ) {
      RETURN_WORD.lastIndex = i;
      if (
        RETURN_WORD.test(cleaned) &&
        Str.trim(Str.slice(cleaned, top.stmtStart, i)).length === 0
      ) {
        top.hasTopLevelReturn = true;
      }
    }
  }

  for (let k = stack.length - 1; k >= 0; k -= 1) {
    const frame = stack[k];
    if (frame === undefined) {
      continue;
    }
    for (let g = frame.earlyExitGuards.length - 1; g >= 0; g -= 1) {
      const rec = frame.earlyExitGuards[g];
      if (
        rec !== undefined &&
        verifyGuardProof(cleaned, receiver, {
          target: rec.target,
          initFrameStart: frame.bodyStart,
          guardStart: rec.guardStart,
          guardEnd: rec.guardEnd,
          isPositiveBranch: false,
          callIndex,
        })
      ) {
        return true;
      }
    }
    const posMatch = IF_POSITIVE.exec(frame.header);
    if (posMatch !== null) {
      const parent = stack[k - 1];
      const initFrameStart =
        parent !== undefined ? parent.bodyStart : frame.bodyStart;
      for (const target of extractPositiveTargets(
        posMatch[1] ?? "",
        receiver
      )) {
        if (
          verifyGuardProof(cleaned, receiver, {
            target,
            initFrameStart,
            guardStart: frame.headerStart,
            guardEnd: frame.bodyStart,
            isPositiveBranch: true,
            callIndex,
          })
        ) {
          return true;
        }
      }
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

const extractQualifiedSelfType = (inner: string): string => {
  let angle = 0;
  let paren = 0;
  let bracket = 0;
  for (let i = 0; i < inner.length; i += 1) {
    const c = inner[i];
    if (c === "<") {
      angle += 1;
    } else if (c === ">" && inner[i - 1] !== "-" && inner[i - 1] !== "=") {
      angle = Math.max(0, angle - 1);
    } else if (c === "(") {
      paren += 1;
    } else if (c === ")") {
      paren = Math.max(0, paren - 1);
    } else if (c === "[") {
      bracket += 1;
    } else if (c === "]") {
      bracket = Math.max(0, bracket - 1);
    } else if (angle === 0 && paren === 0 && bracket === 0 && c === "a") {
      const prev = i > 0 ? inner[i - 1] : undefined;
      if (prev === undefined || !IDENT_CHAR.test(prev)) {
        AS_WORD.lastIndex = i;
        if (AS_WORD.test(inner)) {
          return Str.trim(Str.slice(inner, 0, i));
        }
      }
    }
  }
  return Str.trim(inner);
};

const isQualifiedBoxType = (inner: string): boolean => {
  const selfType = extractQualifiedSelfType(inner);
  const prefixMatch = QUALIFIED_BOX_PREFIX.exec(selfType);
  if (prefixMatch === null) {
    return false;
  }
  let rest = Str.trim(Str.slice(selfType, prefixMatch[0].length));
  if (rest.length === 0) {
    return true;
  }
  if (Str.startsWith(rest, "::")) {
    rest = Str.trim(Str.slice(rest, 2));
  }
  if (!Str.startsWith(rest, "<")) {
    return false;
  }
  return skipBalancedAngles(rest, 0) === rest.length;
};

const findBoxNewViolations = (
  cleaned: string,
  rel: string
): ReadonlyArray<string> => {
  const errors: Array<string> = [];
  const boxPattern = /\bBox\b/g;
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
    NEW_WORD.lastIndex = i;
    if (NEW_WORD.test(cleaned)) {
      errors.push(`${rel}:${lineAt(cleaned, match.index)}: banned Box::new`);
    }
  }

  for (let i = 0; i < cleaned.length; i += 1) {
    if (cleaned[i] !== "<") {
      continue;
    }
    let prev = i - 1;
    while (prev >= 0 && /\s/.test(cleaned[prev] ?? "")) {
      prev -= 1;
    }
    if (prev >= 1 && cleaned[prev] === ":" && cleaned[prev - 1] === ":") {
      continue;
    }
    const afterAngle = skipBalancedAngles(cleaned, i);
    if (afterAngle === undefined) {
      continue;
    }
    let k = skipWhitespace(cleaned, afterAngle);
    if (!Str.startsWith(cleaned, "::", k)) {
      continue;
    }
    k = skipWhitespace(cleaned, k + 2);
    NEW_WORD.lastIndex = k;
    if (!NEW_WORD.test(cleaned)) {
      continue;
    }
    const inner = Str.slice(cleaned, i + 1, afterAngle - 1);
    if (isQualifiedBoxType(inner)) {
      errors.push(`${rel}:${lineAt(cleaned, i)}: banned Box::new`);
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
