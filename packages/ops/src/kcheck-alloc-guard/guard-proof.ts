import * as Str from "effect/String";

import { IDENT_WORD, lexerOps } from "./lexer.ts";

const NON_ZERO_INT =
  /^(?:[1-9][0-9]*|0[xX][0-9a-fA-F]*[1-9a-fA-F][0-9a-fA-F]*|0[bB]0*1[01]*|0[oO]0*[1-7][0-7]*)$/;
const INT_SUFFIX = /(?:usize|u8|u16|u32|u64|u128|isize|i8|i16|i32|i64|i128)$/;
const EXPECTED_PATH =
  /^[A-Za-z_][A-Za-z0-9_]*(?:(?:::|\.)[A-Za-z_][A-Za-z0-9_]*)*(?:\s*\.\s*len\s*\(\s*\))?$/;
const LEN_CALL_PATH = /^([A-Za-z_][A-Za-z0-9_]*)\s*\.\s*len\s*\(\s*\)$/;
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

export interface GuardTarget {
  readonly kind: "len" | "expr";
  readonly expected: string;
  readonly expectedBase: string | undefined;
}

interface ProofRange {
  readonly target: GuardTarget;
  readonly initFrameStart: number;
  readonly guardStart: number;
  readonly guardEnd: number;
  readonly isPositiveBranch: boolean;
  readonly callIndex: number;
}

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
  const escaped = lexerOps.escapeRegex(receiver);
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
  const after = lexerOps.skipWhitespace(src, endIndex);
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
  let i = lexerOps.skipWhitespace(src, endIndex);
  if (src[i] !== ".") {
    return undefined;
  }
  i = lexerOps.skipWhitespace(src, i + 1);
  IDENT_WORD.lastIndex = i;
  const match = IDENT_WORD.exec(src);
  if (match === null) {
    return undefined;
  }
  const openParen = lexerOps.skipWhitespace(src, match.index + match[0].length);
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
  const escaped = lexerOps.escapeRegex(base);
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

const verifyGuardProof = (
  cleaned: string,
  receiver: string,
  proof: ProofRange
): boolean => {
  const { target, guardStart, guardEnd, callIndex } = proof;
  const escaped = lexerOps.escapeRegex(receiver);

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

export const guardProofOps = {
  extractEarlyExitTargets,
  extractPositiveTargets,
  verifyGuardProof,
};
