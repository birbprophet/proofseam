import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import type { IndexedFault } from "./fault-strength-diff-schema.ts";

const CODE_TOKEN =
  /'(?:\\.|[^'\\])*'|"(?:\\.|[^"\\])*"|`(?:\\.|[^`\\])*`|===|!==|==|!=|<=|>=|&&|\|\||=>|\?\?|\.\.\.|[A-Za-z_$][\w$]*|\d+(?:_\d+)*(?:\.\d+(?:_\d+)*)?|[!<>()[\]{},.;:?+\-*/%&|^~]/gu;

export const tokenize = (text: string): ReadonlyArray<string> =>
  Option.getOrElse(Str.match(CODE_TOKEN)(text), () => []);

const COARSE_CONSTANTS = new Set([
  "true",
  "false",
  "null",
  "undefined",
  "0",
  "1",
  "-1",
  '""',
  "''",
  "``",
  "[]",
  "{}",
  "void 0",
  "NaN",
]);

export const CRASH_PATTERN =
  /\b(?:throw|panic|unreachable|unimplemented|todo)\b|process\.exit\s*\(/u;

const CONTROL_PATTERN =
  /\b(?:if|else|while|for|switch|match|return|fn|function)\b/u;
const COMPARISON_OPS = new Set([
  "===",
  "!==",
  "==",
  "!=",
  "<=",
  ">=",
  "<",
  ">",
]);
const BOUNDARY_PAIRS = new Set([
  "<=:<",
  "<:<=",
  ">=:>",
  ">:>=",
  "+ 1:+ 0",
  "- 1:- 0",
  "> 0:>= 0",
  ">= 0:> 0",
  "< 0:<= 0",
  "<= 0:< 0",
]);
const LOGICAL_OPS = new Set(["&&", "||"]);

const STRING_OR_NUM =
  /^(?:'(?:\\.|[^'\\])*'|"(?:\\.|[^"\\])*"|`(?:\\.|[^`\\])*`|-?\d+(?:_\d+)*(?:\.\d+(?:_\d+)*)?)$/u;

const hasConditionalStructure = (
  text: string,
  tokens: ReadonlyArray<string>
): boolean =>
  CONTROL_PATTERN.test(text) ||
  Arr.some(
    tokens,
    (t) =>
      COMPARISON_OPS.has(t) ||
      LOGICAL_OPS.has(t) ||
      t === "?" ||
      t === "!" ||
      t === "??"
  );

export const countConjuncts = (tokens: ReadonlyArray<string>): number => {
  const ops = Arr.filter(tokens, (t) => LOGICAL_OPS.has(t)).length;
  return ops > 0 ? ops + 1 : 0;
};

const isNarrowClauseFragment = (
  find: string,
  tokens: ReadonlyArray<string>
): boolean => {
  const trimmed = Str.trim(find);
  if (CONTROL_PATTERN.test(trimmed)) return false;
  if (Str.includes("{")(trimmed) && Str.includes("}")(trimmed)) return false;
  if (
    Str.startsWith("&&")(trimmed) ||
    Str.endsWith("&&")(trimmed) ||
    Str.startsWith("||")(trimmed) ||
    Str.endsWith("||")(trimmed)
  )
    return true;
  if (Str.startsWith("...")(trimmed)) return true;
  return tokens.length <= 6 && !Str.includes(";")(trimmed);
};

const isCoarseConstantExpr = (text: string): boolean => {
  const trimmed = Str.trim(text);
  if (COARSE_CONSTANTS.has(trimmed)) return true;
  if (/^(?:;|void\s+0\s*;?|return\s*;?|\{\s*\})$/u.test(trimmed)) return true;
  if (/^!+(?:true|false|0|1)$/u.test(trimmed)) return true;
  if (
    /^(?:-?\d+|true|false|null|undefined|"[^"]*"|'[^']*')\s*(?:===|!==|==|!=|<=|>=|<|>)\s*(?:-?\d+|true|false|null|undefined|"[^"]*"|'[^']*')$/u.test(
      trimmed
    )
  )
    return true;
  if (
    /^(?:if|while)\s*\(\s*(?:!*(?:true|false|0|1|null|undefined)|(?:-?\d+|true|false)\s*(?:===|!==|==|!=|<=|>=|<|>)\s*(?:-?\d+|true|false))\s*\)/u.test(
      trimmed
    )
  )
    return true;
  if (/^(?:if|while)\s*\([^)]*\)\s*\{\s*\}$/u.test(trimmed)) return true;
  if (
    /^return\s+(?:!*(?:true|false|0|1|-1)|null|undefined|""|''|\[\]|\{\})\s*;?$/u.test(
      trimmed
    )
  )
    return true;
  return false;
};

export const COMPLEMENT_CMP = new Map<string, string>([
  ["===", "!=="],
  ["!==", "==="],
  ["==", "!="],
  ["!=", "=="],
  ["<", ">="],
  [">=", "<"],
  ["<=", ">"],
  [">", "<="],
]);

const FLIPPED_CMP = new Map<string, string>([
  ["===", "==="],
  ["!==", "!=="],
  ["==", "=="],
  ["!=", "!="],
  ["<", ">"],
  [">", "<"],
  ["<=", ">="],
  [">=", "<="],
]);

const BINARY_BARRIERS = new Set([
  "+",
  "-",
  "*",
  "/",
  "%",
  "&",
  "|",
  "^",
  "??",
  "?",
  ":",
  "=",
  "=>",
  ",",
  ";",
]);

export const SPAN_DELIMITERS = new Set([
  ";",
  "{",
  "}",
  ",",
  "=>",
  "?",
  ":",
  "=",
]);

const LEADING_SPAN_KEYWORDS = new Set([
  "if",
  "else",
  "while",
  "for",
  "return",
  "const",
  "let",
  "var",
  "case",
  "throw",
  "yield",
  "await",
]);

const PURE_LITERAL_RE =
  /^(?:true|false|null|undefined|-?\d+(?:_\d+)*(?:\.\d+(?:_\d+)*)?|'(?:\\.|[^'\\])*'|"(?:\\.|[^"\\])*"|`(?:\\.|[^`\\])*`)$/u;

export const stripOuterParens = (
  tokens: ReadonlyArray<string>
): ReadonlyArray<string> => {
  let cur = tokens;
  while (cur.length >= 2 && cur[0] === "(" && cur[cur.length - 1] === ")") {
    let depth = 0;
    let wrapsAll = true;
    for (let i = 0; i < cur.length; i += 1) {
      const tok = cur[i];
      if (tok === "(") depth += 1;
      else if (tok === ")") depth -= 1;
      if (depth === 0 && i < cur.length - 1) {
        wrapsAll = false;
        break;
      }
    }
    if (!wrapsAll || depth !== 0) break;
    cur = cur.slice(1, cur.length - 1);
  }
  return cur;
};

const splitTopLevel = (
  tokens: ReadonlyArray<string>,
  op: string
): ReadonlyArray<ReadonlyArray<string>> => {
  const parts: Array<ReadonlyArray<string>> = [];
  let p = 0;
  let b = 0;
  let c = 0;
  let start = 0;
  for (let i = 0; i < tokens.length; i += 1) {
    const tok = tokens[i];
    if (tok === "(") p += 1;
    else if (tok === ")") p -= 1;
    else if (tok === "[") b += 1;
    else if (tok === "]") b -= 1;
    else if (tok === "{") c += 1;
    else if (tok === "}") c -= 1;
    else if (p === 0 && b === 0 && c === 0 && tok === op) {
      parts.push(tokens.slice(start, i));
      start = i + 1;
    }
  }
  parts.push(tokens.slice(start));
  return parts;
};

export const findTopLevelComparison = (
  tokens: ReadonlyArray<string>
): { readonly idx: number; readonly op: string } | undefined => {
  let p = 0;
  let b = 0;
  let c = 0;
  let found: { readonly idx: number; readonly op: string } | undefined =
    undefined;
  for (let i = 0; i < tokens.length; i += 1) {
    const tok = tokens[i] ?? "";
    if (tok === "(") p += 1;
    else if (tok === ")") p -= 1;
    else if (tok === "[") b += 1;
    else if (tok === "]") b -= 1;
    else if (tok === "{") c += 1;
    else if (tok === "}") c -= 1;
    else if (p === 0 && b === 0 && c === 0) {
      if (COMPARISON_OPS.has(tok)) {
        if (found !== undefined) return undefined;
        found = { idx: i, op: tok };
      } else if (SPAN_DELIMITERS.has(tok) || LOGICAL_OPS.has(tok)) {
        return undefined;
      }
    }
  }
  return found;
};

export const hasTopLevelBarrier = (tokens: ReadonlyArray<string>): boolean => {
  let p = 0;
  let b = 0;
  let c = 0;
  for (const tok of tokens) {
    if (tok === "(") p += 1;
    else if (tok === ")") p -= 1;
    else if (tok === "[") b += 1;
    else if (tok === "]") b -= 1;
    else if (tok === "{") c += 1;
    else if (tok === "}") c -= 1;
    else if (
      p === 0 &&
      b === 0 &&
      c === 0 &&
      (BINARY_BARRIERS.has(tok) ||
        COMPARISON_OPS.has(tok) ||
        LOGICAL_OPS.has(tok))
    )
      return true;
  }
  return false;
};

export const isPureLiteralTokens = (tokens: ReadonlyArray<string>): boolean => {
  const t = stripOuterParens(tokens);
  if (t.length === 1) return PURE_LITERAL_RE.test(t[0] ?? "");
  if (t.length === 2 && t[0] === "-")
    return /^\d+(?:_\d+)*(?:\.\d+(?:_\d+)*)?$/u.test(t[1] ?? "");
  return false;
};

export interface AnalyzedExpr {
  readonly norm: string;
  readonly negated: boolean;
  readonly baseNorm: string;
  readonly flatOp?: "||" | "&&";
  readonly flatItems?: ReadonlyArray<AnalyzedExpr>;
  readonly cmp?: {
    readonly op: string;
    readonly lhs: string;
    readonly rhs: string;
  };
  readonly constant: boolean | undefined;
  readonly taut: boolean;
}

const canonicalCmpKey = (op: string, lhs: string, rhs: string): string =>
  lhs <= rhs
    ? `${lhs} ${op} ${rhs}`
    : `${rhs} ${FLIPPED_CMP.get(op) ?? op} ${lhs}`;

export const hasTopLevelSpanDelimiter = (
  tokens: ReadonlyArray<string>
): boolean => {
  let p = 0;
  let b = 0;
  let c = 0;
  for (const tok of tokens) {
    if (tok === "(") p += 1;
    else if (tok === ")") p -= 1;
    else if (tok === "[") b += 1;
    else if (tok === "]") b -= 1;
    else if (tok === "{") c += 1;
    else if (tok === "}") c -= 1;
    else if (p === 0 && b === 0 && c === 0 && SPAN_DELIMITERS.has(tok))
      return true;
  }
  return false;
};

export const withoutFlat = (e: AnalyzedExpr): AnalyzedExpr => ({
  norm: e.norm,
  negated: e.negated,
  baseNorm: e.baseNorm,
  ...(e.cmp === undefined ? {} : { cmp: e.cmp }),
  constant: e.constant,
  taut: e.taut,
});

export const negateAnalyzed = (inner: AnalyzedExpr): AnalyzedExpr => {
  const constant = inner.constant === undefined ? undefined : !inner.constant;
  const negated = !inner.negated;
  const norm = negated ? `!${inner.baseNorm}` : inner.baseNorm;
  const cmp =
    inner.cmp !== undefined
      ? {
          op: COMPLEMENT_CMP.get(inner.cmp.op) ?? inner.cmp.op,
          lhs: inner.cmp.lhs,
          rhs: inner.cmp.rhs,
        }
      : undefined;
  let flatOp: "||" | "&&" | undefined = undefined;
  if (inner.flatOp === "||") flatOp = "&&";
  else if (inner.flatOp === "&&") flatOp = "||";
  const flatItems =
    inner.flatItems === undefined
      ? undefined
      : Arr.map(inner.flatItems, negateAnalyzed);
  return {
    norm,
    negated,
    baseNorm: inner.baseNorm,
    ...(flatOp === undefined ? {} : { flatOp }),
    ...(flatItems === undefined ? {} : { flatItems }),
    ...(cmp === undefined ? {} : { cmp }),
    constant,
    taut: inner.taut,
  };
};

const containsPropositionalTautologyOrContradiction = (
  text: string,
  analyzeExpr: (tokens: ReadonlyArray<string>, depth?: number) => AnalyzedExpr
): boolean => {
  const tokens = tokenize(text);
  if (tokens.length === 0) return false;

  for (let i = 0; i < tokens.length - 1; i += 1) {
    if (
      (tokens[i] === "if" || tokens[i] === "while") &&
      tokens[i + 1] === "("
    ) {
      let d = 1;
      let j = i + 2;
      while (j < tokens.length && d > 0) {
        if (tokens[j] === "(") d += 1;
        else if (tokens[j] === ")") d -= 1;
        j += 1;
      }
      if (d === 0) {
        const cond = analyzeExpr(tokens.slice(i + 2, j - 1));
        if (cond.taut || cond.constant !== undefined) return true;
      }
    }
  }

  const spans: Array<ReadonlyArray<string>> = [];
  let p = 0;
  let b = 0;
  let c = 0;
  let start = 0;
  for (let i = 0; i < tokens.length; i += 1) {
    const tok = tokens[i] ?? "";
    if (tok === "(") p += 1;
    else if (tok === ")") p -= 1;
    else if (tok === "[") b += 1;
    else if (tok === "]") b -= 1;
    else if (tok === "{") {
      if (p === 0 && b === 0 && c === 0 && i > start)
        spans.push(tokens.slice(start, i));
      c += 1;
      if (p === 0 && b === 0 && c === 1) start = i + 1;
    } else if (tok === "}") {
      if (p === 0 && b === 0 && c === 1 && i > start)
        spans.push(tokens.slice(start, i));
      c -= 1;
      if (p === 0 && b === 0 && c === 0) start = i + 1;
    } else if (p === 0 && b === 0 && c === 0 && SPAN_DELIMITERS.has(tok)) {
      if (i > start) spans.push(tokens.slice(start, i));
      start = i + 1;
    }
  }
  if (start < tokens.length) spans.push(tokens.slice(start));

  for (const rawSpan of spans) {
    let s = 0;
    let e = rawSpan.length;
    while (
      s < e &&
      (LEADING_SPAN_KEYWORDS.has(rawSpan[s] ?? "") ||
        LOGICAL_OPS.has(rawSpan[s] ?? ""))
    )
      s += 1;
    while (e > s && LOGICAL_OPS.has(rawSpan[e - 1] ?? "")) e -= 1;
    if (s >= e) continue;
    const analyzed = analyzeExpr(rawSpan.slice(s, e));
    if (analyzed.taut) return true;
  }

  return false;
};

const introducesCoarseConstantInSlot = (args: {
  readonly findTokens: ReadonlyArray<string>;
  readonly replaceTokens: ReadonlyArray<string>;
  readonly find: string;
  readonly replace: string;
  readonly analyzeExpr: (
    tokens: ReadonlyArray<string>,
    depth?: number
  ) => AnalyzedExpr;
}): boolean => {
  const { findTokens, replaceTokens, find, replace, analyzeExpr } = args;
  if (isCoarseConstantExpr(replace) && !isCoarseConstantExpr(find)) return true;
  if (
    containsPropositionalTautologyOrContradiction(replace, analyzeExpr) &&
    !containsPropositionalTautologyOrContradiction(find, analyzeExpr)
  )
    return true;
  const trimmedRep = Str.trim(replace);
  if (
    /\b(?:true|false|null|undefined)\b/u.test(trimmedRep) &&
    !/\b(?:true|false|null|undefined)\b/u.test(find) &&
    replaceTokens.length + 2 <= findTokens.length
  )
    return true;
  return false;
};

const tokenMultisetOverlap = (
  a: ReadonlyArray<string>,
  b: ReadonlyArray<string>
): number => {
  if (a.length === 0 || b.length === 0) return 0;
  const counts = new Map<string, number>();
  for (const t of b) counts.set(t, (counts.get(t) ?? 0) + 1);
  let shared = 0;
  for (const t of a) {
    const c = counts.get(t) ?? 0;
    if (c > 0) {
      shared += 1;
      counts.set(t, c - 1);
    }
  }
  return shared;
};

const diffTokens = (
  findTokens: ReadonlyArray<string>,
  replaceTokens: ReadonlyArray<string>
): {
  readonly removed: ReadonlyArray<string>;
  readonly added: ReadonlyArray<string>;
} => {
  let prefix = 0;
  while (
    prefix < findTokens.length &&
    prefix < replaceTokens.length &&
    findTokens[prefix] === replaceTokens[prefix]
  )
    prefix += 1;
  let suffix = 0;
  while (
    suffix < findTokens.length - prefix &&
    suffix < replaceTokens.length - prefix &&
    findTokens[findTokens.length - 1 - suffix] ===
      replaceTokens[replaceTokens.length - 1 - suffix]
  )
    suffix += 1;
  return {
    removed: findTokens.slice(prefix, findTokens.length - suffix),
    added: replaceTokens.slice(prefix, replaceTokens.length - suffix),
  };
};

const isBoundaryMutation = (
  removed: ReadonlyArray<string>,
  added: ReadonlyArray<string>
): boolean => {
  const key = `${Arr.join(removed, " ")}:${Arr.join(added, " ")}`;
  return BOUNDARY_PAIRS.has(key);
};

const isSingleOperatorOrConjunctMutation = (
  findTokens: ReadonlyArray<string>,
  replaceTokens: ReadonlyArray<string>,
  removed: ReadonlyArray<string>,
  added: ReadonlyArray<string>
): boolean => {
  if (removed.length === 1 && added.length === 1) {
    const r = removed[0] ?? "";
    const a = added[0] ?? "";
    if (COMPARISON_OPS.has(r) && COMPARISON_OPS.has(a)) return true;
    if (LOGICAL_OPS.has(r) && LOGICAL_OPS.has(a)) return true;
  }
  const baseConj = countConjuncts(findTokens);
  const headConj = countConjuncts(replaceTokens);
  if (
    baseConj >= 2 &&
    replaceTokens.length > 0 &&
    ((headConj === baseConj - 1 && baseConj >= 3) ||
      (baseConj === 2 &&
        headConj === 0 &&
        !isCoarseConstantExpr(Arr.join(replaceTokens, " "))))
  )
    return true;
  if (
    (removed.length === 1 && removed[0] === "!" && added.length === 0) ||
    (added.length === 1 && added[0] === "!" && removed.length === 0)
  )
    return true;
  return false;
};

const isTargetedLiteralSwap = (
  removed: ReadonlyArray<string>,
  added: ReadonlyArray<string>
): boolean => {
  if (removed.length !== 1 || added.length !== 1) return false;
  const r = removed[0] ?? "";
  const a = added[0] ?? "";
  if (!STRING_OR_NUM.test(r) || !STRING_OR_NUM.test(a)) return false;
  return !COARSE_CONSTANTS.has(a) || COARSE_CONSTANTS.has(r);
};

const computeSelectivity = (
  find: string,
  tokens: ReadonlyArray<string>
): number => {
  const distinct = new Set(tokens).size;
  const identCount = Arr.filter(tokens, (t) =>
    /^[A-Za-z_$][\w$]*$/u.test(t)
  ).length;
  const raw =
    tokens.length * 4 +
    distinct * 3 +
    identCount * 5 +
    Math.min(Str.trim(find).length, 80);
  return Math.min(raw, 250);
};

const SEMANTIC_IDENT = /^[A-Za-z_$][\w$]*$/u;
const BOILERPLATE_KEYWORDS = new Set([
  "if",
  "else",
  "return",
  "const",
  "let",
  "var",
  "fn",
  "function",
  "while",
  "for",
  "match",
  "switch",
  "case",
  "true",
  "false",
  "null",
  "undefined",
]);

const semanticTokens = (text: string): ReadonlyArray<string> =>
  Arr.filter(
    tokenize(text),
    (t) => SEMANTIC_IDENT.test(t) && !BOILERPLATE_KEYWORDS.has(t)
  );

const pairSimilarity = (a: IndexedFault, b: IndexedFault): number => {
  if (a.fault.find === b.fault.find) return 10_000;
  const aTrim = Str.trim(a.fault.find);
  const bTrim = Str.trim(b.fault.find);
  if (aTrim !== "" && bTrim !== "") {
    if (Str.includes(bTrim)(aTrim))
      return 6_000 + Math.floor((bTrim.length * 1000) / aTrim.length);
    if (Str.includes(aTrim)(bTrim))
      return 6_000 + Math.floor((aTrim.length * 1000) / bTrim.length);
  }
  const ta = semanticTokens(a.fault.find);
  const tb = semanticTokens(b.fault.find);
  const shared = tokenMultisetOverlap(ta, tb);
  if (shared === 0) return 0;
  const union = ta.length + tb.length - shared;
  if (union === 0) return 0;
  const jaccard = Math.floor((shared * 1000) / union);
  return jaccard >= 400 ? 2_000 + jaccard : 0;
};

export const faultTokenOps = {
  hasConditionalStructure,
  isNarrowClauseFragment,
  splitTopLevel,
  canonicalCmpKey,
  introducesCoarseConstantInSlot,
  tokenMultisetOverlap,
  diffTokens,
  isBoundaryMutation,
  isSingleOperatorOrConjunctMutation,
  isTargetedLiteralSwap,
  computeSelectivity,
  pairSimilarity,
};
