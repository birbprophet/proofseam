import * as A from "effect/Array";
import * as Num from "effect/Number";
import * as Str from "effect/String";

import { rustStdScopeUtils } from "./rust-std-analyze-scope-utils.ts";
import {
  rustStdConst,
  type RustToken,
  type UseContext,
} from "./rust-std-analyze-types.ts";

const {
  CMP_BOUNDARY_KEYWORDS,
  CMP_BOUNDARY_PUNCT,
  FLOAT_NON_FLOAT_CAST_TYPES,
  HASH_CONTAINERS,
  INT_SUFFIX_RE,
  INTERIOR_MUT_TYPES,
  MAX_TYPE_ALIAS_DEPTH,
} = rustStdConst;

const {
  findMatchingClose,
  hasAlias,
  hasWildcard,
  isKw,
  isNonFloatVar,
  lookupAlias,
  lookupTypeAlias,
  skipAngleGenerics,
} = rustStdScopeUtils;

const inRanges = (
  ranges: ReadonlyArray<readonly [number, number]>,
  idx: number
): boolean =>
  A.some(ranges, ([minimum, maximum]) =>
    Num.between({ minimum, maximum })(idx)
  );

const readPathAt = (
  tokens: ReadonlyArray<RustToken>,
  start: number
):
  | {
      readonly segments: ReadonlyArray<string>;
      readonly end: number;
      readonly line: number;
      readonly column: number;
    }
  | undefined => {
  let i = start;
  const firstTok = tokens[start];
  if (firstTok === undefined) return undefined;
  if (firstTok.kind === "punct" && firstTok.text === "::") i += 1;
  const head = tokens[i];
  if (head?.kind !== "ident") return undefined;
  const segments: Array<string> = [head.text];
  let end = i;
  i += 1;
  while (i < tokens.length) {
    if (tokens[i]?.kind !== "punct" || tokens[i]?.text !== "::") break;
    const afterColon = tokens[i + 1];
    if (afterColon?.kind === "punct" && afterColon.text === "<") {
      const close = skipAngleGenerics(tokens, i + 1);
      if (close < 0) break;
      i = close + 1;
      continue;
    }
    if (afterColon?.kind !== "ident") break;
    segments.push(afterColon.text);
    end = i + 1;
    i += 2;
  }
  return { segments, end, line: firstTok.line, column: firstTok.column };
};

const resolvePath = (
  segments: ReadonlyArray<string>,
  ctx: UseContext
): ReadonlyArray<string> => {
  const [first, ...rest] = segments;
  if (first === undefined) return segments;
  const mapped = lookupAlias(ctx, first);
  return mapped === undefined ? segments : [...mapped, ...rest];
};


const isHashTypePath = (
  resolved: ReadonlyArray<string>,
  ctx: UseContext
): boolean => {
  const leaf = resolved[resolved.length - 1];
  if (leaf === undefined || !HASH_CONTAINERS.has(leaf)) return false;
  if (resolved.length === 1) {
    return (
      !hasAlias(ctx, leaf) ||
      hasWildcard(ctx, "std::collections") ||
      hasWildcard(ctx, "std::collections::hash_map") ||
      hasWildcard(ctx, "std::collections::hash_set")
    );
  }
  const head = resolved[0] ?? "";
  return (
    head === "std" ||
    head === "collections" ||
    head === "hashbrown" ||
    head === "hash_map" ||
    head === "hash_set"
  );
};

const isRandomStateToken = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  end: number,
  ctx: UseContext
): boolean => {
  for (let i = start; i <= end; i += 1) {
    if (tokens[i]?.kind !== "ident") continue;
    const p = readPathAt(tokens, i);
    if (p === undefined) continue;
    const resolved = resolvePath(p.segments, ctx);
    if (A.some(resolved, (s) => s === "RandomState" || s === "DefaultHasher"))
      return true;
    i = p.end;
  }
  return false;
};

const isInteriorMutTokens = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  end: number,
  ctx: UseContext,
  visited: ReadonlySet<string> = new Set(),
  depth = 0
): boolean => {
  if (depth > MAX_TYPE_ALIAS_DEPTH) return false;
  for (let i = start; i <= end; i += 1) {
    const t = tokens[i];
    if (t?.kind !== "ident") continue;
    const p = readPathAt(tokens, i);
    if (p === undefined) continue;
    const resolved = resolvePath(p.segments, ctx);
    if (A.some(resolved, (seg) => INTERIOR_MUT_TYPES.has(seg))) return true;
    if (p.segments.length === 1) {
      const name = p.segments[0] ?? "";
      const alias = lookupTypeAlias(ctx, name);
      if (alias !== undefined) {
        const visitKey = `${String(alias.scopeId)}:${name}`;
        if (!visited.has(visitKey)) {
          const nextVisited = new Set(visited);
          nextVisited.add(visitKey);
          if (
            isInteriorMutTokens(
              alias.rhs,
              0,
              alias.rhs.length - 1,
              { scopes: ctx.scopes, scopeId: alias.scopeId },
              nextVisited,
              depth + 1
            )
          )
            return true;
        }
      }
    }
    i = p.end;
  }
  return false;
};

const isFloatZeroLiteral = (tok: RustToken): boolean => {
  if (tok.kind !== "number" || tok.isFloat !== true) return false;
  const cleaned = Str.replace(
    /(?:f32|f64)$/u,
    ""
  )(Str.replaceAll("_", "")(tok.text));
  const val = Number(cleaned);
  return Number.isFinite(val) && val === 0;
};

const unwrapParens = (
  slice: ReadonlyArray<RustToken>
): ReadonlyArray<RustToken> => {
  let cur = slice;
  while (cur.length >= 2) {
    const head = cur[0];
    const tail = cur[cur.length - 1];
    if (
      head?.kind !== "punct" ||
      head.text !== "(" ||
      tail?.kind !== "punct" ||
      tail.text !== ")"
    )
      break;
    const close = findMatchingClose(cur, 0, "(", ")");
    if (close !== cur.length - 1) break;
    cur = cur.slice(1, -1);
  }
  return cur;
};

const hasTopLevelOperator = (
  slice: ReadonlyArray<RustToken>,
  ops: ReadonlySet<string>
): ReadonlyArray<ReadonlyArray<RustToken>> | undefined => {
  let paren = 0;
  let bracket = 0;
  let brace = 0;
  const parts: Array<ReadonlyArray<RustToken>> = [];
  let segStart = 0;
  for (let i = 0; i < slice.length; i += 1) {
    const t = slice[i];
    if (t?.kind === "punct") {
      if (t.text === "(") paren += 1;
      else if (t.text === ")") paren = Math.max(0, paren - 1);
      else if (t.text === "[") bracket += 1;
      else if (t.text === "]") bracket = Math.max(0, bracket - 1);
      else if (t.text === "{") brace += 1;
      else if (t.text === "}") brace = Math.max(0, brace - 1);
      else if (
        paren === 0 &&
        bracket === 0 &&
        brace === 0 &&
        ops.has(t.text) &&
        i > segStart
      ) {
        parts.push(slice.slice(segStart, i));
        segStart = i + 1;
      }
    }
  }
  if (parts.length === 0) return undefined;
  parts.push(slice.slice(segStart));
  return parts;
};


const isExplicitNonFloatInit = (
  rawSlice: ReadonlyArray<RustToken>
): boolean => {
  const slice = unwrapParens(rawSlice);
  if (slice.length === 0) return false;
  const head = slice[0];
  if (
    head?.kind === "punct" &&
    (head.text === "-" ||
      head.text === "+" ||
      head.text === "&" ||
      head.text === "*")
  ) {
    const rest =
      head.text === "&" && isKw(slice[1], "mut")
        ? slice.slice(2)
        : slice.slice(1);
    return isExplicitNonFloatInit(rest);
  }
  if (slice.length === 1) {
    const only = slice[0];
    if (only === undefined) return false;
    if (only.kind === "str" || only.kind === "char") return true;
    if (isKw(only, "true") || isKw(only, "false")) return true;
    if (
      only.kind === "number" &&
      only.isFloat !== true &&
      INT_SUFFIX_RE.test(only.text)
    )
      return true;
    return false;
  }
  const last = slice[slice.length - 1];
  const prev = slice[slice.length - 2];
  if (
    isKw(prev, "as") &&
    last?.kind === "ident" &&
    FLOAT_NON_FLOAT_CAST_TYPES.has(last.text)
  )
    return true;
  return false;
};

const isDefiniteNonFloatExpr = (
  rawSlice: ReadonlyArray<RustToken>,
  ctx?: UseContext,
  allowIntLiteral = false
): boolean => {
  const slice = unwrapParens(rawSlice);
  if (slice.length === 0) return false;
  const head = slice[0];
  if (
    allowIntLiteral &&
    head?.kind === "punct" &&
    (head.text === "&" ||
      head.text === "*" ||
      head.text === "-" ||
      head.text === "+")
  ) {
    const rest =
      head.text === "&" && isKw(slice[1], "mut")
        ? slice.slice(2)
        : slice.slice(1);
    return isDefiniteNonFloatExpr(rest, ctx, allowIntLiteral);
  }
  if (slice.length === 1) {
    const only = slice[0];
    if (only === undefined) return false;
    if (only.kind === "str" || only.kind === "char") return true;
    if (isKw(only, "true") || isKw(only, "false")) return true;
    if (allowIntLiteral && only.kind === "number" && only.isFloat !== true)
      return true;
    if (
      allowIntLiteral &&
      only.kind === "ident" &&
      ctx !== undefined &&
      isNonFloatVar(ctx, only.text)
    )
      return true;
    return false;
  }
  const last = slice[slice.length - 1];
  const prev = slice[slice.length - 2];
  if (
    isKw(prev, "as") &&
    last?.kind === "ident" &&
    FLOAT_NON_FLOAT_CAST_TYPES.has(last.text)
  )
    return true;
  if (
    last?.kind === "ident" &&
    prev?.kind === "punct" &&
    prev.text === "::" &&
    slice[slice.length - 3]?.kind === "ident" &&
    slice[slice.length - 3]?.text === "Ordering"
  )
    return true;
  return false;
};

const splitTopLevelCommas = (
  slice: ReadonlyArray<RustToken>
): ReadonlyArray<ReadonlyArray<RustToken>> => {
  const parts: Array<ReadonlyArray<RustToken>> = [];
  let depth = 0;
  let start = 0;
  for (let i = 0; i < slice.length; i += 1) {
    const t = slice[i];
    if (t?.kind === "punct") {
      if (t.text === "(" || t.text === "[" || t.text === "{") depth += 1;
      else if (t.text === ")" || t.text === "]" || t.text === "}")
        depth = Math.max(0, depth - 1);
      else if (t.text === "," && depth === 0) {
        parts.push(slice.slice(start, i));
        start = i + 1;
      }
    }
  }
  if (start < slice.length) parts.push(slice.slice(start));
  return parts;
};


const extractLhsOperand = (
  tokens: ReadonlyArray<RustToken>,
  opIdx: number
): ReadonlyArray<RustToken> => {
  let paren = 0;
  let bracket = 0;
  let brace = 0;
  let start = opIdx;
  for (let i = opIdx - 1; i >= 0; i -= 1) {
    const t = tokens[i];
    if (t === undefined) break;
    if (t.kind === "punct") {
      if (t.text === ")") paren += 1;
      else if (t.text === "(") {
        if (paren === 0) break;
        paren -= 1;
      } else if (t.text === "]") bracket += 1;
      else if (t.text === "[") {
        if (bracket === 0) break;
        bracket -= 1;
      } else if (t.text === "}") brace += 1;
      else if (t.text === "{") {
        if (brace === 0) break;
        brace -= 1;
      } else if (
        paren === 0 &&
        bracket === 0 &&
        brace === 0 &&
        (CMP_BOUNDARY_PUNCT.has(t.text) ||
          t.text === "==" ||
          t.text === "!=" ||
          t.text === "<=" ||
          t.text === ">=" ||
          t.text === ":")
      ) {
        break;
      }
    } else if (
      t.kind === "ident" &&
      paren === 0 &&
      bracket === 0 &&
      brace === 0 &&
      CMP_BOUNDARY_KEYWORDS.has(t.text)
    ) {
      break;
    }
    start = i;
  }
  return tokens.slice(start, opIdx);
};

const extractRhsOperand = (
  tokens: ReadonlyArray<RustToken>,
  opIdx: number
): ReadonlyArray<RustToken> => {
  let paren = 0;
  let bracket = 0;
  let brace = 0;
  let end = opIdx + 1;
  for (let i = opIdx + 1; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined) break;
    if (t.kind === "punct") {
      if (t.text === "(") paren += 1;
      else if (t.text === ")") {
        if (paren === 0) break;
        paren -= 1;
      } else if (t.text === "[") bracket += 1;
      else if (t.text === "]") {
        if (bracket === 0) break;
        bracket -= 1;
      } else if (t.text === "{") {
        if (brace === 0 && paren === 0 && bracket === 0) break;
        brace += 1;
      } else if (t.text === "}") {
        if (brace === 0) break;
        brace -= 1;
      } else if (
        paren === 0 &&
        bracket === 0 &&
        brace === 0 &&
        (CMP_BOUNDARY_PUNCT.has(t.text) ||
          t.text === "==" ||
          t.text === "!=" ||
          t.text === "<=" ||
          t.text === ">=")
      ) {
        break;
      }
    }
    end = i + 1;
  }
  return tokens.slice(opIdx + 1, end);
};

const isDirectHashAnnotatedLet = (
  tokens: ReadonlyArray<RustToken>,
  callIdx: number,
  ctx: UseContext
): string | undefined => {
  let letIdx = -1;
  for (let k = callIdx - 1; k >= 0; k -= 1) {
    const kt = tokens[k];
    if (
      kt?.kind === "punct" &&
      (kt.text === ";" || kt.text === "{" || kt.text === "}")
    )
      break;
    if (isKw(kt, "let")) {
      letIdx = k;
      break;
    }
  }
  if (letIdx < 0) return undefined;
  let nmIdx = letIdx + 1;
  if (isKw(tokens[nmIdx], "mut")) nmIdx += 1;
  const nmTok = tokens[nmIdx];
  if (
    nmTok?.kind !== "ident" ||
    tokens[nmIdx + 1]?.kind !== "punct" ||
    tokens[nmIdx + 1]?.text !== ":"
  )
    return undefined;
  let ti = nmIdx + 2;
  while (
    ti < callIdx &&
    ((tokens[ti]?.kind === "punct" && tokens[ti]?.text === "&") ||
      tokens[ti]?.kind === "lifetime" ||
      isKw(tokens[ti], "mut"))
  ) {
    ti += 1;
  }
  const tp = readPathAt(tokens, ti);
  if (tp === undefined) return undefined;
  const check = (
    p: { readonly segments: ReadonlyArray<string> },
    c: UseContext,
    visited: ReadonlySet<string>,
    depth: number
  ): boolean => {
    if (depth > MAX_TYPE_ALIAS_DEPTH) return false;
    const res = resolvePath(p.segments, c);
    if (isHashTypePath(res, c)) return true;
    if (p.segments.length === 1) {
      const name = p.segments[0] ?? "";
      const alias = lookupTypeAlias(c, name);
      if (alias !== undefined) {
        const key = `${String(alias.scopeId)}:${name}`;
        if (!visited.has(key)) {
          const next = new Set(visited);
          next.add(key);
          const ap = readPathAt(alias.rhs, 0);
          if (ap !== undefined)
            return check(
              ap,
              { scopes: c.scopes, scopeId: alias.scopeId },
              next,
              depth + 1
            );
        }
      }
    }
    return false;
  };
  return check(tp, ctx, new Set(), 0) ? nmTok.text : undefined;
};


const statementEnd = (
  tokens: ReadonlyArray<RustToken>,
  from: number
): number => {
  let depth = 0;
  for (let i = from; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t?.kind === "punct") {
      if (t.text === "(" || t.text === "[" || t.text === "{") depth += 1;
      else if (t.text === ")" || t.text === "]" || t.text === "}") {
        if (depth === 0) return i;
        depth -= 1;
      } else if (t.text === ";" && depth === 0) return i;
    }
  }
  return tokens.length;
};


export const rustStdExprOps = {
  extractLhsOperand,
  extractRhsOperand,
  hasTopLevelOperator,
  inRanges,
  isDefiniteNonFloatExpr,
  isDirectHashAnnotatedLet,
  isExplicitNonFloatInit,
  isFloatZeroLiteral,
  isHashTypePath,
  isInteriorMutTokens,
  isRandomStateToken,
  readPathAt,
  resolvePath,
  splitTopLevelCommas,
  statementEnd,
  unwrapParens,
};
