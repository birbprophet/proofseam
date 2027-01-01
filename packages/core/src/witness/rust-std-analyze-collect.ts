import * as A from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import { rustStdExprOps } from "./rust-std-analyze-expr.ts";
import { rustStdScopeUtils } from "./rust-std-analyze-scope-utils.ts";
import {
  rustStdConst,
  type RustToken,
  type UseContext,
} from "./rust-std-analyze-types.ts";

const {
  ARITH_OPS,
  FLOAT_HAZARD_CONSTS,
  FLOAT_NON_FLOAT_CAST_TYPES,
  FORMAT_IDENT_DOLLAR_RE,
  NON_FLOAT_METHODS,
  SAFE_COLLECT_ADAPTERS,
  SAFE_SORT_ITER_METHODS,
  SORT_FLOW_KEYWORDS,
  SORT_METHODS,
} = rustStdConst;

const {
  findMatchingClose,
  hasWildcard,
  isFloatVar,
  isKw,
  skipAngleGenerics,
} = rustStdScopeUtils;
const { hasTopLevelOperator, readPathAt, resolvePath, unwrapParens } =
  rustStdExprOps;

const extractFormatStringBody = (text: string): string | undefined => {
  if (Str.startsWith('"')(text) && Str.endsWith('"')(text) && text.length >= 2)
    return Str.slice(1, text.length - 1)(text);
  if (Str.startsWith("r")(text)) {
    const openQuoteOpt = Str.indexOf('"')(text);
    if (Option.isNone(openQuoteOpt) || openQuoteOpt.value < 1) return undefined;
    const openQuote = openQuoteOpt.value;
    const hashes = openQuote - 1;
    if (text.length < openQuote + 2 + hashes) return undefined;
    for (let k = 1; k <= hashes; k += 1) {
      if (text[k] !== "#") return undefined;
    }
    return Str.slice(openQuote + 1, text.length - 1 - hashes)(text);
  }
  return undefined;
};

const formatStringCapturesVar = (strText: string, varName: string): boolean => {
  const body = extractFormatStringBody(strText);
  if (body === undefined) return false;
  const rawName = `r#${varName}`;
  let idx = 0;
  while (idx < body.length) {
    const ch = body[idx];
    if (ch === "{") {
      if (body[idx + 1] === "{") {
        idx += 2;
        continue;
      }
      const closeRelOpt = Str.indexOf("}")(
        Str.slice(idx + 1, body.length)(body)
      );
      if (Option.isNone(closeRelOpt)) return false;
      const close = idx + 1 + closeRelOpt.value;
      const inner = Str.slice(idx + 1, close)(body);
      const colonOpt = Str.indexOf(":")(inner);
      const argPart = Option.isSome(colonOpt)
        ? Str.slice(0, colonOpt.value)(inner)
        : inner;
      if (argPart === varName || argPart === rawName) return true;
      if (Option.isSome(colonOpt)) {
        const specPart = Str.slice(colonOpt.value + 1, inner.length)(inner);
        FORMAT_IDENT_DOLLAR_RE.lastIndex = 0;
        let match = FORMAT_IDENT_DOLLAR_RE.exec(specPart);
        while (match !== null) {
          if (match[1] === varName) return true;
          match = FORMAT_IDENT_DOLLAR_RE.exec(specPart);
        }
      }
      idx = close + 1;
      continue;
    }
    idx += 1;
  }
  return false;
};

const macroCallCapturesVarInFormat = (
  tokens: ReadonlyArray<RustToken>,
  bangIdx: number,
  varName: string
): boolean => {
  if (tokens[bangIdx - 1]?.kind !== "ident") return false;
  const openTok = tokens[bangIdx + 1];
  if (
    openTok?.kind !== "punct" ||
    (openTok.text !== "(" && openTok.text !== "[" && openTok.text !== "{")
  )
    return false;
  let closeText = "}";
  if (openTok.text === "(") closeText = ")";
  else if (openTok.text === "[") closeText = "]";
  const closeIdx = findMatchingClose(
    tokens,
    bangIdx + 1,
    openTok.text,
    closeText
  );
  if (closeIdx < 0) return true;
  for (let k = bangIdx + 2; k < closeIdx; k += 1) {
    const tk = tokens[k];
    if (tk?.kind === "str" && formatStringCapturesVar(tk.text, varName))
      return true;
  }
  return false;
};

const classifyCollectChain = (
  tokens: ReadonlyArray<RustToken>,
  iterIdx: number,
  stmtEndIdx: number
): "btree" | "collect" | undefined => {
  const iterTok = tokens[iterIdx];
  const iterMethodTok = tokens[iterIdx + 1];
  if (
    iterTok?.kind !== "punct" ||
    iterTok.text !== "." ||
    iterMethodTok?.kind !== "ident" ||
    iterMethodTok.isRaw === true ||
    !SAFE_SORT_ITER_METHODS.has(iterMethodTok.text) ||
    tokens[iterIdx + 2]?.kind !== "punct" ||
    tokens[iterIdx + 2]?.text !== "("
  )
    return undefined;
  const iterClose = findMatchingClose(tokens, iterIdx + 2, "(", ")");
  if (iterClose < 0 || iterClose >= stmtEndIdx) return undefined;
  let cursor = iterClose + 1;
  while (cursor < stmtEndIdx) {
    const dotTok = tokens[cursor];
    const methodTok = tokens[cursor + 1];
    if (
      dotTok?.kind !== "punct" ||
      dotTok.text !== "." ||
      methodTok?.kind !== "ident" ||
      methodTok.isRaw === true
    )
      return undefined;
    let afterMethod = cursor + 2;
    let turboStart = -1;
    if (
      tokens[afterMethod]?.kind === "punct" &&
      tokens[afterMethod]?.text === "::" &&
      tokens[afterMethod + 1]?.kind === "punct" &&
      tokens[afterMethod + 1]?.text === "<"
    ) {
      const closeG = skipAngleGenerics(tokens, afterMethod + 1);
      if (closeG < 0 || closeG >= stmtEndIdx) return undefined;
      turboStart = afterMethod + 2;
      afterMethod = closeG + 1;
    }
    if (
      tokens[afterMethod]?.kind !== "punct" ||
      tokens[afterMethod]?.text !== "("
    )
      return undefined;
    const callClose = findMatchingClose(tokens, afterMethod, "(", ")");
    if (callClose < 0 || callClose >= stmtEndIdx) return undefined;
    if (methodTok.text === "collect") {
      const trailingEnd =
        callClose + 1 === stmtEndIdx ||
        (callClose + 2 === stmtEndIdx &&
          tokens[callClose + 1]?.kind === "punct" &&
          tokens[callClose + 1]?.text === "?");
      if (!trailingEnd) return undefined;
      if (turboStart >= 0) {
        const target = readPathAt(tokens, turboStart);
        const leaf = target?.segments[target.segments.length - 1];
        if (leaf === "BTreeMap" || leaf === "BTreeSet") return "btree";
      }
      return "collect";
    }
    if (!SAFE_COLLECT_ADAPTERS.has(methodTok.text)) return undefined;
    cursor = callClose + 1;
  }
  return undefined;
};

const isCollectedIntoSortedVar = (
  tokens: ReadonlyArray<RustToken>,
  iterIdx: number,
  stmtEndIdx: number
): boolean => {
  const chainKind = classifyCollectChain(tokens, iterIdx, stmtEndIdx);
  if (chainKind === "btree") return true;
  if (chainKind !== "collect") return false;
  let letIdx = -1;
  for (let i = iterIdx - 1; i >= 0; i -= 1) {
    const t = tokens[i];
    if (
      t?.kind === "punct" &&
      (t.text === ";" || t.text === "{" || t.text === "}")
    )
      break;
    if (isKw(t, "let")) {
      letIdx = i;
      break;
    }
  }
  if (letIdx < 0) return false;
  let nameIdx = letIdx + 1;
  if (isKw(tokens[nameIdx], "mut")) nameIdx += 1;
  const boundTok = tokens[nameIdx];
  if (boundTok?.kind !== "ident") return false;
  const boundName = boundTok.text;
  const endTok = tokens[stmtEndIdx];
  if (endTok?.kind !== "punct" || endTok.text !== ";") return false;
  for (let i = stmtEndIdx + 1; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined) return false;
    if (t.kind === "punct" && (t.text === "{" || t.text === "}")) return false;
    if (
      t.kind === "punct" &&
      t.text === "!" &&
      macroCallCapturesVarInFormat(tokens, i, boundName)
    )
      return false;
    if (
      t.kind === "ident" &&
      t.isRaw !== true &&
      SORT_FLOW_KEYWORDS.has(t.text)
    )
      return false;
    if (t.kind === "ident" && t.text === boundName) {
      const prev = tokens[i - 1];
      if (prev?.kind === "punct" && (prev.text === "." || prev.text === "::"))
        continue;
      const isSortStmt =
        prev?.kind === "punct" &&
        prev.text === ";" &&
        tokens[i + 1]?.kind === "punct" &&
        tokens[i + 1]?.text === "." &&
        tokens[i + 2]?.kind === "ident" &&
        tokens[i + 2]?.isRaw !== true &&
        SORT_METHODS.has(tokens[i + 2]?.text ?? "") &&
        tokens[i + 3]?.kind === "punct" &&
        tokens[i + 3]?.text === "(";
      if (!isSortStmt) return false;
      const closeArgs = findMatchingClose(tokens, i + 3, "(", ")");
      if (closeArgs < 0) return false;
      for (let a = i + 4; a < closeArgs; a += 1) {
        const at = tokens[a];
        const aprev = tokens[a - 1];
        if (
          at?.kind === "punct" &&
          at.text === "!" &&
          macroCallCapturesVarInFormat(tokens, a, boundName)
        )
          return false;
        if (
          at?.kind === "ident" &&
          at.text === boundName &&
          !(
            aprev?.kind === "punct" &&
            (aprev.text === "." || aprev.text === "::")
          )
        )
          return false;
      }
      return true;
    }
  }
  return false;
};


const findCallFnNameIdx = (slice: ReadonlyArray<RustToken>): number => {
  const last = slice[slice.length - 1];
  if (last?.kind !== "punct" || last.text !== ")") return -1;
  let depth = 0;
  let openIdx = -1;
  for (let i = slice.length - 1; i >= 0; i -= 1) {
    const t = slice[i];
    if (t?.kind === "punct") {
      if (t.text === ")") depth += 1;
      else if (t.text === "(") {
        depth -= 1;
        if (depth === 0) {
          openIdx = i;
          break;
        }
      }
    }
  }
  if (openIdx < 2) return -1;
  let fnNameIdx = openIdx - 1;
  if (slice[fnNameIdx]?.kind === "punct" && slice[fnNameIdx]?.text === ">") {
    let gDepth = 0;
    for (let k = fnNameIdx; k >= 0; k -= 1) {
      const gt = slice[k];
      if (gt?.kind === "punct") {
        if (gt.text === ">") gDepth += 1;
        else if (gt.text === "<") {
          gDepth -= 1;
          if (gDepth === 0) {
            fnNameIdx =
              k >= 2 &&
              slice[k - 1]?.kind === "punct" &&
              slice[k - 1]?.text === "::"
                ? k - 2
                : k - 1;
            break;
          }
        }
      }
    }
  }
  return fnNameIdx;
};

const classifyFloatPrefix = (
  rawSlice: ReadonlyArray<RustToken>,
  ctx: UseContext,
  recurse: (s: ReadonlyArray<RustToken>, c: UseContext) => boolean
): boolean | undefined => {
  const slice = unwrapParens(rawSlice);
  if (slice.length === 0) return false;
  const last = slice[slice.length - 1];
  const prev = slice[slice.length - 2];
  if (isKw(prev, "as") && last?.kind === "ident") {
    if (last.text === "f64" || last.text === "f32") return true;
    if (FLOAT_NON_FLOAT_CAST_TYPES.has(last.text)) return false;
  }
  if (slice.length === 1) {
    const only = slice[0];
    if (only === undefined) return false;
    if (only.kind === "number") return only.isFloat === true;
    if (only.kind === "ident") return isFloatVar(ctx, only.text);
    return false;
  }
  const head = slice[0];
  if (
    head?.kind === "punct" &&
    (head.text === "-" ||
      head.text === "+" ||
      head.text === "*" ||
      head.text === "&")
  ) {
    const rest =
      head.text === "&" && isKw(slice[1], "mut")
        ? slice.slice(2)
        : slice.slice(1);
    return recurse(rest, ctx);
  }
  const arithParts = hasTopLevelOperator(slice, ARITH_OPS);
  if (arithParts !== undefined) {
    return A.some(arithParts, (part) => recurse(part, ctx));
  }
  return undefined;
};

const classifyFloatSuffix = (
  slice: ReadonlyArray<RustToken>,
  ctx: UseContext
): boolean => {
  const last = slice[slice.length - 1];
  const prev = slice[slice.length - 2];
  if (last?.kind === "ident" && prev?.kind === "punct" && prev.text === ".") {
    return isFloatVar(ctx, last.text);
  }
  const fullPath = readPathAt(slice, 0);
  if (fullPath !== undefined && fullPath.end === slice.length - 1) {
    const resolved = resolvePath(fullPath.segments, ctx);
    const owner = resolved[resolved.length - 2];
    const leaf = resolved[resolved.length - 1] ?? "";
    if (owner === "f64" || owner === "f32") return true;
    if (
      resolved.length === 1 &&
      FLOAT_HAZARD_CONSTS.has(leaf) &&
      (hasWildcard(ctx, "std::f64") ||
        hasWildcard(ctx, "std::f32") ||
        hasWildcard(ctx, "core::f64") ||
        hasWildcard(ctx, "core::f32"))
    )
      return true;
  }
  return false;
};

const isFloatAssocCall = (
  slice: ReadonlyArray<RustToken>,
  fnTokText: string,
  ctx: UseContext
): boolean => {
  const prefix = readPathAt(slice, 0);
  if (prefix === undefined) return false;
  const resolved = resolvePath(prefix.segments, ctx);
  const owner = resolved[resolved.length - 2];
  return (
    (owner === "f64" || owner === "f32") && !NON_FLOAT_METHODS.has(fnTokText)
  );
};

export const rustStdCollectOps = {
  classifyFloatPrefix,
  classifyFloatSuffix,
  findCallFnNameIdx,
  isCollectedIntoSortedVar,
  isFloatAssocCall,
};
