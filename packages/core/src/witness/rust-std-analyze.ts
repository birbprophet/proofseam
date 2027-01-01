import * as A from "effect/Array";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { rustStdCollectOps } from "./rust-std-analyze-collect.ts";
import { rustStdExprOps } from "./rust-std-analyze-expr.ts";
import { rustStdFindingOps } from "./rust-std-analyze-findings.ts";
import { type LexCursor, rustStdLexerOps } from "./rust-std-analyze-lexer.ts";
import { rustStdPassOps } from "./rust-std-analyze-passes.ts";
import { rustStdScopeUtils } from "./rust-std-analyze-scope-utils.ts";
import { rustStdScopeOps } from "./rust-std-analyze-scopes.ts";
import {
  type AnalyzeLang,
  type RustLexResult,
  rustStdConst,
  type RustStdFinding,
  type RustToken,
  type UseContext,
} from "./rust-std-analyze-types.ts";

export {
  AnalyzeLang,
  type RustLexResult,
  type RustStdFinding,
  RustStdFindingKind,
  type RustToken,
  type RustTokenKind,
} from "./rust-std-analyze-types.ts";

const {
  AUTO_SRC_RE,
  FLOAT_HAZARD_CONSTS,
  FLOAT_METHODS,
  HASH_CTORS,
  HASH_HASHER_CTORS,
  HASH_ITER_METHODS,
  NON_FLOAT_METHODS,
  RUST_SKIP_DIRS,
  RUST_SKIP_RE,
  RUST_SRC_RE,
  TS_SKIP_DIRS,
  TS_SKIP_RE,
  TS_SRC_RE,
  byCanonicalFinding,
} = rustStdConst;

const {
  classifyFloatPrefix,
  classifyFloatSuffix,
  findCallFnNameIdx,
  isCollectedIntoSortedVar,
  isFloatAssocCall,
} = rustStdCollectOps;
const {
  extractLhsOperand,
  extractRhsOperand,
  inRanges,
  isDefiniteNonFloatExpr,
  isHashTypePath,
  isInteriorMutTokens,
  isRandomStateToken,
  readPathAt,
  resolvePath,
  statementEnd,
  unwrapParens,
} = rustStdExprOps;
const { findMatchingClose, isHashVar, isKw, scopeCtx } = rustStdScopeUtils;

export const sourceReForLang = (lang: AnalyzeLang): RegExp => {
  if (lang === "rust") return RUST_SRC_RE;
  if (lang === "auto") return AUTO_SRC_RE;
  return TS_SRC_RE;
};

export const skipDirsForLang = (lang: AnalyzeLang): ReadonlySet<string> =>
  lang === "rust" ? RUST_SKIP_DIRS : TS_SKIP_DIRS;

export const skipReForLang = (lang: AnalyzeLang): RegExp =>
  lang === "rust" ? RUST_SKIP_RE : TS_SKIP_RE;

export const shouldSkipRelForLang = (input: {
  readonly lang: AnalyzeLang;
  readonly rel: string;
}): boolean =>
  input.lang === "auto"
    ? TS_SKIP_RE.test(input.rel) ||
      (RUST_SRC_RE.test(input.rel) && RUST_SKIP_RE.test(input.rel))
    : skipReForLang(input.lang).test(input.rel);

export const tokenizeRustSource = (source: string): RustLexResult => {
  const tokens: Array<RustToken> = [];
  const n = source.length;
  const cur: LexCursor = { source, n, tokens, i: 0, line: 1, col: 1 };
  const step = (count: number) => rustStdLexerOps.step(cur, count);
  const fail = (
    unclosedLine: number,
    unclosedColumn: number,
    unclosedReason: string
  ): RustLexResult => ({
    tokens,
    closed: false,
    unclosedLine,
    unclosedColumn,
    unclosedReason,
  });

  const scanRawStringAt = (
    prefixLen: number,
    startLine: number,
    startCol: number
  ): "none" | "ok" | "unclosed" => {
    let j = cur.i + prefixLen;
    let hashes = 0;
    while (j < n && source[j] === "#") {
      hashes += 1;
      j += 1;
    }
    if (j >= n || source[j] !== '"') return "none";
    const startIdx = cur.i;
    step(j - cur.i + 1);
    while (cur.i < n) {
      if (source[cur.i] === '"') {
        const i = cur.i;
        let matched = true;
        for (let h = 0; h < hashes; h += 1) {
          if (source[i + 1 + h] !== "#") {
            matched = false;
            break;
          }
        }
        if (matched) {
          step(1 + hashes);
          tokens.push({
            kind: "str",
            text: Str.slice(startIdx, cur.i)(source),
            line: startLine,
            column: startCol,
          });
          return "ok";
        }
      }
      step(1);
    }
    return "unclosed";
  };

  while (cur.i < n) {
    const c = source[cur.i] ?? "";
    if (c === " " || c === "\t" || c === "\r" || c === "\n") {
      step(1);
      continue;
    }
    if (c === "/" && source[cur.i + 1] === "/") {
      step(2);
      while (cur.i < n && source[cur.i] !== "\n") step(1);
      continue;
    }
    if (c === "/" && source[cur.i + 1] === "*") {
      const [startLine, startCol] = [cur.line, cur.col];
      let depth = 1;
      step(2);
      while (cur.i < n && depth > 0) {
        const i = cur.i;
        if (source[i] === "/" && source[i + 1] === "*") {
          depth += 1;
          step(2);
        } else if (source[i] === "*" && source[i + 1] === "/") {
          depth -= 1;
          step(2);
        } else {
          step(1);
        }
      }
      if (depth > 0) return fail(startLine, startCol, "Unclosed block comment");
      continue;
    }

    const [startLine, startCol] = [cur.line, cur.col];
    if ((c === "b" || c === "c") && source[cur.i + 1] === "r") {
      const rawRes = scanRawStringAt(2, startLine, startCol);
      if (rawRes === "unclosed")
        return fail(startLine, startCol, "Unclosed raw string literal");
      if (rawRes === "ok") continue;
    }
    if (c === "r") {
      const rawRes = scanRawStringAt(1, startLine, startCol);
      if (rawRes === "unclosed")
        return fail(startLine, startCol, "Unclosed raw string literal");
      if (rawRes === "ok") continue;
    }
    const err = rustStdLexerOps.scanRegularToken(cur, c, startLine, startCol);
    if (err !== null) return fail(startLine, startCol, err);
  }

  return { tokens, closed: true };
};

const classifyFloatExpr = (
  rawSlice: ReadonlyArray<RustToken>,
  ctx: UseContext
): boolean => {
  const pre = classifyFloatPrefix(rawSlice, ctx, classifyFloatExpr);
  if (pre !== undefined) return pre;
  const slice = unwrapParens(rawSlice);
  const last = slice[slice.length - 1];
  if (last?.kind === "punct" && last.text === ")") {
    const fnNameIdx = findCallFnNameIdx(slice);
    if (fnNameIdx >= 1) {
      const fnTok = slice[fnNameIdx];
      const dotTok = slice[fnNameIdx - 1];
      if (
        fnTok?.kind === "ident" &&
        dotTok?.kind === "punct" &&
        dotTok.text === "."
      ) {
        if (NON_FLOAT_METHODS.has(fnTok.text)) return false;
        if (FLOAT_METHODS.has(fnTok.text)) return true;
        if (
          fnTok.text === "abs" ||
          fnTok.text === "min" ||
          fnTok.text === "max" ||
          fnTok.text === "clamp" ||
          fnTok.text === "signum"
        )
          return classifyFloatExpr(slice.slice(0, fnNameIdx - 1), ctx);
        return false;
      }
      if (
        fnTok?.kind === "ident" &&
        dotTok?.kind === "punct" &&
        dotTok.text === "::"
      )
        return isFloatAssocCall(slice, fnTok.text, ctx);
    }
  }
  return classifyFloatSuffix(slice, ctx);
};

export const analyzeRustStdSource = (input: {
  readonly source: string;
  readonly filename: string;
}): ReadonlyArray<RustStdFinding> => {
  const { source, filename } = input;
  const lex = tokenizeRustSource(source);
  const out: Array<RustStdFinding> = [];
  const seen = new Set<string>();
  const record = (finding: RustStdFinding) => {
    const key = `${String(finding.line)}:${finding.kind}:${finding.symbol}`;
    if (seen.has(key)) return;
    seen.add(key);
    out.push(finding);
  };

  if (!lex.closed) {
    record({
      kind: "unclosed-rust-token",
      code: "PROOFSEAM_ANALYZER_REFUSAL",
      file: filename,
      line: lex.unclosedLine ?? 1,
      column: lex.unclosedColumn ?? 1,
      symbol: "unclosed-token",
      message: `[rust:unclosed-rust-token] ${lex.unclosedReason ?? "Unclosed Rust comment or literal"}`,
    });
    return out;
  }

  const tokens = lex.tokens;
  const scopes = rustStdScopeOps.buildScopeTable(tokens, classifyFloatExpr);
  const macroRanges: Array<readonly [number, number]> = [];

  for (let i = 0; i < tokens.length; i += 1) {
    if (inRanges(scopes.useRanges, i)) continue;
    const tok = tokens[i];
    if (tok === undefined) continue;
    const ctx = scopeCtx(scopes, i);

    if (isKw(tok, "static")) {
      if (inRanges(macroRanges, i)) continue;
      const next = tokens[i + 1];
      if (next?.kind === "ident" && next.text === "mut") {
        rustStdFindingOps.recordStaticMut(tokens, i, tok, filename, record);
        continue;
      }
      if (next?.kind === "ident") {
        const nameIdx = next.text === "ref" ? i + 2 : i + 1;
        const nameTok = tokens[nameIdx];
        if (
          nameTok?.kind === "ident" &&
          tokens[nameIdx + 1]?.kind === "punct" &&
          tokens[nameIdx + 1]?.text === ":"
        ) {
          const endIdx = statementEnd(tokens, nameIdx + 2);
          if (isInteriorMutTokens(tokens, nameIdx + 2, endIdx - 1, ctx)) {
            rustStdFindingOps.recordStaticInteriorMut(
              tok,
              nameTok.text,
              filename,
              record
            );
          }
        }
      }
      continue;
    }

    if (
      tok.kind === "ident" &&
      (tok.text === "lazy_static" || tok.text === "thread_local") &&
      tokens[i + 1]?.kind === "punct" &&
      tokens[i + 1]?.text === "!" &&
      tokens[i + 2]?.kind === "punct" &&
      (tokens[i + 2]?.text === "{" ||
        tokens[i + 2]?.text === "(" ||
        tokens[i + 2]?.text === "[")
    ) {
      const openCh = tokens[i + 2]?.text ?? "{";
      let closeCh = "]";
      if (openCh === "{") closeCh = "}";
      else if (openCh === "(") closeCh = ")";
      const closeIdx = findMatchingClose(tokens, i + 2, openCh, closeCh);
      if (closeIdx > i + 2) {
        macroRanges.push([i + 2, closeIdx]);
        for (let k = i + 3; k < closeIdx; k += 1) {
          if (tokens[k]?.kind !== "ident" || tokens[k]?.text !== "static")
            continue;
          const afterStatic = tokens[k + 1];
          if (afterStatic?.kind === "ident" && afterStatic.text === "mut") {
            rustStdFindingOps.recordMacroStaticMut(
              tokens,
              k,
              tok,
              filename,
              record
            );
            continue;
          }
          const nmIdx =
            afterStatic?.kind === "ident" && afterStatic.text === "ref"
              ? k + 2
              : k + 1;
          const nmTok = tokens[nmIdx];
          if (
            nmTok?.kind === "ident" &&
            tokens[nmIdx + 1]?.kind === "punct" &&
            tokens[nmIdx + 1]?.text === ":"
          ) {
            const endStmt = Math.min(closeIdx, statementEnd(tokens, nmIdx + 2));
            if (isInteriorMutTokens(tokens, nmIdx + 2, endStmt - 1, ctx)) {
              rustStdFindingOps.recordMacroInteriorMut(
                tokens,
                k,
                tok,
                nmTok.text,
                filename,
                record
              );
            }
            k = endStmt;
          }
        }
      }
      continue;
    }

    if (
      tok.kind === "punct" &&
      tok.text === "#" &&
      tokens[i + 1]?.text === "["
    ) {
      const attrEnd = findMatchingClose(tokens, i + 1, "[", "]");
      if (attrEnd > i + 1) {
        let hasSerialize = false;
        let inDerive = false;
        for (let k = i + 2; k < attrEnd; k += 1) {
          if (tokens[k]?.kind === "ident" && tokens[k]?.text === "derive")
            inDerive = true;
          if (
            inDerive &&
            tokens[k]?.kind === "ident" &&
            tokens[k]?.text === "Serialize"
          )
            hasSerialize = true;
        }
        if (hasSerialize) {
          rustStdPassOps.scanSerializeStructBody(
            tokens,
            attrEnd,
            scopes,
            filename,
            record
          );
        }
      }
      continue;
    }

    if (tok.kind === "ident" && tok.text === "for") {
      rustStdPassOps.checkForInHash(tokens, i, tok, ctx, filename, record);
      continue;
    }

    if (
      tok.kind === "punct" &&
      tok.text === "." &&
      tokens[i + 1]?.kind === "ident" &&
      tokens[i + 1]?.text === "partial_cmp" &&
      tokens[i + 2]?.kind === "punct" &&
      tokens[i + 2]?.text === "("
    ) {
      rustStdFindingOps.checkMethodPartialCmpUnwrap(
        tokens,
        i,
        tok,
        ctx,
        filename,
        record
      );
      continue;
    }

    if (
      tok.kind === "punct" &&
      tok.text === "." &&
      tokens[i + 1]?.kind === "ident" &&
      HASH_ITER_METHODS.has(tokens[i + 1]?.text ?? "") &&
      tokens[i + 2]?.kind === "punct" &&
      tokens[i + 2]?.text === "("
    ) {
      const recv = tokens[i - 1];
      if (recv?.kind === "ident" && isHashVar(ctx, recv.text)) {
        const endIdx = statementEnd(tokens, i);
        if (!isCollectedIntoSortedVar(tokens, i, endIdx)) {
          rustStdFindingOps.recordHashIter(
            tokens,
            i,
            tok,
            recv.text,
            filename,
            record
          );
        }
      }
      continue;
    }

    if (
      tok.kind === "punct" &&
      tok.text === "." &&
      tokens[i + 1]?.kind === "ident" &&
      tokens[i + 1]?.text === "collect"
    ) {
      rustStdPassOps.checkCollectHash(tokens, i, tok, ctx, filename, record);
      continue;
    }

    if (tok.kind === "punct" && (tok.text === "==" || tok.text === "!=")) {
      const lhs = extractLhsOperand(tokens, i);
      const rhs = extractRhsOperand(tokens, i);
      if (
        !isDefiniteNonFloatExpr(lhs, ctx) &&
        !isDefiniteNonFloatExpr(rhs, ctx) &&
        (classifyFloatExpr(lhs, ctx) || classifyFloatExpr(rhs, ctx))
      )
        rustStdFindingOps.recordFloatEq(tok, filename, record);
      continue;
    }

    if (tok.kind === "punct" && tok.text === "/") {
      rustStdPassOps.checkDivByFloatZero(tokens, i, tok, filename, record);
      continue;
    }

    if (
      tok.kind === "ident" ||
      (tok.kind === "punct" &&
        tok.text === "::" &&
        tokens[i + 1]?.kind === "ident")
    ) {
      const prev = tokens[i - 1];
      if (prev?.kind === "punct" && (prev.text === "." || prev.text === "::"))
        continue;
      const pathHit = readPathAt(tokens, i);
      if (pathHit === undefined) continue;
      const resolved = resolvePath(pathHit.segments, ctx);
      const joined = A.join(resolved, "::");
      const last = resolved[resolved.length - 1] ?? "";
      const prevSeg = resolved[resolved.length - 2];
      const nextTok = tokens[pathHit.end + 1];
      const isCallOrPath =
        pathHit.segments.length >= 2 ||
        (nextTok?.kind === "punct" &&
          (nextTok.text === "(" || nextTok.text === "::"));

      rustStdPassOps.checkQualifiedPartialCmp(
        tokens,
        pathHit,
        last,
        prevSeg,
        nextTok,
        ctx,
        filename,
        record
      );

      if (
        (prevSeg === "f64" || prevSeg === "f32") &&
        FLOAT_HAZARD_CONSTS.has(last)
      ) {
        rustStdFindingOps.recordFloatConst(
          prevSeg,
          last,
          pathHit,
          filename,
          record
        );
      } else {
        rustStdPassOps.checkWildcardFloatConst(
          resolved,
          last,
          ctx,
          pathHit,
          filename,
          record
        );
      }

      const ownerPath = resolved.slice(0, -1);
      if (isHashTypePath(ownerPath, ctx)) {
        const container = ownerPath[ownerPath.length - 1] ?? "HashMap";
        if (HASH_CTORS.has(last)) {
          rustStdFindingOps.recordHashCtor(
            container,
            last,
            pathHit,
            filename,
            false,
            record
          );
        } else if (
          HASH_HASHER_CTORS.has(last) &&
          nextTok?.kind === "punct" &&
          nextTok.text === "("
        ) {
          const closeArgs = findMatchingClose(
            tokens,
            pathHit.end + 1,
            "(",
            ")"
          );
          if (
            closeArgs > pathHit.end + 1 &&
            isRandomStateToken(tokens, pathHit.end + 2, closeArgs - 1, ctx)
          ) {
            rustStdFindingOps.recordHashCtor(
              container,
              last,
              pathHit,
              filename,
              true,
              record
            );
          }
        }
      }

      rustStdPassOps.checkDefaultRandomStateAndSerialize(
        tokens,
        i,
        pathHit,
        joined,
        last,
        prevSeg,
        nextTok,
        ctx,
        filename,
        record
      );

      const { isWallClock, isOsRng } = rustStdPassOps.classifyWallClockAndOsRng(
        resolved,
        last,
        prevSeg,
        prev,
        nextTok,
        isCallOrPath,
        ctx
      );

      if (isWallClock || isOsRng) {
        rustStdFindingOps.recordWallClockOrOsRng(
          tokens,
          i,
          pathHit,
          joined,
          filename,
          record
        );
      }

      if (!inRanges(macroRanges, pathHit.end)) i = pathHit.end;
    }
  }

  return A.sort(byCanonicalFinding)(out);
};

export const collectRustStdDiagnostics = (input: {
  readonly source: string;
  readonly filename: string;
}): ReadonlyArray<C.DiagnosticFinding> =>
  A.map(analyzeRustStdSource(input), (f) => ({
    code: f.code,
    severity: "error" as const,
    file: f.file,
    line: f.line,
    message: f.message,
  }));
