import * as Arr from "effect/Array";
import * as Result from "effect/Result";

import { type ExtractionError, lexOps } from "./lex-common.ts";
import type { RustToken } from "./rust-lex.ts";

const { extFail } = lexOps;

const isRustCfgAttr = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  end: number
): boolean => {
  let j = start + 1;
  if (tokens[j]?.kind === "symbol" && tokens[j]?.text === "!") j += 1;
  if (tokens[j]?.kind !== "symbol" || tokens[j]?.text !== "[") return false;
  j += 1;
  const limit = Math.min(end, tokens.length) - 1;
  let pDepth = 0;
  let expectPathSeg = true;
  while (j < limit) {
    const t = tokens[j];
    if (t === undefined) break;
    if (t.kind === "symbol") {
      if (t.text === "(" || t.text === "[" || t.text === "{") {
        pDepth += 1;
        expectPathSeg = false;
      } else if (t.text === ")" || t.text === "]" || t.text === "}") {
        if (pDepth > 0) pDepth -= 1;
      } else if (pDepth === 0 && t.text === ",") {
        expectPathSeg = true;
      } else if (pDepth === 0 && t.text === "::") {
        expectPathSeg = true;
      } else if (pDepth === 0 && t.text === "=") {
        expectPathSeg = false;
      }
      j += 1;
      continue;
    }
    if (pDepth === 0 && expectPathSeg && t.kind === "ident") {
      if (t.text === "cfg" || t.text === "cfg_attr") return true;
      expectPathSeg = false;
    }
    j += 1;
  }
  return false;
};

export interface RustItemScope {
  readonly atModuleLevel: boolean;
  readonly scope: ReadonlyArray<string>;
  readonly hasCfg: boolean;
  readonly inMacro: boolean;
}

export interface RustBraceFrame {
  readonly kind: "mod" | "other";
  readonly name: string | null;
  readonly hasCfg: boolean;
}

const findBalancedRustDelimiterEnd = (
  tokens: ReadonlyArray<RustToken>,
  openIdx: number
): number => {
  const opener = tokens[openIdx];
  if (opener === undefined || opener.kind !== "symbol") return -1;
  const openChar = opener.text;
  if (openChar !== "(" && openChar !== "[" && openChar !== "{") return -1;
  let closeChar = "}";
  if (openChar === "(") closeChar = ")";
  else if (openChar === "[") closeChar = "]";
  const stack: Array<string> = [closeChar];
  for (let j = openIdx + 1; j < tokens.length; j += 1) {
    const cur = tokens[j];
    if (cur === undefined || cur.kind !== "symbol") continue;
    if (cur.text === "(") stack.push(")");
    else if (cur.text === "[") stack.push("]");
    else if (cur.text === "{") stack.push("}");
    else if (cur.text === ")" || cur.text === "]" || cur.text === "}") {
      const expected = stack.pop();
      if (expected !== cur.text) return -1;
      if (stack.length === 0) return j + 1;
    }
  }
  return -1;
};

export const analyzeRustScopes = (
  tokens: ReadonlyArray<RustToken>
): Result.Result<ReadonlyArray<RustItemScope>, ExtractionError> => {
  const result: Array<RustItemScope> = [];
  const frames: Array<RustBraceFrame> = [];
  let fileHasCfg = false;
  let pendingCfg = false;
  let pendingMod: { readonly name: string; readonly hasCfg: boolean } | null =
    null;

  const isAtModLevel = (): boolean =>
    Arr.every(frames, (f) => f.kind === "mod");

  const enclosingHasCfg = (): boolean =>
    fileHasCfg || Arr.some(frames, (f) => f.hasCfg);

  const currentScope = (): ReadonlyArray<string> => {
    const names: Array<string> = [];
    for (const f of frames) {
      if (f.kind === "mod" && f.name !== null) names.push(f.name);
    }
    return names;
  };

  let i = 0;
  while (i < tokens.length) {
    const t = tokens[i];
    if (t === undefined) break;

    if (
      t.kind === "symbol" &&
      t.text === "#" &&
      tokens[i + 1]?.kind === "symbol" &&
      tokens[i + 1]?.text === "!" &&
      tokens[i + 2]?.kind === "symbol" &&
      tokens[i + 2]?.text === "["
    ) {
      const end = skipRustAttr(tokens, i);
      const isCfg = isRustCfgAttr(tokens, i, end);
      if (isCfg && isAtModLevel()) {
        if (frames.length === 0) {
          fileHasCfg = true;
        } else {
          const topIdx = frames.length - 1;
          const top = frames[topIdx];
          if (top !== undefined) frames[topIdx] = { ...top, hasCfg: true };
        }
      }
      while (i < end && i < tokens.length) {
        result.push({
          atModuleLevel: isAtModLevel(),
          scope: currentScope(),
          hasCfg: enclosingHasCfg() || pendingCfg,
          inMacro: false,
        });
        i += 1;
      }
      continue;
    }

    if (
      t.kind === "symbol" &&
      t.text === "#" &&
      tokens[i + 1]?.kind === "symbol" &&
      tokens[i + 1]?.text === "["
    ) {
      const end = skipRustAttr(tokens, i);
      if (isRustCfgAttr(tokens, i, end)) pendingCfg = true;
      while (i < end && i < tokens.length) {
        result.push({
          atModuleLevel: isAtModLevel(),
          scope: currentScope(),
          hasCfg: enclosingHasCfg() || pendingCfg,
          inMacro: false,
        });
        i += 1;
      }
      continue;
    }

    if (
      t.kind === "ident" &&
      t.text === "macro_rules" &&
      tokens[i + 1]?.kind === "symbol" &&
      tokens[i + 1]?.text === "!" &&
      tokens[i + 2]?.kind === "ident" &&
      tokens[i + 3]?.kind === "symbol" &&
      (tokens[i + 3]?.text === "(" ||
        tokens[i + 3]?.text === "[" ||
        tokens[i + 3]?.text === "{")
    ) {
      let end = findBalancedRustDelimiterEnd(tokens, i + 3);
      if (end < 0)
        return extFail(
          "unparseable-expression",
          "Unterminated Rust macro_rules! token tree"
        );
      if (
        tokens[i + 3]?.text !== "{" &&
        tokens[end]?.kind === "symbol" &&
        tokens[end]?.text === ";"
      )
        end += 1;
      const atMod = isAtModLevel();
      const cfg = enclosingHasCfg() || pendingCfg;
      const scope = currentScope();
      while (i < end && i < tokens.length) {
        result.push({
          atModuleLevel: atMod,
          scope,
          hasCfg: cfg,
          inMacro: true,
        });
        i += 1;
      }
      pendingMod = null;
      pendingCfg = false;
      continue;
    }

    if (
      t.kind === "ident" &&
      tokens[i + 1]?.kind === "symbol" &&
      tokens[i + 1]?.text === "!" &&
      tokens[i + 2]?.kind === "symbol" &&
      (tokens[i + 2]?.text === "(" ||
        tokens[i + 2]?.text === "[" ||
        tokens[i + 2]?.text === "{")
    ) {
      const end = findBalancedRustDelimiterEnd(tokens, i + 2);
      if (end < 0)
        return extFail(
          "unparseable-expression",
          `Unterminated Rust macro invocation '${t.text}!'`
        );
      const atMod = isAtModLevel();
      const cfg = enclosingHasCfg() || pendingCfg;
      const scope = currentScope();
      while (i < end && i < tokens.length) {
        result.push({
          atModuleLevel: atMod,
          scope,
          hasCfg: cfg,
          inMacro: true,
        });
        i += 1;
      }
      if (tokens[i]?.kind === "symbol" && tokens[i]?.text === ";") {
        pendingMod = null;
        pendingCfg = false;
      } else if (tokens[i - 1]?.text === "}") {
        pendingMod = null;
        pendingCfg = false;
      }
      continue;
    }

    const atMod = isAtModLevel();
    const cfg = enclosingHasCfg() || pendingCfg;
    const scope = currentScope();
    result.push({ atModuleLevel: atMod, scope, hasCfg: cfg, inMacro: false });

    if (
      atMod &&
      t.kind === "ident" &&
      t.text === "mod" &&
      tokens[i + 2]?.kind === "symbol" &&
      tokens[i + 2]?.text === "{"
    ) {
      const modNameTok = tokens[i + 1];
      if (modNameTok?.kind === "ident")
        pendingMod = { name: modNameTok.text, hasCfg: pendingCfg };
    }

    if (t.kind === "symbol" && t.text === "{") {
      if (pendingMod !== null) {
        frames.push({
          kind: "mod",
          name: pendingMod.name,
          hasCfg: pendingMod.hasCfg,
        });
        pendingMod = null;
      } else {
        frames.push({ kind: "other", name: null, hasCfg: pendingCfg });
      }
      pendingCfg = false;
    } else if (t.kind === "symbol" && t.text === "}") {
      if (frames.length > 0) frames.pop();
      pendingMod = null;
      pendingCfg = false;
    } else if (t.kind === "symbol" && t.text === ";") {
      pendingMod = null;
      pendingCfg = false;
    }

    i += 1;
  }
  return Result.succeed(result);
};

export const isRustSelectorValid = (selector: string): boolean =>
  /^[A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*)*$/u.test(selector);

const skipRustAttr = (
  tokens: ReadonlyArray<RustToken>,
  start: number
): number => {
  if (tokens[start]?.kind !== "symbol" || tokens[start].text !== "#")
    return start;
  let j = start + 1;
  if (tokens[j]?.kind === "symbol" && tokens[j]?.text === "!") j += 1;
  if (tokens[j]?.kind !== "symbol" || tokens[j]?.text !== "[") return start;
  let depth = 0;
  while (j < tokens.length) {
    const t = tokens[j];
    if (t === undefined) break;
    if (t.kind === "symbol" && t.text === "[") depth += 1;
    else if (t.kind === "symbol" && t.text === "]") {
      depth -= 1;
      if (depth === 0) return j + 1;
    }
    j += 1;
  }
  return tokens.length;
};

export const rustScopeOps = {
  findBalancedRustDelimiterEnd,
  isRustCfgAttr,
  skipRustAttr,
};
