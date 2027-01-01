import * as A from "effect/Array";
import * as Option from "effect/Option";

import type {
  RustToken,
  ScopeNode,
  ScopeTable,
  TypeAliasDef,
  UseContext,
  VarKind,
} from "./rust-std-analyze-types.ts";

const isKw = (tok: RustToken | undefined, kw: string): boolean =>
  tok?.kind === "ident" && tok.isRaw !== true && tok.text === kw;

const isPubVisEnd = (
  tokens: ReadonlyArray<RustToken>,
  closeParenIdx: number
): boolean => {
  const closeTok = tokens[closeParenIdx];
  if (closeTok?.kind !== "punct" || closeTok.text !== ")") return false;
  let depth = 0;
  for (let k = closeParenIdx; k >= 0; k -= 1) {
    const t = tokens[k];
    if (t?.kind !== "punct") continue;
    if (t.text === ")") depth += 1;
    else if (t.text === "(") {
      depth -= 1;
      if (depth === 0) return isKw(tokens[k - 1], "pub");
    }
  }
  return false;
};

const isItemOrStmtStart = (
  tokens: ReadonlyArray<RustToken>,
  idx: number
): boolean => {
  const prev = tokens[idx - 1];
  if (prev === undefined) return true;
  if (
    prev.kind === "punct" &&
    (prev.text === ";" ||
      prev.text === "{" ||
      prev.text === "}" ||
      prev.text === "]")
  )
    return true;
  if (isKw(prev, "pub")) return true;
  if (prev.kind === "punct" && prev.text === ")")
    return isPubVisEnd(tokens, idx - 1);
  return false;
};

const makeScopeNode = (parent: number): ScopeNode => ({
  parent,
  aliases: new Map(),
  wildcards: new Set(),
  typeAliases: new Map(),
  vars: new Map(),
  hashFields: new Set(),
});

const lookupAlias = (
  ctx: UseContext,
  name: string
): ReadonlyArray<string> | undefined => {
  for (let s = ctx.scopeId; s >= 0;) {
    const node = ctx.scopes.nodes[s];
    if (node === undefined) break;
    const hit = node.aliases.get(name);
    if (hit !== undefined) return hit;
    s = node.parent;
  }
  return undefined;
};

const hasAlias = (ctx: UseContext, name: string): boolean =>
  lookupAlias(ctx, name) !== undefined;

const hasWildcard = (ctx: UseContext, target: string): boolean => {
  for (let s = ctx.scopeId; s >= 0;) {
    const node = ctx.scopes.nodes[s];
    if (node === undefined) break;
    if (node.wildcards.has(target)) return true;
    s = node.parent;
  }
  return false;
};

const lookupTypeAlias = (
  ctx: UseContext,
  name: string
): TypeAliasDef | undefined => {
  for (let s = ctx.scopeId; s >= 0;) {
    const node = ctx.scopes.nodes[s];
    if (node === undefined) break;
    const hit = node.typeAliases.get(name);
    if (hit !== undefined) return hit;
    s = node.parent;
  }
  return undefined;
};

const addVarBinding = (
  node: ScopeNode,
  name: string,
  pos: number,
  kind: VarKind
): void => {
  const list = node.vars.get(name);
  if (list === undefined) {
    node.vars.set(name, [{ pos, kind }]);
    return;
  }
  const existing = A.findFirstIndex(list, (b) => b.pos === pos);
  if (Option.isSome(existing)) {
    list[existing.value] = { pos, kind };
    return;
  }
  let insertAt = list.length;
  while (insertAt > 0 && (list[insertAt - 1]?.pos ?? -1) > pos) {
    insertAt -= 1;
  }
  list.splice(insertAt, 0, { pos, kind });
};

const hasVarBindingAt = (
  node: ScopeNode,
  name: string,
  pos: number
): boolean => {
  const list = node.vars.get(name);
  if (list === undefined) return false;
  return A.some(list, (b) => b.pos === pos);
};

const lookupVarKind = (ctx: UseContext, name: string): VarKind | undefined => {
  const pos = ctx.usePos;
  for (let s = ctx.scopeId; s >= 0;) {
    const node = ctx.scopes.nodes[s];
    if (node === undefined) break;
    const list = node.vars.get(name);
    if (list !== undefined) {
      if (pos === undefined) {
        const last = list[list.length - 1];
        if (last !== undefined) return last.kind;
      } else {
        for (let k = list.length - 1; k >= 0; k -= 1) {
          const entry = list[k];
          if (entry !== undefined && entry.pos <= pos) return entry.kind;
        }
      }
    }
    s = node.parent;
  }
  return undefined;
};

const isHashVar = (ctx: UseContext, name: string): boolean =>
  lookupVarKind(ctx, name) === "hash";

const isFloatVar = (ctx: UseContext, name: string): boolean =>
  lookupVarKind(ctx, name) === "float";

const isNonFloatVar = (ctx: UseContext, name: string): boolean =>
  lookupVarKind(ctx, name) === "nonfloat";

const hasHashField = (ctx: UseContext, name: string): boolean => {
  for (let s = ctx.scopeId; s >= 0;) {
    const node = ctx.scopes.nodes[s];
    if (node === undefined) break;
    if (node.hashFields.has(name)) return true;
    s = node.parent;
  }
  return false;
};

const scopeCtx = (scopes: ScopeTable, tokenIdx: number): UseContext => ({
  scopes,
  scopeId: scopes.tokenScope[tokenIdx] ?? 0,
  usePos: tokenIdx,
});

const findMatchingClose = (
  tokens: ReadonlyArray<RustToken>,
  openIdx: number,
  openText: string,
  closeText: string
): number => {
  let depth = 0;
  for (let i = openIdx; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t?.kind !== "punct") continue;
    if (t.text === openText) depth += 1;
    else if (t.text === closeText) {
      depth -= 1;
      if (depth === 0) return i;
    }
  }
  return -1;
};

const skipAngleGenerics = (
  tokens: ReadonlyArray<RustToken>,
  openIdx: number
): number => {
  const open = tokens[openIdx];
  if (open?.kind !== "punct" || open.text !== "<") return -1;
  let depth = 0;
  for (let i = openIdx; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined) return -1;
    if (t.kind === "punct") {
      if (t.text === "<") depth += 1;
      else if (t.text === ">") {
        depth -= 1;
        if (depth === 0) return i;
      } else if (t.text === ">>") {
        depth -= 2;
        if (depth <= 0) return i;
      } else if (t.text === ";" || t.text === "{" || t.text === "}") return -1;
    }
  }
  return -1;
};


export const rustStdScopeUtils = {
  addVarBinding,
  findMatchingClose,
  hasAlias,
  hasHashField,
  hasVarBindingAt,
  hasWildcard,
  isFloatVar,
  isHashVar,
  isItemOrStmtStart,
  isKw,
  isNonFloatVar,
  lookupAlias,
  lookupTypeAlias,
  makeScopeNode,
  scopeCtx,
  skipAngleGenerics,
};
