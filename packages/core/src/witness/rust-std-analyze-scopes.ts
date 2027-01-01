import * as A from "effect/Array";

import { rustStdExprOps } from "./rust-std-analyze-expr.ts";
import { rustStdScopeUtils } from "./rust-std-analyze-scope-utils.ts";
import {
  rustStdConst,
  type RustToken,
  type ScopeNode,
  type ScopeTable,
  type UseContext,
  type VarKind,
} from "./rust-std-analyze-types.ts";

const { FLOAT_NON_FLOAT_CAST_TYPES, MAX_TYPE_ALIAS_DEPTH } = rustStdConst;

const {
  inRanges,
  isExplicitNonFloatInit,
  isHashTypePath,
  readPathAt,
  resolvePath,
  statementEnd,
} = rustStdExprOps;

const {
  addVarBinding,
  findMatchingClose,
  hasVarBindingAt,
  isItemOrStmtStart,
  isKw,
  lookupTypeAlias,
  makeScopeNode,
  skipAngleGenerics,
} = rustStdScopeUtils;

const buildScopeTable = (
  tokens: ReadonlyArray<RustToken>,
  classifyFloatExpr: (
    rawSlice: ReadonlyArray<RustToken>,
    ctx: UseContext
  ) => boolean
): ScopeTable => {
  const nodes: Array<ScopeNode> = [makeScopeNode(-1)];
  const tokenScope: Array<number> = A.makeBy(tokens.length, () => 0);
  const useRanges: Array<readonly [number, number]> = [];
  const stack: Array<number> = [0];
  const fnParams: Array<{
    readonly paramStart: number;
    readonly paramEnd: number;
    readonly bodyBraceIdx: number;
  }> = [];
  const structBraces = new Set<number>();

  const parseUseTree = (
    node: ScopeNode,
    start: number,
    end: number,
    prefix: ReadonlyArray<string>
  ): number => {
    let i = start;
    const segs: Array<string> = [...prefix];
    if (i < end && tokens[i]?.kind === "punct" && tokens[i]?.text === "::")
      i += 1;
    while (i < end) {
      const t = tokens[i];
      if (t === undefined) break;
      if (t.kind === "punct" && t.text === "*") {
        if (segs.length > 0) node.wildcards.add(A.join(segs, "::"));
        return i + 1;
      }
      if (t.kind === "punct" && t.text === "{") {
        const close = findMatchingClose(tokens, i, "{", "}");
        const limit = close >= 0 && close < end ? close : end;
        let k = i + 1;
        while (k < limit) {
          const nextK = parseUseTree(node, k, limit, segs);
          k = nextK;
          if (
            k < limit &&
            tokens[k]?.kind === "punct" &&
            tokens[k]?.text === ","
          )
            k += 1;
          else if (nextK === k) k += 1;
        }
        return close >= 0 ? close + 1 : end;
      }
      if (t.kind === "ident") {
        if (isKw(t, "self")) {
          i += 1;
          if (
            i < end &&
            isKw(tokens[i], "as") &&
            tokens[i + 1]?.kind === "ident"
          ) {
            const alias = tokens[i + 1]?.text ?? "";
            if (alias !== "_" && segs.length > 0) node.aliases.set(alias, segs);
            return i + 2;
          }
          const last = segs[segs.length - 1];
          if (last !== undefined) node.aliases.set(last, segs);
          return i;
        }
        segs.push(t.text);
        i += 1;
        if (
          i < end &&
          tokens[i]?.kind === "punct" &&
          tokens[i]?.text === "::"
        ) {
          i += 1;
          continue;
        }
        if (
          i < end &&
          isKw(tokens[i], "as") &&
          tokens[i + 1]?.kind === "ident"
        ) {
          const alias = tokens[i + 1]?.text ?? "";
          if (alias !== "_") node.aliases.set(alias, segs);
          return i + 2;
        }
        const leaf = segs[segs.length - 1];
        if (leaf !== undefined) node.aliases.set(leaf, segs);
        return i;
      }
      break;
    }
    return i;
  };

  for (let i = 0; i < tokens.length; i += 1) {
    const curScope = stack[stack.length - 1] ?? 0;
    const node = nodes[curScope];
    const t = tokens[i];
    if (t === undefined || node === undefined) continue;
    tokenScope[i] = curScope;

    if (isKw(t, "use") && isItemOrStmtStart(tokens, i)) {
      let semi = i + 1;
      let braceDepth = 0;
      while (semi < tokens.length) {
        const cur = tokens[semi];
        if (cur?.kind === "punct") {
          if (cur.text === "{") braceDepth += 1;
          else if (cur.text === "}") braceDepth = Math.max(0, braceDepth - 1);
          else if (cur.text === ";" && braceDepth === 0) break;
        }
        semi += 1;
      }
      if (semi < tokens.length) {
        parseUseTree(node, i + 1, semi, []);
        useRanges.push([i, semi]);
        for (let k = i; k <= semi; k += 1) tokenScope[k] = curScope;
        i = semi;
        continue;
      }
    }

    if (isKw(t, "type") && isItemOrStmtStart(tokens, i)) {
      const nameTok = tokens[i + 1];
      if (nameTok?.kind === "ident" && nameTok.text !== "_") {
        let k = i + 2;
        if (tokens[k]?.kind === "punct" && tokens[k]?.text === "<") {
          const closeG = skipAngleGenerics(tokens, k);
          if (closeG >= 0) k = closeG + 1;
        }
        if (tokens[k]?.kind === "punct" && tokens[k]?.text === "=") {
          let semi = k + 1;
          let depth = 0;
          while (semi < tokens.length) {
            const cur = tokens[semi];
            if (cur?.kind === "punct") {
              if (
                cur.text === "(" ||
                cur.text === "[" ||
                cur.text === "{" ||
                cur.text === "<"
              )
                depth += 1;
              else if (cur.text === ">>") depth = Math.max(0, depth - 2);
              else if (
                cur.text === ")" ||
                cur.text === "]" ||
                cur.text === "}" ||
                cur.text === ">"
              )
                depth = Math.max(0, depth - 1);
              else if (cur.text === ";" && depth === 0) break;
            }
            semi += 1;
          }
          if (semi > k + 1) {
            node.typeAliases.set(nameTok.text, {
              rhs: tokens.slice(k + 1, semi),
              scopeId: curScope,
            });
          }
        }
      }
    }

    if (isKw(t, "fn")) {
      let k = i + 1;
      if (tokens[k]?.kind === "ident") {
        k += 1;
        if (tokens[k]?.kind === "punct" && tokens[k]?.text === "<") {
          const closeG = skipAngleGenerics(tokens, k);
          if (closeG >= 0) k = closeG + 1;
        }
        if (tokens[k]?.kind === "punct" && tokens[k]?.text === "(") {
          const closeP = findMatchingClose(tokens, k, "(", ")");
          if (closeP > k) {
            let scan = closeP + 1;
            let pDepth = 0;
            let aDepth = 0;
            while (scan < tokens.length) {
              const st = tokens[scan];
              if (st?.kind === "punct") {
                if (st.text === "(" || st.text === "[") pDepth += 1;
                else if (st.text === ")" || st.text === "]")
                  pDepth = Math.max(0, pDepth - 1);
                else if (st.text === "<") aDepth += 1;
                else if (st.text === ">>") aDepth = Math.max(0, aDepth - 2);
                else if (st.text === ">") aDepth = Math.max(0, aDepth - 1);
                else if (pDepth === 0 && aDepth === 0 && st.text === ";") break;
                else if (pDepth === 0 && aDepth === 0 && st.text === "{") {
                  fnParams.push({
                    paramStart: k + 1,
                    paramEnd: closeP,
                    bodyBraceIdx: scan,
                  });
                  break;
                }
              }
              scan += 1;
            }
          }
        }
      }
    }

    if (isKw(t, "struct")) {
      let k = i + 1;
      if (tokens[k]?.kind === "ident") {
        k += 1;
        let scan = k;
        let pDepth = 0;
        let aDepth = 0;
        while (scan < tokens.length) {
          const st = tokens[scan];
          if (st?.kind === "punct") {
            if (st.text === "(" || st.text === "[") pDepth += 1;
            else if (st.text === ")" || st.text === "]")
              pDepth = Math.max(0, pDepth - 1);
            else if (st.text === "<") aDepth += 1;
            else if (st.text === ">>") aDepth = Math.max(0, aDepth - 2);
            else if (st.text === ">") aDepth = Math.max(0, aDepth - 1);
            else if (pDepth === 0 && aDepth === 0 && st.text === ";") break;
            else if (pDepth === 0 && aDepth === 0 && st.text === "{") {
              structBraces.add(scan);
              break;
            }
          }
          scan += 1;
        }
      }
    }

    if (t.kind === "punct" && t.text === "{") {
      const childId = nodes.length;
      nodes.push(makeScopeNode(curScope));
      stack.push(childId);
      tokenScope[i] = childId;
    } else if (t.kind === "punct" && t.text === "}") {
      tokenScope[i] = curScope;
      if (stack.length > 1) stack.pop();
    }
  }

  const scopes: ScopeTable = { nodes, tokenScope, useRanges };
  const recordFieldScope = new Set<number>();
  for (const braceIdx of structBraces) {
    const sid = tokenScope[braceIdx];
    if (sid !== undefined) recordFieldScope.add(sid);
  }

  const scanTypeAt = (
    toks: ReadonlyArray<RustToken>,
    start: number,
    ctx: UseContext,
    allowWrapper = true,
    visited: ReadonlySet<string> = new Set(),
    depth = 0
  ): VarKind => {
    if (depth > MAX_TYPE_ALIAS_DEPTH) return "other";
    let i = start;
    while (
      i < toks.length &&
      ((toks[i]?.kind === "punct" && toks[i]?.text === "&") ||
        toks[i]?.kind === "lifetime" ||
        isKw(toks[i], "mut"))
    ) {
      i += 1;
    }
    const p = readPathAt(toks, i);
    if (p === undefined) return "other";
    const resolved = resolvePath(p.segments, ctx);
    const leaf = resolved[resolved.length - 1];
    if (leaf === "f64" || leaf === "f32") return "float";
    if (isHashTypePath(resolved, ctx)) return "hash";
    if (
      leaf !== undefined &&
      (FLOAT_NON_FLOAT_CAST_TYPES.has(leaf) ||
        leaf === "str" ||
        leaf === "String")
    )
      return "nonfloat";
    if (p.segments.length === 1) {
      const name = p.segments[0] ?? "";
      const alias = lookupTypeAlias(ctx, name);
      if (alias !== undefined) {
        const visitKey = `${String(alias.scopeId)}:${name}`;
        if (!visited.has(visitKey)) {
          const nextVisited = new Set(visited);
          nextVisited.add(visitKey);
          return scanTypeAt(
            alias.rhs,
            0,
            { scopes: ctx.scopes, scopeId: alias.scopeId },
            allowWrapper,
            nextVisited,
            depth + 1
          );
        }
      }
    }
    if (
      allowWrapper &&
      (leaf === "Option" ||
        leaf === "Result" ||
        leaf === "Box" ||
        leaf === "Arc" ||
        leaf === "Rc" ||
        leaf === "Mutex" ||
        leaf === "RwLock" ||
        leaf === "RefCell") &&
      toks[p.end + 1]?.kind === "punct" &&
      toks[p.end + 1]?.text === "<"
    ) {
      const inner = scanTypeAt(toks, p.end + 2, ctx, true, visited, depth + 1);
      if (inner === "hash") return "hash";
    }
    return "other";
  };

  const paramRanges: ReadonlyArray<readonly [number, number]> = A.map(
    fnParams,
    (fp) => [fp.paramStart, fp.paramEnd] as const
  );

  for (const fp of fnParams) {
    const bodyScopeId = tokenScope[fp.bodyBraceIdx] ?? 0;
    const bodyNode = nodes[bodyScopeId];
    if (bodyNode === undefined) continue;
    const declScopeId = bodyNode.parent >= 0 ? bodyNode.parent : 0;
    const declCtx: UseContext = {
      scopes,
      scopeId: declScopeId,
      usePos: fp.paramStart,
    };
    let depth = 0;
    let atParamStart = true;
    for (let i = fp.paramStart; i < fp.paramEnd; i += 1) {
      const cur = tokens[i];
      if (cur?.kind === "punct") {
        if (cur.text === "(" || cur.text === "[" || cur.text === "{")
          depth += 1;
        else if (cur.text === ")" || cur.text === "]" || cur.text === "}")
          depth = Math.max(0, depth - 1);
        else if (cur.text === "," && depth === 0) {
          atParamStart = true;
          continue;
        }
      }
      if (depth === 0 && atParamStart) {
        let k = i;
        if (isKw(tokens[k], "mut")) k += 1;
        const nameTok = tokens[k];
        if (
          nameTok?.kind === "ident" &&
          tokens[k + 1]?.kind === "punct" &&
          tokens[k + 1]?.text === ":"
        ) {
          addVarBinding(
            bodyNode,
            nameTok.text,
            fp.bodyBraceIdx,
            scanTypeAt(tokens, k + 2, declCtx)
          );
          atParamStart = false;
        }
      }
    }
  }

  for (let i = 0; i < tokens.length; i += 1) {
    if (inRanges(useRanges, i) || inRanges(paramRanges, i)) continue;
    const t = tokens[i];
    if (t?.kind !== "ident") continue;
    const sid = tokenScope[i] ?? 0;
    const node = nodes[sid];
    if (node === undefined) continue;
    const isFieldScope = recordFieldScope.has(sid);
    const declScopeId = isFieldScope && node.parent >= 0 ? node.parent : sid;
    const ctx: UseContext = { scopes, scopeId: declScopeId, usePos: i };
    if (tokens[i + 1]?.kind === "punct" && tokens[i + 1]?.text === ":") {
      const prev = tokens[i - 1];
      const looksLikeDecl =
        prev === undefined ||
        (prev.kind === "punct" &&
          (prev.text === "(" ||
            prev.text === "," ||
            prev.text === "{" ||
            prev.text === ";")) ||
        isKw(prev, "let") ||
        isKw(prev, "mut") ||
        isKw(prev, "pub") ||
        isKw(prev, "static") ||
        isKw(prev, "const");
      if (looksLikeDecl) {
        const ty = scanTypeAt(tokens, i + 2, ctx);
        if (isFieldScope) {
          if (ty === "hash") nodes[declScopeId]?.hashFields.add(t.text);
        } else if (
          isKw(prev, "let") ||
          (isKw(prev, "mut") && isKw(tokens[i - 2], "let"))
        ) {
          const endIdx = statementEnd(tokens, i + 2);
          addVarBinding(node, t.text, endIdx + 1, ty);
        } else if (isKw(prev, "static") || isKw(prev, "const")) {
          addVarBinding(node, t.text, 0, ty);
        }
      }
    }
  }

  for (let pass = 0; pass < 2; pass += 1) {
    for (let i = 0; i < tokens.length; i += 1) {
      if (inRanges(useRanges, i)) continue;
      if (!isKw(tokens[i], "let")) continue;
      const sid = tokenScope[i] ?? 0;
      const node = nodes[sid];
      if (node === undefined) continue;
      let k = i + 1;
      if (isKw(tokens[k], "mut")) k += 1;
      const nameTok = tokens[k];
      if (nameTok?.kind !== "ident") continue;
      let eqIdx = k + 1;
      while (
        eqIdx < tokens.length &&
        !(tokens[eqIdx]?.kind === "punct" && tokens[eqIdx]?.text === "=") &&
        !(tokens[eqIdx]?.kind === "punct" && tokens[eqIdx]?.text === ";")
      ) {
        eqIdx += 1;
      }
      if (tokens[eqIdx]?.kind !== "punct" || tokens[eqIdx]?.text !== "=")
        continue;
      let semi = eqIdx + 1;
      let depth = 0;
      while (semi < tokens.length) {
        const cur = tokens[semi];
        if (cur?.kind === "punct") {
          if (cur.text === "(" || cur.text === "[" || cur.text === "{")
            depth += 1;
          else if (cur.text === ")" || cur.text === "]" || cur.text === "}")
            depth = Math.max(0, depth - 1);
          else if (cur.text === ";" && depth === 0) break;
        }
        semi += 1;
      }
      const bindingPos = semi + 1;
      if (hasVarBindingAt(node, nameTok.text, bindingPos)) continue;
      const initSlice = tokens.slice(eqIdx + 1, semi);
      if (initSlice.length === 0) continue;
      const ctx: UseContext = { scopes, scopeId: sid, usePos: eqIdx };
      if (classifyFloatExpr(initSlice, ctx)) {
        addVarBinding(node, nameTok.text, bindingPos, "float");
        continue;
      }
      if (isExplicitNonFloatInit(initSlice)) {
        addVarBinding(node, nameTok.text, bindingPos, "nonfloat");
        continue;
      }
      const initPath = readPathAt(initSlice, 0);
      if (initPath !== undefined) {
        const resolved = resolvePath(initPath.segments, ctx);
        const owner = resolved.slice(0, -1);
        if (isHashTypePath(owner, ctx)) {
          addVarBinding(node, nameTok.text, bindingPos, "hash");
          continue;
        }
      }
      for (let j = 0; j < initSlice.length; j += 1) {
        if (
          isKw(initSlice[j], "collect") &&
          initSlice[j + 1]?.kind === "punct" &&
          initSlice[j + 1]?.text === "::" &&
          initSlice[j + 2]?.kind === "punct" &&
          initSlice[j + 2]?.text === "<"
        ) {
          const tp = readPathAt(initSlice, j + 3);
          if (
            tp !== undefined &&
            isHashTypePath(resolvePath(tp.segments, ctx), ctx)
          )
            addVarBinding(node, nameTok.text, bindingPos, "hash");
        }
      }
    }
  }

  return scopes;
};

export const rustStdScopeOps = {
  buildScopeTable,
};
