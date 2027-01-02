import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import { digest } from "./encoding.ts";
import {
  type ExprNode,
  type JsonRec,
  type LevelNode,
  nanodaQuorumPins,
} from "./pins.ts";

const {
  decodeMdataData,
  hasOwn,
  isBinderInfo,
  isBool,
  isNat,
  isRecord,
  isWfStr,
  isWfText,
  keyCount,
} = nanodaQuorumPins;
const NAT_LIT_RE = /^(?:0|[1-9][0-9]*)$/u;
const children = (node: ExprNode): ReadonlyArray<number> => {
  if ("app" in node) return [node.app.fn, node.app.arg];
  if ("lam" in node) return [node.lam.type, node.lam.body];
  if ("forallE" in node) return [node.forallE.type, node.forallE.body];
  if ("letE" in node) return [node.letE.type, node.letE.value, node.letE.body];
  if ("proj" in node) return [node.proj.struct];
  if ("mdata" in node) return [node.mdata.expr];
  return [];
};
const natDeps = ["Nat", "Nat.zero", "Nat.succ"];
const listDeps = [...natDeps, "List", "List.nil", "List.cons"];
const stringDeps = [
  ...listDeps,
  "String",
  "String.ofList",
  "Char",
  "Char.ofNat",
];
const arrayDeps = [...listDeps, "Array", "Array.mk", "UInt8", "UInt8.ofNat"];
const byteDeps = [...arrayDeps, "ByteArray", "ByteArray.mk"];
export const makeExpressionTable = (markIncomplete: () => void) => {
  const names = [""];
  const references = new Set<number>();
  const levels: Array<LevelNode> = [{ zero: true }];
  const levelHasParam: Array<boolean> = [false];
  const constLevelHash: Array<C.Sha256Digest | undefined> = [];
  const exprs: Array<ExprNode> = [];
  const exprHasParam: Array<boolean> = [];
  const constExprHash: Array<C.Sha256Digest | undefined> = [];
  const lpLevelMemo = new Map<string, Map<number, C.Sha256Digest>>();
  const lpExprMemo = new Map<string, Map<number, C.Sha256Digest>>();
  const depths: number[] = [];
  const unique = new Set<string>();
  const depth = (i: number) => depths[i] ?? Infinity;
  const isPrefix = (v: unknown): v is number => isNat(v) && v < names.length;
  const isName = (v: unknown): v is number => isPrefix(v) && v > 0;
  const isLevel = (v: unknown): v is number => isNat(v) && v < levels.length;
  const isExpr = (v: unknown): v is number => isNat(v) && v < depths.length;
  const isClosed = (v: unknown): v is number => isExpr(v) && depth(v) === 0;
  const isLevelPair = (v: unknown): v is readonly [number, number] =>
    Arr.isArray(v) && v.length === 2 && isLevel(v[0]) && isLevel(v[1]);
  const isNameArray = (v: unknown): v is Array<number> => {
    if (!Arr.isArray(v)) return false;
    for (let i = 0; i < v.length; i += 1) if (!isName(v[i])) return false;
    return true;
  };
  const isNonEmptyNames = (v: unknown): v is [number, ...Array<number>] =>
    isNameArray(v) && v.length > 0;
  const isLevelArray = (v: unknown): v is Array<number> => {
    if (!Arr.isArray(v)) return false;
    for (let i = 0; i < v.length; i += 1) if (!isLevel(v[i])) return false;
    return true;
  };
  const isBinder = (
    v: unknown
  ): v is { readonly type: number; readonly body: number } =>
    isRecord(v) &&
    Rec.keys(v).length === 4 &&
    hasOwn(v, "name") &&
    hasOwn(v, "type") &&
    hasOwn(v, "body") &&
    hasOwn(v, "binderInfo") &&
    isPrefix(v.name) &&
    isExpr(v.type) &&
    isExpr(v.body) &&
    isBinderInfo(v.binderInfo);
  const hashLevel = (
    root: number,
    lp: ReadonlyArray<number>,
    lm: Map<number, C.Sha256Digest> | undefined
  ): C.Sha256Digest | undefined => {
    if (levelHasParam[root] !== true) {
      const hit = constLevelHash[root];
      if (hit !== undefined) return hit;
    } else if (lm !== undefined) {
      const hit = lm.get(root);
      if (hit !== undefined) return hit;
    }
    const stack: Array<readonly [number, boolean]> = [[root, false]];
    while (stack.length > 0) {
      const top = stack.pop();
      if (top === undefined) break;
      const [id, expanded] = top;
      const hasP = levelHasParam[id] === true;
      if (!hasP ? constLevelHash[id] !== undefined : lm?.has(id) === true)
        continue;
      const node = levels[id];
      if (node === undefined) return undefined;
      if (!expanded) {
        stack.push([id, true]);
        if ("succ" in node) stack.push([node.succ, false]);
        else if ("max" in node)
          stack.push([node.max[0], false], [node.max[1], false]);
        else if ("imax" in node)
          stack.push([node.imax[0], false], [node.imax[1], false]);
        continue;
      }
      const getL = (cid: number) =>
        levelHasParam[cid] === true ? lm?.get(cid) : constLevelHash[cid];
      let h: C.Sha256Digest | undefined;
      if ("zero" in node) h = digest(["zero"]);
      else if ("succ" in node) {
        const inner = getL(node.succ);
        if (inner === undefined) return undefined;
        h = digest(["succ", inner]);
      } else if ("param" in node) {
        const idx = lp.indexOf(node.param);
        if (idx < 0) return undefined;
        h = digest(["param", idx]);
      } else {
        const [a, b] = "max" in node ? node.max : node.imax;
        const [ha, hb] = [getL(a), getL(b)];
        if (ha === undefined || hb === undefined) return undefined;
        h = digest(["max" in node ? "max" : "imax", ha, hb]);
      }
      if (!hasP) constLevelHash[id] = h;
      else lm?.set(id, h);
    }
    return levelHasParam[root] === true ? lm?.get(root) : constLevelHash[root];
  };
  const hashExpr = (
    root: number,
    lp: ReadonlyArray<number>
  ): C.Sha256Digest | undefined => {
    if (lp.length > 1 && new Set(lp).size !== lp.length) return undefined;
    const rootHasP = exprHasParam[root] === true;
    if (!rootHasP) {
      const hit = constExprHash[root];
      if (hit !== undefined) return hit;
    }
    let lm: Map<number, C.Sha256Digest> | undefined;
    let em: Map<number, C.Sha256Digest> | undefined;
    if (rootHasP) {
      const lpKey = lp.length === 0 ? "" : Arr.join(Arr.map(lp, String), ",");
      lm = lpLevelMemo.get(lpKey);
      if (lm === undefined) {
        lm = new Map();
        lpLevelMemo.set(lpKey, lm);
      }
      em = lpExprMemo.get(lpKey);
      if (em === undefined) {
        em = new Map();
        lpExprMemo.set(lpKey, em);
      }
      const hit = em.get(root);
      if (hit !== undefined) return hit;
    }
    const getE = (cid: number) =>
      exprHasParam[cid] === true ? em?.get(cid) : constExprHash[cid];
    const stack: Array<readonly [number, boolean]> = [[root, false]];
    while (stack.length > 0) {
      const top = stack.pop();
      if (top === undefined) break;
      const [id, expanded] = top;
      const hasP = exprHasParam[id] === true;
      if (!hasP ? constExprHash[id] !== undefined : em?.has(id) === true)
        continue;
      const node = exprs[id];
      if (node === undefined) return undefined;
      if (!expanded) {
        stack.push([id, true]);
        for (const child of children(node)) stack.push([child, false]);
        continue;
      }
      let h: C.Sha256Digest | undefined;
      if ("bvar" in node) h = digest(["bvar", node.bvar]);
      else if ("natVal" in node) h = digest(["natVal", node.natVal]);
      else if ("strVal" in node) h = digest(["strVal", node.strVal]);
      else if ("byteArrayVal" in node)
        h = digest(["byteArrayVal", node.byteArrayVal]);
      else if ("sort" in node) {
        const u = hashLevel(node.sort, lp, lm);
        if (u === undefined) return undefined;
        h = digest(["sort", u]);
      } else if ("const" in node) {
        const cname = names[node.const.name];
        if (cname === undefined) return undefined;
        const us: Array<C.Sha256Digest> = [];
        for (const u of node.const.us) {
          const hu = hashLevel(u, lp, lm);
          if (hu === undefined) return undefined;
          us.push(hu);
        }
        h = digest(["const", cname, us]);
      } else if ("proj" in node) {
        const [tn, st] = [names[node.proj.typeName], getE(node.proj.struct)];
        if (tn === undefined || st === undefined) return undefined;
        h = digest(["proj", tn, node.proj.idx, st]);
      } else if ("mdata" in node) {
        const inner = getE(node.mdata.expr);
        if (inner === undefined) return undefined;
        h = inner;
      } else if ("app" in node) {
        const [fn, arg] = [getE(node.app.fn), getE(node.app.arg)];
        if (fn === undefined || arg === undefined) return undefined;
        h = digest(["app", fn, arg]);
      } else if ("lam" in node) {
        const [ty, bd] = [getE(node.lam.type), getE(node.lam.body)];
        if (ty === undefined || bd === undefined) return undefined;
        h = digest(["lam", ty, bd]);
      } else if ("forallE" in node) {
        const [ty, bd] = [getE(node.forallE.type), getE(node.forallE.body)];
        if (ty === undefined || bd === undefined) return undefined;
        h = digest(["forallE", ty, bd]);
      } else {
        const [ty, val, bd] = [
          getE(node.letE.type),
          getE(node.letE.value),
          getE(node.letE.body),
        ];
        if (ty === undefined || val === undefined || bd === undefined)
          return undefined;
        h = digest(["letE", ty, val, bd, node.letE.nondep]);
      }
      if (!hasP) constExprHash[id] = h;
      else em?.set(id, h);
    }
    return rootHasP ? em?.get(root) : constExprHash[root];
  };
  const collectDeps = (root: number): Array<string> | undefined => {
    const seen = new Set<number>();
    const out = new Set<string>();
    const stack: Array<number> = [root];
    while (stack.length > 0) {
      const id = stack.pop();
      if (id === undefined || seen.has(id)) continue;
      seen.add(id);
      const node = exprs[id];
      if (node === undefined) return undefined;
      if ("const" in node) {
        const cname = names[node.const.name];
        if (cname === undefined) return undefined;
        out.add(cname);
      } else if ("proj" in node) {
        const tn = names[node.proj.typeName];
        if (tn === undefined) return undefined;
        out.add(tn);
      } else if ("natVal" in node) {
        for (const name of natDeps) out.add(name);
      } else if ("strVal" in node) {
        for (const name of stringDeps) out.add(name);
      } else if ("byteArrayVal" in node) {
        for (const name of byteDeps) out.add(name);
      }
      for (const child of children(node)) stack.push(child);
    }
    return Arr.fromIterable(out);
  };
  const readNameRow = (obj: JsonRec, otherKey: string): boolean => {
    if (!isNat(obj.in) || obj.in !== names.length) return false;
    const payload = obj[otherKey];
    if (!isRecord(payload) || keyCount(payload) !== 2) return false;
    if (!hasOwn(payload, "pre") || !isPrefix(payload.pre)) return false;
    let part: string;
    if (otherKey === "str") {
      if (!hasOwn(payload, "str") || !isWfStr(payload.str)) return false;
      part = payload.str;
    } else if (otherKey === "num") {
      if (!hasOwn(payload, "i") || !isNat(payload.i)) return false;
      part = String(payload.i);
    } else return false;
    const parent = names[payload.pre];
    if (parent === undefined || part === "" || Str.includes(part, "."))
      return false;
    const full = parent === "" ? part : `${parent}.${part}`;
    if (unique.has(full)) return false;
    unique.add(full);
    names.push(full);
    markIncomplete();
    return true;
  };
  const readLevelRow = (obj: JsonRec, otherKey: string): boolean => {
    if (!isNat(obj.il) || obj.il !== levels.length) return false;
    const v = obj[otherKey];
    let node: LevelNode;
    let hasP: boolean;
    switch (otherKey) {
      case "succ":
        if (!isLevel(v)) return false;
        node = { succ: v };
        hasP = levelHasParam[v] === true;
        break;
      case "param":
        if (!isName(v)) return false;
        node = { param: v };
        hasP = true;
        break;
      case "max":
        if (!isLevelPair(v)) return false;
        node = { max: v };
        hasP = levelHasParam[v[0]] === true || levelHasParam[v[1]] === true;
        break;
      case "imax":
        if (!isLevelPair(v)) return false;
        node = { imax: v };
        hasP = levelHasParam[v[0]] === true || levelHasParam[v[1]] === true;
        break;
      default:
        return false;
    }
    levels.push(node);
    levelHasParam.push(hasP);
    markIncomplete();
    return true;
  };
  const readExprRow = (
    obj: JsonRec,
    otherKey: string,
    v320: boolean
  ): boolean => {
    if (!isNat(obj.ie) || obj.ie !== depths.length) return false;
    const v = obj[otherKey];
    let node: ExprNode;
    let d: number;
    let hasP = false;
    switch (otherKey) {
      case "bvar":
        if (!isNat(v)) return false;
        node = { bvar: v };
        d = v + 1;
        break;
      case "sort":
        if (!isLevel(v)) return false;
        node = { sort: v };
        d = 0;
        hasP = levelHasParam[v] === true;
        break;
      case "const":
        if (
          !isRecord(v) ||
          keyCount(v) !== 2 ||
          !hasOwn(v, "name") ||
          !hasOwn(v, "us") ||
          !isName(v.name) ||
          !isLevelArray(v.us)
        )
          return false;
        references.add(v.name);
        node = { const: { name: v.name, us: v.us } };
        d = 0;
        for (const u of v.us)
          if (levelHasParam[u] === true) {
            hasP = true;
            break;
          }
        break;
      case "app":
        if (
          !isRecord(v) ||
          keyCount(v) !== 2 ||
          !hasOwn(v, "fn") ||
          !hasOwn(v, "arg") ||
          !isExpr(v.fn) ||
          !isExpr(v.arg)
        )
          return false;
        node = { app: { fn: v.fn, arg: v.arg } };
        d = Math.max(depth(v.fn), depth(v.arg));
        hasP = exprHasParam[v.fn] === true || exprHasParam[v.arg] === true;
        break;
      case "lam":
        if (!isBinder(v)) return false;
        node = { lam: { type: v.type, body: v.body } };
        d = Math.max(depth(v.type), depth(v.body) - 1);
        hasP = exprHasParam[v.type] === true || exprHasParam[v.body] === true;
        break;
      case "forallE":
        if (!isBinder(v)) return false;
        node = { forallE: { type: v.type, body: v.body } };
        d = Math.max(depth(v.type), depth(v.body) - 1);
        hasP = exprHasParam[v.type] === true || exprHasParam[v.body] === true;
        break;
      case "letE":
        if (
          !isRecord(v) ||
          keyCount(v) !== 5 ||
          !hasOwn(v, "name") ||
          !hasOwn(v, "type") ||
          !hasOwn(v, "value") ||
          !hasOwn(v, "body") ||
          !hasOwn(v, "nondep") ||
          !isPrefix(v.name) ||
          !isExpr(v.type) ||
          !isExpr(v.value) ||
          !isExpr(v.body) ||
          !isBool(v.nondep)
        )
          return false;
        node = {
          letE: {
            type: v.type,
            value: v.value,
            body: v.body,
            nondep: v.nondep,
          },
        };
        d = Math.max(depth(v.type), depth(v.value), depth(v.body) - 1);
        hasP =
          exprHasParam[v.type] === true ||
          exprHasParam[v.value] === true ||
          exprHasParam[v.body] === true;
        break;
      case "proj":
        if (
          !isRecord(v) ||
          keyCount(v) !== 3 ||
          !hasOwn(v, "typeName") ||
          !hasOwn(v, "idx") ||
          !hasOwn(v, "struct") ||
          !isName(v.typeName) ||
          !isNat(v.idx) ||
          !isExpr(v.struct)
        )
          return false;
        references.add(v.typeName);
        node = {
          proj: { typeName: v.typeName, idx: v.idx, struct: v.struct },
        };
        d = depth(v.struct);
        hasP = exprHasParam[v.struct] === true;
        break;
      case "natVal":
        if (typeof v !== "string" || !NAT_LIT_RE.test(v)) return false;
        node = { natVal: v };
        d = 0;
        break;
      case "byteArrayVal":
        if (!v320 || typeof v !== "string" || !/^(?:[0-9a-f]{2})*$/u.test(v))
          return false;
        node = { byteArrayVal: v };
        d = 0;
        break;
      case "strVal":
        if (!isWfText(v)) return false;
        node = { strVal: v };
        d = 0;
        break;
      case "mdata":
        if (
          !isRecord(v) ||
          keyCount(v) !== 2 ||
          !hasOwn(v, "data") ||
          !hasOwn(v, "expr") ||
          !isExpr(v.expr) ||
          Option.isNone(decodeMdataData(v.data))
        )
          return false;
        node = { mdata: { expr: v.expr } };
        d = depth(v.expr);
        hasP = exprHasParam[v.expr] === true;
        break;
      default:
        return false;
    }
    exprs.push(node);
    exprHasParam.push(hasP);
    depths.push(d);
    markIncomplete();
    return true;
  };
  return {
    names,
    references,
    isClosed,
    isName,
    isNameArray,
    isNonEmptyNames,
    hashExpr,
    collectDeps,
    readNameRow,
    readLevelRow,
    readExprRow,
  };
};
