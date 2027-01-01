import type { ParserOptions, ParserPlugin } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import type { ReplacementEdit, ReplacementSpan } from "./schema.ts";

export const FLIP_OP = new Map<string, string>([
  ["<", ">="],
  [">=", "<"],
  ["<=", ">"],
  [">", "<="],
  ["===", "!=="],
  ["!==", "==="],
  ["==", "!="],
  ["!=", "=="],
  ["&&", "||"],
  ["||", "&&"],
]);

const isJsWs = (ch: string): boolean =>
  ch === " " ||
  ch === "\t" ||
  ch === "\n" ||
  ch === "\r" ||
  ch === "\f" ||
  ch === "\v" ||
  ch === "\u00a0" ||
  ch === "\ufeff";

const skipJsTrivia = (src: string, start: number, limit: number): number => {
  let i = start;
  while (i < limit) {
    const ch = src[i] ?? "";
    if (isJsWs(ch)) {
      i += 1;
      continue;
    }
    const two = Str.slice(i, i + 2)(src);
    if (two === "//") {
      i += 2;
      while (i < limit && src[i] !== "\n" && src[i] !== "\r") i += 1;
      continue;
    }
    if (two === "/*") {
      i += 2;
      while (i + 1 < limit && Str.slice(i, i + 2)(src) !== "*/") i += 1;
      i = i + 1 < limit ? i + 2 : limit;
      continue;
    }
    break;
  }
  return i;
};

const findOperatorSpan = (
  src: string,
  leftEnd: number,
  rightStart: number,
  op: string
): ReplacementSpan | undefined => {
  let i = leftEnd;
  while (i < rightStart) {
    i = skipJsTrivia(src, i, rightStart);
    if (i >= rightStart) return undefined;
    if (Str.startsWith(op, i)(src)) return { start: i, end: i + op.length };
    i += 1;
  }
  return undefined;
};

const jsParserOptions = (
  file: string,
  language: "typescript" | "javascript"
): ParserOptions => {
  const lower = Str.toLowerCase(file);
  const isJsx = Str.endsWith(".jsx")(lower) || Str.endsWith(".tsx")(lower);
  const isCjs = Str.endsWith(".cjs")(lower) || Str.endsWith(".cts")(lower);
  const plugins: Array<ParserPlugin> = ["decorators-legacy"];
  if (isJsx) plugins.push("jsx");
  if (language === "typescript") plugins.push("typescript");
  return {
    sourceType: isCjs ? "commonjs" : "module",
    errorRecovery: true,
    createParenthesizedExpressions: true,
    attachComment: false,
    plugins,
  };
};

type JsAstVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | RegExp
  | ReadonlyArray<JsAstVal>
  | { readonly [key: string]: JsAstVal };

export interface JsAstNode {
  readonly type: string;
  readonly start?: number | null;
  readonly end?: number | null;
  readonly [key: string]: JsAstVal;
}

const bySpanStart = Order.mapInput(
  Order.Number,
  (e: ReplacementEdit) => e.span.start
);

const isJsNode = (v: unknown): v is JsAstNode =>
  typeof v === "object" &&
  v !== null &&
  !Arr.isArray(v) &&
  "type" in v &&
  typeof v.type === "string";

const nodeSpan = (node: JsAstNode): ReplacementSpan | undefined =>
  typeof node.start === "number" && typeof node.end === "number"
    ? { start: node.start, end: node.end }
    : undefined;

const unwrapExpr = (node: unknown): JsAstNode | undefined => {
  let cur = isJsNode(node) ? node : undefined;
  while (
    cur !== undefined &&
    (cur.type === "ParenthesizedExpression" ||
      cur.type === "TSAsExpression" ||
      cur.type === "TSSatisfiesExpression" ||
      cur.type === "TSNonNullExpression" ||
      cur.type === "TSTypeAssertion")
  ) {
    const inner = cur["expression"];
    cur = isJsNode(inner) ? inner : undefined;
  }
  return cur;
};

const isFunctionNode = (node: JsAstNode | undefined): node is JsAstNode =>
  node !== undefined &&
  (node.type === "FunctionDeclaration" ||
    node.type === "FunctionExpression" ||
    node.type === "ArrowFunctionExpression" ||
    node.type === "ObjectMethod" ||
    node.type === "ClassMethod" ||
    node.type === "ClassPrivateMethod");

const keyNameOf = (key: unknown): string | undefined => {
  if (!isJsNode(key)) return undefined;
  if (key.type === "Identifier" && typeof key["name"] === "string")
    return key["name"];
  if (key.type === "StringLiteral" && typeof key["value"] === "string")
    return key["value"];
  return undefined;
};

export const SKIP_JS_KEYS = new Set([
  "loc",
  "start",
  "end",
  "extra",
  "leadingComments",
  "trailingComments",
  "innerComments",
  "typeAnnotation",
  "typeParameters",
  "returnType",
  "superTypeParameters",
  "typeArguments",
  "implements",
]);

export const SKIP_JS_TYPE_NODES = new Set([
  "TSTypeAliasDeclaration",
  "TSInterfaceDeclaration",
  "TSTypeAnnotation",
  "TSTypeParameterDeclaration",
  "TSTypeParameterInstantiation",
  "TSTypeReference",
  "TSDeclareFunction",
  "TSMethodSignature",
  "TSPropertySignature",
  "TSTypeLiteral",
  "TSAsExpression",
]);

const parseSymbolSelector = (
  symbol: string
): { readonly owner?: string; readonly name: string } => {
  for (const sep of ["::", ".", "#"] as const) {
    const idx = Str.indexOf(sep)(symbol);
    if (Option.isSome(idx)) {
      return {
        owner: Str.slice(0, idx.value)(symbol),
        name: Str.slice(idx.value + sep.length)(symbol),
      };
    }
  }
  return { name: symbol };
};

export interface JsFnTarget {
  readonly fnNode: JsAstNode;
  readonly bodyNode: JsAstNode;
  readonly isConciseArrow: boolean;
}

const resolvedKeyNameOf = (node: JsAstNode): string | undefined => {
  const key = node["key"];
  if (node["computed"] === true) {
    if (
      isJsNode(key) &&
      key.type === "StringLiteral" &&
      typeof key["value"] === "string"
    )
      return key["value"];
    return undefined;
  }
  return keyNameOf(key);
};

export const NESTED_JS_SCOPE_NODES = new Set([
  "FunctionDeclaration",
  "FunctionExpression",
  "ArrowFunctionExpression",
  "ObjectMethod",
  "ClassMethod",
  "ClassPrivateMethod",
  "StaticBlock",
]);

const FLIP_OP_PREC: ReadonlyMap<string, number> = new Map([
  ["||", 1],
  ["&&", 2],
  ["==", 3],
  ["!=", 3],
  ["===", 3],
  ["!==", 3],
  ["<", 4],
  ["<=", 4],
  [">", 4],
  [">=", 4],
]);

const OP_PREC: ReadonlyMap<string, number> = new Map([
  ["??", 0],
  ["||", 1],
  ["&&", 2],
  ["|", 2.1],
  ["^", 2.2],
  ["&", 2.3],
  ["==", 3],
  ["!=", 3],
  ["===", 3],
  ["!==", 3],
  ["<", 4],
  ["<=", 4],
  [">", 4],
  [">=", 4],
  ["in", 4],
  ["instanceof", 4],
  ["<<", 5],
  [">>", 5],
  [">>>", 5],
  ["+", 6],
  ["-", 6],
  ["*", 7],
  ["/", 7],
  ["%", 7],
  ["**", 8],
]);

const needsFlipParens = (
  parent: JsAstNode | undefined,
  flippedOp: string
): boolean => {
  if (parent === undefined || parent.type === "ParenthesizedExpression")
    return false;
  if (
    parent.type === "UnaryExpression" ||
    parent.type === "MemberExpression" ||
    parent.type === "OptionalMemberExpression" ||
    parent.type === "CallExpression" ||
    parent.type === "OptionalCallExpression" ||
    parent.type === "NewExpression" ||
    parent.type === "AwaitExpression" ||
    parent.type === "TaggedTemplateExpression"
  )
    return true;
  if (
    parent.type === "BinaryExpression" ||
    parent.type === "LogicalExpression"
  ) {
    const pOp =
      typeof parent["operator"] === "string" ? parent["operator"] : "";
    if (pOp === "??" && (flippedOp === "&&" || flippedOp === "||")) return true;
    const fPrec = FLIP_OP_PREC.get(flippedOp);
    const pPrec = OP_PREC.get(pOp);
    if (fPrec !== undefined && pPrec !== undefined && fPrec < pPrec)
      return true;
  }
  return false;
};

const jsNodeKeys = (node: JsAstNode): ReadonlyArray<string> =>
  Arr.map(Rec.toEntries(node), ([k]) => k);

const findNodePath = (
  root: unknown,
  target: JsAstNode,
  path: Array<string | number> = []
): ReadonlyArray<string | number> | undefined => {
  if (root === target) return path;
  if (Arr.isArray(root)) {
    for (let i = 0; i < root.length; i += 1) {
      const hit = findNodePath(root[i], target, [...path, i]);
      if (hit !== undefined) return hit;
    }
    return undefined;
  }
  if (!isJsNode(root)) return undefined;
  for (const k of Arr.sort(jsNodeKeys(root), Order.String)) {
    if (SKIP_JS_KEYS.has(k)) continue;
    const hit = findNodePath(root[k], target, [...path, k]);
    if (hit !== undefined) return hit;
  }
  return undefined;
};

const astMatchesOutsidePath = (
  orig: unknown,
  mut: unknown,
  targetPath: ReadonlyArray<string | number>,
  depth = 0
): boolean => {
  if (depth === targetPath.length) return true;
  if (orig === mut) return true;
  if (Arr.isArray(orig) || Arr.isArray(mut)) {
    if (!Arr.isArray(orig) || !Arr.isArray(mut)) return false;
    if (orig.length !== mut.length) return false;
    const nextIdx = targetPath[depth];
    for (let i = 0; i < orig.length; i += 1) {
      if (i === nextIdx) {
        if (!astMatchesOutsidePath(orig[i], mut[i], targetPath, depth + 1))
          return false;
      } else if (!astEqual(orig[i], mut[i])) {
        return false;
      }
    }
    return true;
  }
  if (isJsNode(orig) && isJsNode(mut)) {
    if (orig.type !== mut.type) return false;
    const keysA = Arr.sort(
      Arr.filter(jsNodeKeys(orig), (k) => !SKIP_JS_KEYS.has(k)),
      Order.String
    );
    const keysB = Arr.sort(
      Arr.filter(jsNodeKeys(mut), (k) => !SKIP_JS_KEYS.has(k)),
      Order.String
    );
    if (keysA.length !== keysB.length) return false;
    const nextKey = targetPath[depth];
    for (let i = 0; i < keysA.length; i += 1) {
      const k = keysA[i];
      if (k === undefined || k !== keysB[i]) return false;
      if (k === nextKey) {
        if (!astMatchesOutsidePath(orig[k], mut[k], targetPath, depth + 1))
          return false;
      } else if (!astEqual(orig[k], mut[k])) {
        return false;
      }
    }
    return true;
  }
  return Object.is(orig, mut);
};

const astEqual = (a: unknown, b: unknown): boolean => {
  if (a === b) return true;
  if (Arr.isArray(a) || Arr.isArray(b)) {
    if (!Arr.isArray(a) || !Arr.isArray(b) || a.length !== b.length)
      return false;
    for (let i = 0; i < a.length; i += 1) {
      if (!astEqual(a[i], b[i])) return false;
    }
    return true;
  }
  if (isJsNode(a) && isJsNode(b)) {
    if (a.type !== b.type) return false;
    const keysA = Arr.sort(
      Arr.filter(jsNodeKeys(a), (k) => !SKIP_JS_KEYS.has(k)),
      Order.String
    );
    const keysB = Arr.sort(
      Arr.filter(jsNodeKeys(b), (k) => !SKIP_JS_KEYS.has(k)),
      Order.String
    );
    if (keysA.length !== keysB.length) return false;
    for (let i = 0; i < keysA.length; i += 1) {
      const k = keysA[i];
      if (k === undefined || k !== keysB[i]) return false;
      if (!astEqual(a[k], b[k])) return false;
    }
    return true;
  }
  return Object.is(a, b);
};

const findJsTargets = (
  program: JsAstNode,
  symbol: string
): {
  readonly matches: ReadonlyArray<JsFnTarget>;
  readonly nonFunctionHits: number;
} => {
  const selector = parseSymbolSelector(symbol);
  const matches: Array<JsFnTarget> = [];
  let nonFunctionHits = 0;

  const recordFn = (fn: JsAstNode) => {
    const body = isJsNode(fn["body"]) ? fn["body"] : undefined;
    if (body === undefined) return;
    matches.push({
      fnNode: fn,
      bodyNode: body,
      isConciseArrow:
        fn.type === "ArrowFunctionExpression" && body.type !== "BlockStatement",
    });
  };

  const nameMatches = (owner: string | undefined, name: string | undefined) => {
    if (name !== selector.name) return false;
    if (selector.owner !== undefined) return owner === selector.owner;
    return true;
  };

  const walk = (node: unknown, owner: string | undefined): void => {
    if (Arr.isArray(node)) {
      for (const child of node) walk(child, owner);
      return;
    }
    if (!isJsNode(node)) return;
    if (
      node.type === "TSTypeAliasDeclaration" ||
      node.type === "TSInterfaceDeclaration" ||
      node.type === "TSDeclareFunction"
    )
      return;

    if (node.type === "FunctionDeclaration") {
      const fnName = keyNameOf(node["id"]);
      if (selector.owner === undefined && nameMatches(owner, fnName)) {
        recordFn(node);
      }
      walk(node["body"], fnName ?? owner);
      return;
    }

    if (node.type === "ClassDeclaration" || node.type === "ClassExpression") {
      const className = keyNameOf(node["id"]);
      if (selector.owner === undefined && nameMatches(owner, className)) {
        nonFunctionHits += 1;
      }
      walk(node["body"], className ?? owner);
      return;
    }

    if (
      node.type === "ClassMethod" ||
      node.type === "ClassPrivateMethod" ||
      node.type === "ObjectMethod"
    ) {
      const mName = resolvedKeyNameOf(node);
      if (nameMatches(owner, mName)) recordFn(node);
      walk(node["body"], owner);
      return;
    }

    if (node.type === "ClassProperty" || node.type === "PropertyDefinition") {
      const pName = resolvedKeyNameOf(node);
      const init = unwrapExpr(node["value"]);
      if (nameMatches(owner, pName)) {
        if (isFunctionNode(init)) recordFn(init);
        else nonFunctionHits += 1;
      }
      if (init !== undefined) walk(init, owner);
      return;
    }

    if (node.type === "VariableDeclarator") {
      const vName = keyNameOf(node["id"]);
      const init = unwrapExpr(node["init"]);
      if (init !== undefined && init.type === "ObjectExpression") {
        if (selector.owner === undefined && nameMatches(owner, vName))
          nonFunctionHits += 1;
        walk(init, vName ?? owner);
        return;
      }
      if (nameMatches(owner, vName)) {
        if (isFunctionNode(init)) recordFn(init);
        else nonFunctionHits += 1;
      }
      if (init !== undefined) walk(init, vName ?? owner);
      return;
    }

    if (node.type === "ObjectProperty") {
      const pName = resolvedKeyNameOf(node);
      const val = unwrapExpr(node["value"]);
      if (nameMatches(owner, pName)) {
        if (isFunctionNode(val)) recordFn(val);
        else nonFunctionHits += 1;
      }
      if (val !== undefined) walk(val, owner);
      return;
    }

    if (node.type === "TSEnumDeclaration") {
      const enumName = keyNameOf(node["id"]);
      if (selector.owner === undefined && nameMatches(owner, enumName))
        nonFunctionHits += 1;
      return;
    }

    for (const [k, v] of Rec.toEntries(node)) {
      if (SKIP_JS_KEYS.has(k)) continue;
      walk(v, owner);
    }
  };

  walk(program, undefined);
  return { matches, nonFunctionHits };
};

export const jsAstOps = {
  astMatchesOutsidePath,
  bySpanStart,
  findJsTargets,
  findNodePath,
  findOperatorSpan,
  isJsNode,
  isJsWs,
  jsParserOptions,
  needsFlipParens,
  nodeSpan,
  parseSymbolSelector,
  unwrapExpr,
};
