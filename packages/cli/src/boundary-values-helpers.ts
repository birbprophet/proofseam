import * as A from "effect/Array";
import * as T from "effect/String";

import * as Sh from "./cli-shared.ts";

export type Node = Sh.AnyRec;
export type Value = () => ReadonlyArray<string>;

export interface Scope {
  readonly outer?: Scope;
  readonly names: Map<string, Array<Value>>;
  readonly local: boolean;
  readonly linear: boolean;
  readonly exposed: Set<string>;
  readonly mutated: Set<string>;
}

export const builtins = Sh.ws(
  "process module Reflect Function Date Math Number crypto performance fetch parseFloat Float32Array Float64Array Infinity NaN eval require createRequire getBuiltinModule"
);
export const wrappers = Sh.ws(
  "ParenthesizedExpression ChainExpression TSAsExpression TSSatisfiesExpression TSNonNullExpression TSTypeAssertion TSInstantiationExpression"
);
export const functions = Sh.ws(
  "FunctionDeclaration FunctionExpression ArrowFunctionExpression"
);
const blocks = Sh.ws(
  "BlockStatement CatchClause ForStatement ForInStatement ForOfStatement SwitchStatement ClassExpression ClassDeclaration StaticBlock TSModuleBlock"
);
export const metadata = Sh.ws(
  "loc range extra comments tokens errors typeAnnotation typeParameters typeArguments implements returnType superTypeParameters"
);

const text = (v: unknown, k: string) => Sh.propS({ v, k }) ?? "";
const kind = (v: unknown) => text(v, "type");
const name = (v: unknown) => text(v, "name") || text(v, "value");
const isAnyArray = (v: Sh.AnyRecValue): v is ReadonlyArray<Sh.AnyRecValue> =>
  A.isArray(v);
const list = (v: Sh.AnyRecValue): ReadonlyArray<Sh.AnyRecValue> =>
  isAnyArray(v) ? v : [];
export const empty: Value = () => [];

const lookup = (scope: Scope, id: string): Scope | undefined =>
  scope.names.has(id) ? scope : scope.outer && lookup(scope.outer, id);

const localScope = (scope: Scope): Scope =>
  scope.local || !scope.outer ? scope : localScope(scope.outer);

const offset = (node: Node, k: string) =>
  typeof node[k] === "number" ? node[k] : 0;

const createReadCache = () => {
  const active = new Set<Value>();
  const cache = new Map<Value, ReadonlyArray<string>>();
  const read = (value: Value): ReadonlyArray<string> => {
    const hit = cache.get(value);
    if (hit) return hit;
    if (active.has(value)) return [];
    active.add(value);
    const result = A.dedupe(value());
    active.delete(value);
    cache.set(value, result);
    return result;
  };
  return { read, clear: () => cache.clear() };
};

const isSkippedTsType = (t: string): boolean =>
  T.startsWith("TS")(t) &&
  t !== "TSEnumDeclaration" &&
  t !== "TSModuleDeclaration" &&
  t !== "TSModuleBlock" &&
  t !== "TSParameterProperty";

const createChildScope = (
  t: string,
  outer: Scope,
  parent: string,
  fn: boolean
): Scope =>
  fn || blocks.has(t)
    ? {
        outer,
        names: new Map(),
        exposed: new Set(),
        mutated: new Set(),
        local: fn || t === "StaticBlock",
        linear:
          fn ||
          (outer.linear &&
            t === "BlockStatement" &&
            (parent === "BlockStatement" ||
              parent === "Program" ||
              functions.has(parent))),
      }
    : outer;

const shouldSyntaxChild = (
  v: Node,
  t: string,
  k: string,
  child: unknown,
  fn: boolean
): boolean =>
  k === "typeAnnotation" ||
  k === "typeParameters" ||
  k === "typeArguments" ||
  k === "returnType" ||
  k === "exported" ||
  k === "label" ||
  (t === "AssignmentPattern" && k === "left" && kind(child) === "Identifier") ||
  (k === "id" && t !== "VariableDeclarator" && !fn) ||
  (k === "key" &&
    v["computed"] !== true &&
    t !== "Property" &&
    t !== "MethodDefinition");

const runSyntaxWalk = (input: {
  readonly node: unknown;
  readonly scope: Scope;
  readonly emit: (node: Node, value: Value) => void;
  readonly fallback: (node: unknown, scope: Scope) => ReadonlyArray<string>;
  readonly resolve: (v: unknown, scope: Scope) => ReadonlyArray<string>;
}) =>
  Sh.walkAst({
    node: input.node,
    skip: (n) => {
      if (n["computed"] === true) return "";
      const t = kind(n);
      if (t === "Property" || t === "MethodDefinition") return "key";
      return t === "MemberExpression" ? "property" : "";
    },
    visit: (n) => {
      const t = kind(n);
      if (t === "Identifier" && builtins.has(name(n)))
        input.emit(n, () => input.fallback(n, input.scope));
      if (t === "Literal" || n["operator"] === "/" || n["operator"] === "/=")
        input.emit(n, empty);
      if (t === "MemberExpression")
        input.emit(n, () => input.resolve(n, input.scope));
      if (t === "CallExpression" || t === "NewExpression")
        input.emit(n, () => input.resolve(n["callee"], input.scope));
    },
  });

const computeDeclRole = (
  v: Node,
  t: string,
  parent: string,
  scope: Scope
): string => {
  let role = t;
  if (t === "VariableDeclaration") {
    role = parent === "ExportNamedDeclaration" ? "export" : text(v, "kind");
    if (role === "var" && parent !== "Program" && parent !== "BlockStatement")
      role = "conditional var";
  }
  if (t === "VariableDeclarator" && parent === "export") {
    scope.exposed.add(name(v["id"]));
    scope.mutated.add(name(v["id"]));
  }
  return role;
};

const isAssignOp = (op: unknown): boolean =>
  op === "=" || op === "||=" || op === "??=" || op === "&&=";

const isTypeDecl = (t: string): boolean =>
  t === "ClassDeclaration" ||
  t === "ClassExpression" ||
  t === "TSEnumDeclaration" ||
  t === "TSModuleDeclaration";

const bindNonObject = (input: {
  readonly pattern: Node;
  readonly scope: Scope;
  readonly value: Value;
  readonly assign: boolean;
  readonly bind: (p: unknown, s: Scope, val: Value, assign?: boolean) => void;
}): void => {
  const { pattern, scope, value, assign, bind } = input;
  switch (kind(pattern)) {
    case "Identifier": {
      const id = name(pattern);
      const target = assign ? lookup(scope, id) : scope;
      if (target)
        target.names.set(id, [...(target.names.get(id) ?? []), value]);
      return;
    }
    case "ArrayPattern":
      for (const item of list(pattern["elements"]))
        bind(item, scope, empty, assign);
      return;
    case "TSParameterProperty":
      bind(pattern["parameter"], scope, value, assign);
      return;
    case "RestElement":
      bind(pattern["argument"], scope, empty, assign);
  }
};

const bindDeclNode = (input: {
  readonly v: Node;
  readonly t: string;
  readonly fn: boolean;
  readonly outer: Scope;
  readonly scope: Scope;
  readonly initialized: Map<
    Value,
    { readonly start: number; readonly owner?: Scope }
  >;
  readonly definitions: Map<Value, { init: unknown; scope: Scope }>;
  readonly bind: (p: unknown, s: Scope, val: Value, assign?: boolean) => void;
}): boolean => {
  const { v, t, fn, outer, scope, initialized, definitions, bind } = input;
  if (fn) {
    if (kind(v["id"]) === "Identifier") {
      const value = () => ["function"];
      initialized.set(value, { start: 0 });
      definitions.set(value, { init: v, scope });
      bind(v["id"], t === "FunctionDeclaration" ? outer : scope, value);
    }
    for (const param of list(v["params"])) bind(param, scope, empty);
    return true;
  }
  if (isTypeDecl(t)) {
    bind(v["id"], t === "ClassExpression" ? scope : outer, empty);
    return true;
  }
  if (t === "CatchClause") {
    bind(v["param"], scope, empty);
    return true;
  }
  return false;
};

const resolveSimpleComposite = (input: {
  readonly v: Node;
  readonly t: string;
  readonly scope: Scope;
  readonly resolve: (v: unknown, scope: Scope) => ReadonlyArray<string>;
  readonly combine: (
    a: ReadonlyArray<string>,
    b: ReadonlyArray<string>
  ) => ReadonlyArray<string>;
  readonly property: (
    n: Node,
    k: unknown,
    b: ReadonlyArray<string>,
    s: Scope
  ) => ReadonlyArray<string>;
}): ReadonlyArray<string> | undefined => {
  const { v, t, scope, resolve, combine, property } = input;
  if (t === "BinaryExpression" && v["operator"] === "+")
    return combine(resolve(v["left"], scope), resolve(v["right"], scope));
  if (t === "MemberExpression")
    return property(v, v["property"], resolve(v["object"], scope), scope);
  if (t === "AssignmentExpression") return resolve(v["right"], scope);
  return undefined;
};

const unwrapExpr = (v: unknown): unknown => {
  let init = v;
  while (Sh.isRec(init) && wrappers.has(kind(init))) init = init["expression"];
  return init;
};

const handleNonValueNode = (input: {
  readonly v: Node;
  readonly t: string;
  readonly outer: Scope;
  readonly parent: string;
  readonly syntax: (n: unknown, s: Scope) => void;
  readonly walk: (n: unknown, s: Scope, p?: string) => void;
  readonly emit: (n: Node, val: Value) => void;
}): boolean => {
  const { v, t, outer, parent, syntax, walk, emit } = input;
  if (v["declare"] === true) {
    syntax(v, outer);
    return true;
  }
  if (wrappers.has(t)) {
    syntax(v["typeAnnotation"], outer);
    walk(v["expression"], outer, parent);
    return true;
  }
  if (t === "TSImportEqualsDeclaration") {
    emit(v, empty);
    syntax(v, outer);
    return true;
  }
  if (isSkippedTsType(t)) {
    syntax(v, outer);
    return true;
  }
  return false;
};

const finishBoundary = (input: {
  readonly scopes: ReadonlyArray<Scope>;
  readonly receivers: ReadonlyArray<() => void>;
  readonly pending: ReadonlyArray<() => void>;
  readonly clearCache: () => void;
  readonly invalidate: (scope: Scope, id: string, write?: boolean) => void;
}): void => {
  const { scopes, receivers, pending, clearCache, invalidate } = input;
  for (const scope of scopes)
    for (const id of scope.mutated) invalidate(scope, id, true);
  for (const scope of scopes)
    for (const id of scope.exposed) invalidate(scope, id, false);
  for (const check of receivers) check();
  clearCache();
  for (const visit of pending) visit();
};

const makeRootScope = (): Scope => ({
  names: new Map(),
  exposed: new Set(),
  mutated: new Set(),
  local: true,
  linear: true,
});

export const boundaryValuesHelpers = {
  bindDeclNode,
  bindNonObject,
  computeDeclRole,
  createChildScope,
  createReadCache,
  finishBoundary,
  handleNonValueNode,
  isAssignOp,
  kind,
  list,
  localScope,
  lookup,
  makeRootScope,
  name,
  offset,
  resolveSimpleComposite,
  runSyntaxWalk,
  shouldSyntaxChild,
  text,
  unwrapExpr,
};
