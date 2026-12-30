import * as A from "effect/Array";
import * as D from "effect/Record";
import * as T from "effect/String";

import * as Sh from "./cli-shared.ts";

type Node = Record<string, unknown>;
type Value = () => ReadonlyArray<string>;
interface Scope {
  readonly outer?: Scope;
  readonly names: Map<string, Array<Value>>;
  readonly local: boolean;
}
const globals = Sh.ws("globalThis global self window");
const builtins = Sh.ws(
  "process module Reflect Function Date Math Number crypto performance fetch parseFloat Float32Array Float64Array Infinity NaN eval require createRequire getBuiltinModule"
);
const wrappers = Sh.ws(
  "ParenthesizedExpression ChainExpression TSAsExpression TSSatisfiesExpression TSNonNullExpression TSTypeAssertion TSInstantiationExpression"
);
const functions = Sh.ws(
  "FunctionDeclaration FunctionExpression ArrowFunctionExpression"
);
const blocks = Sh.ws(
  "BlockStatement CatchClause ForStatement ForInStatement ForOfStatement SwitchStatement ClassExpression ClassDeclaration StaticBlock TSModuleBlock"
);
const metadata = Sh.ws(
  "loc range extra comments tokens errors typeAnnotation typeParameters typeArguments implements returnType superTypeParameters"
);
const text = (v: unknown, k: string) => Sh.propS({ v, k }) ?? "";
const kind = (v: unknown) => text(v, "type");
const name = (v: unknown) => text(v, "name") || text(v, "value");
const list = (v: unknown): ReadonlyArray<unknown> => (A.isArray(v) ? v : []);
const empty: Value = () => [];
const ambient = (id: string) => {
  if (globals.has(id)) return ["globalThis"];
  return builtins.has(id) ? [id] : [];
};
const moduleName = (spec: string) => {
  if (spec === "effect") return "effect";
  if (spec === "effect/Effect") return "Effect";
  if (spec === "effect/ManagedRuntime") return "ManagedRuntime";
  const id = T.replace(/^node:/u, "")(spec);
  return Sh.ws("module process crypto").has(id) ? id : "";
};
const member = (base: string, key: string): ReadonlyArray<string> => {
  if (base === "globalThis") return ambient(key);
  if (base === "ManagedRuntime") return [base];
  if (key === "default") return [base];
  if (base === "effect" && (key === "Effect" || key === "ManagedRuntime"))
    return [key];
  if (base === "module" && key === "Module") return [base];
  if (base === "function" && key === "constructor") return ["Function"];
  return [`${base}.${key}`];
};
const lookup = (scope: Scope, id: string): Scope | undefined =>
  scope.names.has(id) ? scope : scope.outer && lookup(scope.outer, id);

export const visitBoundary = (input: {
  readonly program: unknown;
  readonly visit: (node: Node, values: ReadonlyArray<string>) => void;
}) => {
  const pending: Array<() => void> = [];
  const assignments: Array<() => void> = [];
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
  const project = (
    bases: ReadonlyArray<string>,
    key: string,
    computed: boolean
  ) => {
    const values = A.flatMap(bases, (base) => member(base, key));
    if (
      computed &&
      A.some(
        bases,
        (b) => b === "globalThis" || b === "module" || b === "process"
      )
    )
      values.push("computed global");
    if (
      !key &&
      A.some(bases, (b) => b === "Effect" || b === "effect" || b === "Reflect")
    )
      values.push("unresolved member");
    if (key === "constructor" && !A.contains(values, "Function"))
      values.push("unknown constructor");
    return values;
  };
  const resolve = (v: unknown, scope: Scope): ReadonlyArray<string> => {
    if (!Sh.isRec(v)) return [];
    const t = kind(v);
    if (wrappers.has(t)) return resolve(v["expression"], scope);
    if (functions.has(t)) return ["function"];
    if (t === "Identifier") {
      const id = name(v);
      const bindings = lookup(scope, id)?.names.get(id);
      return bindings ? A.flatMap(bindings, read) : ambient(id);
    }
    if (t === "Literal" && typeof v["value"] === "string")
      return ["=" + name(v)];
    if (t === "TemplateLiteral") {
      let result = "";
      const expressions = list(v["expressions"]);
      for (const [i, q] of list(v["quasis"]).entries()) {
        if (!Sh.isRec(q)) return [];
        result += text(q["value"], "cooked");
        if (i < expressions.length) {
          const part = constant(expressions[i], scope);
          if (part === undefined) return [];
          if (result.length + part.length > 1024) return [];
          result += part;
        }
      }
      return ["=" + result];
    }
    if (t === "BinaryExpression" && v["operator"] === "+") {
      const l = constant(v["left"], scope);
      const r = constant(v["right"], scope);
      return l === undefined || r === undefined || l.length + r.length > 1024
        ? []
        : ["=" + l + r];
    }
    if (t === "MemberExpression")
      return property(v, v["property"], resolve(v["object"], scope), scope);
    if (t === "ConditionalExpression")
      return [
        ...resolve(v["consequent"], scope),
        ...resolve(v["alternate"], scope),
      ];
    if (t === "LogicalExpression")
      return [...resolve(v["left"], scope), ...resolve(v["right"], scope)];
    if (t === "SequenceExpression")
      return resolve(list(v["expressions"]).at(-1), scope);
    if (t === "AssignmentExpression") return resolve(v["right"], scope);
    if (
      t === "CallExpression" &&
      A.contains(resolve(v["callee"], scope), "require")
    )
      return [moduleName(constant(list(v["arguments"])[0], scope) ?? "")];
    return [];
  };
  const constant = (v: unknown, scope: Scope) => {
    const values = resolve(v, scope);
    const [value] = values;
    return values.length === 1 && value && T.startsWith("=")(value)
      ? T.slice(1)(value)
      : undefined;
  };
  const property = (
    node: Node,
    key: unknown,
    bases: ReadonlyArray<string>,
    scope: Scope
  ) =>
    project(
      bases,
      node["computed"] === true ? (constant(key, scope) ?? "") : name(key),
      node["computed"] === true
    );
  const emit = (node: Node, value: Value) =>
    pending.push(() => input.visit(node, read(value)));
  const bind = (
    pattern: unknown,
    scope: Scope,
    value: Value,
    assign = false
  ): void => {
    if (!Sh.isRec(pattern)) return;
    switch (kind(pattern)) {
      case "Identifier": {
        const id = name(pattern);
        const target = assign ? lookup(scope, id) : scope;
        if (target)
          target.names.set(id, [...(target.names.get(id) ?? []), value]);
        return;
      }
      case "AssignmentPattern":
        bind(
          pattern["left"],
          scope,
          () => [...read(value), ...resolve(pattern["right"], scope)],
          assign
        );
        return;
      case "ObjectPattern":
        for (const item of list(pattern["properties"])) {
          if (!Sh.isRec(item)) continue;
          if (kind(item) === "RestElement")
            bind(item["argument"], scope, value, assign);
          else {
            const selected = () =>
              property(item, item["key"], read(value), scope);
            emit(item, selected);
            bind(item["value"], scope, selected, assign);
          }
        }
        return;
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
  const walk = (v: unknown, outer: Scope, parent = ""): void => {
    if (A.isArray(v)) {
      for (const child of v) walk(child, outer, parent);
      return;
    }
    if (!Sh.isRec(v)) return;
    const t = kind(v);
    if (!t || v["declare"] === true) return;
    if (wrappers.has(t)) return walk(v["expression"], outer);
    if (t === "TSImportEqualsDeclaration") return void emit(v, empty);
    if (
      T.startsWith("TS")(t) &&
      t !== "TSEnumDeclaration" &&
      t !== "TSModuleDeclaration" &&
      t !== "TSModuleBlock" &&
      t !== "TSParameterProperty"
    )
      return;
    const fn = functions.has(t);
    const scope: Scope =
      fn || blocks.has(t)
        ? { outer, names: new Map(), local: fn || t === "StaticBlock" }
        : outer;
    if (t === "ExportNamedDeclaration" && Sh.isRec(v["source"])) {
      if (v["exportKind"] === "type") return;
      const base = moduleName(name(v["source"]));
      for (const spec of list(v["specifiers"])) {
        if (!Sh.isRec(spec) || spec["exportKind"] === "type") continue;
        emit(spec, () => member(base, name(spec["local"])));
      }
      return;
    }
    if (t === "ImportDeclaration") {
      if (v["importKind"] === "type") return;
      const base = moduleName(name(v["source"]));
      for (const spec of list(v["specifiers"])) {
        if (!Sh.isRec(spec) || spec["importKind"] === "type") continue;
        const key = name(spec["imported"]);
        const imported = () => {
          if (!base) return [];
          return key ? member(base, key) : [base];
        };
        bind(spec["local"], scope, imported);
        emit(spec, imported);
      }
      return;
    }
    if (fn) {
      bind(v["id"], t === "FunctionDeclaration" ? outer : scope, () => [
        "function",
      ]);
      for (const param of list(v["params"])) bind(param, scope, empty);
    } else if (
      t === "ClassDeclaration" ||
      t === "ClassExpression" ||
      t === "TSEnumDeclaration" ||
      t === "TSModuleDeclaration"
    )
      bind(v["id"], t === "ClassExpression" ? scope : outer, empty);
    else if (t === "CatchClause") bind(v["param"], scope, empty);
    else if (t === "VariableDeclarator") {
      let target = scope;
      while (parent === "var" && target.outer && !target.local)
        target = target.outer;
      bind(v["id"], target, () => resolve(v["init"], scope));
    } else if (t === "AssignmentExpression") {
      if (v["operator"] === "/=") emit(v, empty);
      if (
        v["operator"] === "=" ||
        v["operator"] === "||=" ||
        v["operator"] === "??=" ||
        v["operator"] === "&&="
      )
        assignments.push(() =>
          bind(v["left"], scope, () => resolve(v["right"], scope), true)
        );
    } else if (t === "Identifier") {
      const id = name(v);
      if (builtins.has(id))
        emit(v, () => (lookup(scope, id) ? [] : ambient(id)));
    } else if (t === "MemberExpression") emit(v, () => resolve(v, scope));
    else if (t === "NewExpression" || t === "CallExpression")
      emit(v, () => {
        const callee = resolve(v["callee"], scope);
        if (
          A.some(
            callee,
            (x) => x === "Reflect.apply" || x === "Reflect.construct"
          )
        )
          return resolve(list(v["arguments"])[0], scope);
        return callee;
      });
    else if (t === "Literal" || v["operator"] === "/" || v["operator"] === "/=")
      emit(v, empty);
    for (const [k, child] of D.toEntries(v)) {
      if (
        metadata.has(k) ||
        k === "id" ||
        k === "exported" ||
        k === "label" ||
        (v["computed"] !== true && (k === "key" || k === "property")) ||
        (k === "left" &&
          t === "AssignmentPattern" &&
          kind(child) === "Identifier")
      )
        continue;
      walk(child, scope, t === "VariableDeclaration" ? text(v, "kind") : t);
    }
  };
  walk(input.program, { names: new Map(), local: true });
  for (const assign of assignments) assign();
  for (const visit of pending) visit();
};
