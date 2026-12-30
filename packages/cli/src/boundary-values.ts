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
  readonly exposed: Set<string>;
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
  if (base === "object method" && key === "constructor") return ["own method"];
  if (base === "crypto parameter" && key === "getRandomValues")
    return ["crypto.getRandomValues"];
  if (base === "require parameter" && key === "resolve")
    return ["module.require"];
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
  const scopes: Array<Scope> = [];
  const definitions = new Map<Value, { init: unknown; scope: Scope }>();
  const stable = (
    v: unknown,
    scope: Scope,
    test: (node: Node, at: Scope, seen: Set<Value>) => boolean,
    seen = new Set<Value>()
  ): boolean => {
    if (!Sh.isRec(v)) return false;
    const t = kind(v);
    if (wrappers.has(t)) return stable(v["expression"], scope, test, seen);
    if (t === "ConditionalExpression")
      return (
        stable(v["consequent"], scope, test, seen) &&
        stable(v["alternate"], scope, test, seen)
      );
    if (t !== "Identifier") return test(v, scope, seen);
    const id = name(v);
    const owner = lookup(scope, id);
    const bindings = owner?.names.get(id);
    const value = bindings?.[0];
    if (!owner || !value || bindings.length !== 1 || seen.has(value))
      return false;
    const def = definitions.get(value);
    if (!def) return false;
    seen.add(value);
    const result = stable(def.init, def.scope, test, seen);
    seen.delete(value);
    return result;
  };
  const nonempty = (node: Node, scope: Scope, seen: Set<Value>): boolean => {
    if (kind(node) === "Literal") return text(node, "value").length > 0;
    if (kind(node) !== "ArrayExpression") return false;
    return A.some(
      list(node["elements"]),
      (item) =>
        !Sh.isRec(item) ||
        kind(item) !== "SpreadElement" ||
        stable(item["argument"], scope, nonempty, seen)
    );
  };
  const ownMethod = (node: Node, scope: Scope): boolean => {
    if (kind(node) !== "ObjectExpression") return false;
    const properties = list(node["properties"]);
    if (A.some(properties, (item) => text(item, "kind") === "get"))
      return false;
    for (const item of A.reverse(properties)) {
      if (!Sh.isRec(item) || kind(item) !== "Property") return false;
      const key =
        item["computed"] === true
          ? constant(item["key"], scope)
          : name(item["key"]);
      if (key === undefined) return false;
      if (key === "constructor")
        return (
          item["kind"] === "init" &&
          stable(item["value"], scope, (fn) => functions.has(kind(fn)))
        );
    }
    return false;
  };
  const receivers: Array<() => void> = [];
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
    if (
      key === "constructor" &&
      !A.contains(values, "Function") &&
      !A.contains(values, "own method")
    )
      values.push("unknown constructor");
    return values;
  };
  const resolve = (v: unknown, scope: Scope): ReadonlyArray<string> => {
    if (!Sh.isRec(v)) return [];
    const t = kind(v);
    if (wrappers.has(t)) return resolve(v["expression"], scope);
    if (functions.has(t)) return ["function"];
    if (t === "ObjectExpression" && ownMethod(v, scope))
      return ["object method"];
    if (t === "Identifier") {
      const id = name(v);
      const bindings = lookup(scope, id)?.names.get(id);
      const values = bindings ? A.flatMap(bindings, read) : ambient(id);
      if (A.contains(values, "object method") && !stable(v, scope, ownMethod))
        return A.filter(values, (x) => x !== "object method");
      return values;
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
    if (t === "ConditionalExpression") {
      const arms = [
        ...resolve(v["consequent"], scope),
        ...resolve(v["alternate"], scope),
      ];
      return A.contains(arms, "object method") && !stable(v, scope, ownMethod)
        ? A.filter(arms, (x) => x !== "object method")
        : arms;
    }
    if (t === "LogicalExpression")
      return [...resolve(v["left"], scope), ...resolve(v["right"], scope)];
    if (t === "SequenceExpression")
      return resolve(list(v["expressions"]).at(-1), scope);
    if (t === "AssignmentExpression") return resolve(v["right"], scope);
    if (t === "CallExpression") {
      const callee = resolve(v["callee"], scope);
      if (A.contains(callee, "require"))
        return [moduleName(constant(list(v["arguments"])[0], scope) ?? "")];
      if (
        A.some(
          callee,
          (x) => x === "createRequire" || x === "module.createRequire"
        )
      )
        return ["require"];
    }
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
    pending.push(() => input.visit(node, value()));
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
    if (wrappers.has(t)) return walk(v["expression"], outer, parent);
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
        ? {
            outer,
            names: new Map(),
            exposed: new Set(),
            local: fn || t === "StaticBlock",
          }
        : outer;
    if (scope !== outer) scopes.push(scope);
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
      if (kind(v["id"]) === "Identifier") {
        const value = () => ["function"];
        definitions.set(value, { init: v, scope });
        bind(v["id"], t === "FunctionDeclaration" ? outer : scope, value);
      }
      for (const param of list(v["params"])) {
        const id = name(param);
        bind(
          param,
          scope,
          id === "crypto" || id === "require"
            ? () => [`${id} parameter`]
            : empty
        );
      }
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
      const value = () => resolve(v["init"], scope);
      if (kind(v["id"]) === "Identifier") {
        definitions.set(value, { init: v["init"], scope });
        if (name(v["id"]) === "require") emit(v, value);
      }
      bind(v["id"], target, value);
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
      if (parent !== "SpreadElement" && parent !== "read" && parent !== "alias")
        scope.exposed.add(id);
      if (builtins.has(id))
        emit(v, () => (lookup(scope, id) ? [] : ambient(id)));
    } else if (t === "MemberExpression") emit(v, () => resolve(v, scope));
    else if (t === "NewExpression" || t === "CallExpression")
      emit(v, () => {
        const callee = resolve(v["callee"], scope);
        if (
          t === "NewExpression" &&
          A.contains(callee, "Date") &&
          A.some(
            list(v["arguments"]),
            (arg) =>
              Sh.isRec(arg) &&
              kind(arg) === "SpreadElement" &&
              stable(arg["argument"], scope, nonempty)
          )
        )
          return A.filter(callee, (x) => x !== "Date");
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
      let role = t;
      if (t === "VariableDeclaration")
        role = parent === "ExportNamedDeclaration" ? "export" : text(v, "kind");
      if (t === "VariableDeclarator" && parent === "export")
        scope.exposed.add(name(v["id"]));
      if (t === "ConditionalExpression" && k !== "test") role = parent;
      if (
        (k === "left" &&
          (t === "AssignmentExpression" ||
            t === "ForInStatement" ||
            t === "ForOfStatement")) ||
        (k === "argument" &&
          (t === "UpdateExpression" || v["operator"] === "delete")) ||
        t === "ObjectPattern" ||
        t === "ArrayPattern" ||
        parent === "write"
      )
        role = "write";
      if (t === "MemberExpression" && k === "object" && role !== "write") {
        if (parent === "call") {
          if (v["computed"] === true) {
            receivers.push(() => {
              if (constant(v["property"], scope) !== "constructor")
                expose(scope, child);
            });
            role = "read";
          } else if (name(v["property"]) === "constructor") role = "read";
        } else role = "read";
      }
      if (k === "callee" || k === "tag") role = "call";
      if (
        t === "VariableDeclarator" &&
        parent === "const" &&
        k === "init" &&
        (kind(v["id"]) === "Identifier" || kind(v["id"]) === "ObjectPattern")
      )
        role = "alias";
      walk(child, scope, role);
    }
  };
  const root: Scope = { names: new Map(), exposed: new Set(), local: true };
  scopes.push(root);
  walk(input.program, root);
  for (const assign of assignments) assign();
  const expose = (scope: Scope, node: unknown): void => {
    if (!Sh.isRec(node)) return;
    const t = kind(node);
    if (wrappers.has(t)) return expose(scope, node["expression"]);
    if (t === "ConditionalExpression") {
      expose(scope, node["consequent"]);
      expose(scope, node["alternate"]);
    }
    if (t !== "Identifier") return;
    invalidate(scope, name(node));
  };
  const invalidate = (scope: Scope, id: string): void => {
    const owner = lookup(scope, id);
    if (!owner) return;
    for (const value of owner.names.get(id) ?? []) {
      const def = definitions.get(value);
      if (!def || functions.has(kind(def.init))) continue;
      definitions.delete(value);
      expose(def.scope, def.init);
    }
  };
  for (const scope of scopes)
    for (const id of scope.exposed) invalidate(scope, id);
  for (const check of receivers) check();
  cache.clear();
  for (const visit of pending) visit();
};
