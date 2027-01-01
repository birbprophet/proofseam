import * as A from "effect/Array";
import * as D from "effect/Record";
import * as T from "effect/String";

import type { Node, Scope, Value } from "./boundary-values-helpers.ts";
import {
  boundaryValuesHelpers,
  builtins,
  empty,
  functions,
  metadata,
  wrappers,
} from "./boundary-values-helpers.ts";
import * as Sh from "./cli-shared.ts";

const H = boundaryValuesHelpers;
const { kind, list, localScope, lookup, name, offset, text } = H;

const globals = Sh.ws("globalThis global self window");
const ambient = (id: string) => {
  if (globals.has(id)) return ["globalThis"];
  return builtins.has(id) ? [id] : [];
};
const combine = (left: ReadonlyArray<string>, right: ReadonlyArray<string>) => {
  const joined = new Set<string>();
  for (const a of left) {
    if (a === "unknown keys") return [a];
    if (!T.startsWith("=")(a)) continue;
    for (const b of right) {
      if (b === "unknown keys") return [b];
      if (!T.startsWith("=")(b)) continue;
      if (joined.size >= 256 || a.length + b.length > 1026)
        return ["unknown keys"];
      joined.add(a + T.slice(1)(b));
    }
  }
  return [...joined];
};
const moduleName = (spec: string) => {
  if (spec === "effect") return "effect";
  if (spec === "effect/Effect") return "Effect";
  if (spec === "effect/ManagedRuntime") return "ManagedRuntime";
  const id = T.replace(/^node:/u, "")(spec);
  return Sh.ws("module process crypto perf_hooks").has(id) ? id : "";
};
const member = (base: string, key: string): ReadonlyArray<string> => {
  if (base === "perf_hooks" && key === "performance") return ["performance"];
  if (base === "crypto" && key === "webcrypto") return ["crypto"];
  if (base === "object method" && key === "constructor") return ["own method"];
  if (base === "require" && key === "resolve") return ["module.require"];
  if (base === "globalThis") return ambient(key);
  if (base === "ManagedRuntime") return [base];
  if (key === "default") return [base];
  if (base === "effect" && (key === "Effect" || key === "ManagedRuntime"))
    return [key];
  if (base === "module" && key === "Module") return [base];
  if (base === "function" && key === "constructor") return ["Function"];
  return [`${base}.${key}`];
};
const plainObject = (node: unknown) =>
  Sh.isRec(node) &&
  kind(node) === "ObjectExpression" &&
  A.every(
    list(node["properties"]),
    (item) =>
      Sh.isRec(item) &&
      kind(item) === "Property" &&
      text(item, "kind") === "init" &&
      name(item["key"]) !== "__proto__"
  );

export const visitBoundary = (input: {
  readonly program: unknown;
  readonly visit: (node: Node, values: ReadonlyArray<string>) => void;
}) => {
  const initialized = new Map<
    Value,
    { readonly start: number; readonly owner?: Scope }
  >();
  const fallback = (node: unknown, scope: Scope) => {
    if (!Sh.isRec(node)) return [];
    const id = name(node);
    const bindings = lookup(scope, id)?.names.get(id);
    if (
      bindings &&
      A.every(bindings, (binding) => {
        const info = initialized.get(binding);
        return (
          info !== undefined &&
          info.start <= offset(node, "start") &&
          (info.owner === undefined || localScope(scope) === info.owner)
        );
      })
    )
      return [];
    return ambient(id);
  };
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
  const readCache = H.createReadCache();
  const { read } = readCache;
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
      const values = bindings ? A.flatMap(bindings, read) : [];
      if (globals.has(id) || builtins.has(id))
        values.push(...fallback(v, scope));
      if (A.contains(values, "object method") && !stable(v, scope, ownMethod))
        return A.filter(values, (x) => x !== "object method");
      return values;
    }
    if (t === "Literal" && typeof v["value"] === "string")
      return ["=" + name(v)];
    if (t === "TemplateLiteral") {
      let result = ["="];
      const expressions = list(v["expressions"]);
      for (const [i, q] of list(v["quasis"]).entries()) {
        if (!Sh.isRec(q)) return [];
        result = combine(result, ["=" + text(q["value"], "cooked")]);
        if (i < expressions.length)
          result = combine(result, resolve(expressions[i], scope));
      }
      return result;
    }
    const composite = H.resolveSimpleComposite({
      v,
      t,
      scope,
      resolve,
      combine,
      property,
    });
    if (composite !== undefined) return composite;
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
    const values = A.dedupe(resolve(v, scope));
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
  ) => {
    if (node["computed"] !== true) return project(bases, name(key), false);
    const keys = A.dedupe(resolve(key, scope));
    if (keys.length === 0) return project(bases, "", true);
    return A.flatMap(keys, (value) =>
      value === "unknown keys"
        ? ["unresolved member"]
        : project(
            bases,
            T.startsWith("=")(value) ? T.slice(1)(value) : "",
            true
          )
    );
  };
  const emit = (node: Node, value: Value) =>
    pending.push(() => input.visit(node, value()));
  const bind = (
    pattern: unknown,
    scope: Scope,
    value: Value,
    assign = false
  ): void => {
    if (!Sh.isRec(pattern)) return;
    if (kind(pattern) === "ObjectPattern") {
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
    }
    if (kind(pattern) === "AssignmentPattern")
      return bind(
        pattern["left"],
        scope,
        () => [...read(value), ...resolve(pattern["right"], scope)],
        assign
      );
    H.bindNonObject({ pattern, scope, value, assign, bind });
  };
  const syntax = (node: unknown, scope: Scope) =>
    H.runSyntaxWalk({ node, scope, emit, fallback, resolve });
  const walk = (v: unknown, outer: Scope, parent = ""): void => {
    if (A.isArray(v)) {
      for (const child of v) walk(child, outer, parent);
      return;
    }
    if (!Sh.isRec(v)) return;
    const t = kind(v);
    if (!t) return;
    if (H.handleNonValueNode({ v, t, outer, parent, syntax, walk, emit }))
      return;
    const fn = functions.has(t);
    const scope = H.createChildScope(t, outer, parent, fn);
    if (scope !== outer) scopes.push(scope);
    if (
      t === "ExportAllDeclaration" ||
      (t === "ExportNamedDeclaration" && Sh.isRec(v["source"]))
    ) {
      if (t === "ExportAllDeclaration" && v["exportKind"] !== "type") {
        const origin = moduleName(name(v["source"]));
        if (
          origin === "Effect" ||
          origin === "effect" ||
          origin === "ManagedRuntime"
        )
          emit(v, () => ["Effect.*"]);
        else if (origin === "module") emit(v, () => ["module.createRequire"]);
        else if (origin === "process")
          emit(v, () => ["process.getBuiltinModule", "process.env"]);
        else if (origin === "crypto") emit(v, () => ["crypto.randomBytes"]);
      }
      if (v["exportKind"] === "type") return syntax(v, scope);
      const base = moduleName(name(v["source"]));
      for (const spec of list(v["specifiers"])) {
        syntax(spec, scope);
        if (!Sh.isRec(spec) || spec["exportKind"] === "type") continue;
        emit(spec, () => member(base, name(spec["local"])));
      }
      return;
    }
    if (t === "ImportDeclaration") {
      if (v["importKind"] === "type") return syntax(v, scope);
      const base = moduleName(name(v["source"]));
      for (const spec of list(v["specifiers"])) {
        if (!Sh.isRec(spec)) continue;
        syntax(spec["imported"], scope);
        if (spec["importKind"] === "type") {
          syntax(spec["local"], scope);
          continue;
        }
        const key = name(spec["imported"]);
        const imported = () => {
          if (!base) return [];
          return key ? member(base, key) : [base];
        };
        if (base) initialized.set(imported, { start: 0 });
        bind(spec["local"], scope, imported);
        if (builtins.has(name(spec["local"])))
          emit(spec, () => fallback(spec["local"], scope));
        emit(spec, imported);
      }
      return;
    }
    const boundDecl = H.bindDeclNode({
      v,
      t,
      fn,
      outer,
      scope,
      initialized,
      definitions,
      bind,
    });
    if (!boundDecl && t === "VariableDeclarator") {
      let target = scope;
      while (
        (parent === "var" || parent === "conditional var") &&
        target.outer &&
        !target.local
      )
        target = target.outer;
      const value = () => resolve(v["init"], scope);
      if (kind(v["id"]) === "Identifier") {
        const init = H.unwrapExpr(v["init"]);
        if (
          parent !== "conditional var" &&
          (parent !== "var" || scope.linear) &&
          (functions.has(kind(init)) ||
            kind(init) === "Literal" ||
            plainObject(init) ||
            kind(init) === "ArrayExpression")
        )
          initialized.set(
            value,
            parent === "var"
              ? { start: offset(v, "end"), owner: target }
              : { start: offset(v, "end") }
          );
        else if (builtins.has(name(v["id"])))
          emit(v, () => fallback(v["id"], target));
        definitions.set(value, { init: v["init"], scope });
        if (name(v["id"]) === "require") emit(v, value);
      }
      bind(v["id"], target, value);
    } else if (t === "AssignmentExpression") {
      if (v["operator"] === "/=") emit(v, empty);
      if (H.isAssignOp(v["operator"]))
        assignments.push(() =>
          bind(v["left"], scope, () => resolve(v["right"], scope), true)
        );
    } else if (
      (t === "ForInStatement" || t === "ForOfStatement") &&
      kind(v["left"]) !== "VariableDeclaration"
    )
      assignments.push(() => bind(v["left"], scope, empty, true));
    else if (t === "Identifier") {
      const id = name(v);
      if (
        parent !== "SpreadElement" &&
        parent !== "read" &&
        parent !== "alias"
      ) {
        scope.exposed.add(id);
        if (parent !== "call" && parent !== "MemberExpression")
          scope.mutated.add(id);
      }
      if (builtins.has(id)) emit(v, () => fallback(v, scope));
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
        const [target, args] = list(v["arguments"]);
        if (A.some(callee, (x) => x === "Reflect.construct")) {
          input.visit(
            {
              ...v,
              type: "NewExpression",
              arguments: stable(args, scope, nonempty) ? [args] : [],
            },
            resolve(target, scope)
          );
        }
        if (A.some(callee, (x) => x === "Reflect.apply"))
          return [...callee, ...resolve(target, scope)];
        return callee;
      });
    else if (t === "Literal" || v["operator"] === "/" || v["operator"] === "/=")
      emit(v, empty);
    for (const [k, child] of D.toEntries(v)) {
      if (H.shouldSyntaxChild(v, t, k, child, fn)) syntax(child, scope);
      if (
        metadata.has(k) ||
        (k === "id" &&
          (t !== "VariableDeclarator" || kind(child) === "Identifier")) ||
        k === "exported" ||
        k === "label" ||
        (v["computed"] !== true && (k === "key" || k === "property")) ||
        (k === "left" &&
          t === "AssignmentPattern" &&
          kind(child) === "Identifier")
      )
        continue;
      let role = H.computeDeclRole(v, t, parent, scope);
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
        (parent === "write" && !(t === "AssignmentPattern" && k === "right"))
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
        t === "CallExpression" &&
        k === "arguments" &&
        A.isArray(child) &&
        child.length >= 2
      ) {
        for (const [index, arg] of child.entries()) {
          if (
            index === 1 &&
            (kind(arg) === "Identifier" ||
              kind(arg) === "ConditionalExpression" ||
              wrappers.has(kind(arg)))
          ) {
            receivers.push(() => {
              const targets = resolve(v["callee"], scope);
              if (targets.length !== 1 || targets[0] !== "Reflect.construct")
                expose(scope, arg, true);
            });
            walk(arg, scope, "read");
          } else walk(arg, scope, role);
        }
        continue;
      }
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
  const root = H.makeRootScope();
  scopes.push(root);
  walk(input.program, root);
  for (const assign of assignments) assign();
  const expose = (scope: Scope, node: unknown, write = false): void => {
    if (!Sh.isRec(node)) return;
    const t = kind(node);
    if (wrappers.has(t)) return expose(scope, node["expression"], write);
    if (t === "ConditionalExpression") {
      expose(scope, node["consequent"], write);
      expose(scope, node["alternate"], write);
    }
    if (t !== "Identifier") return;
    invalidate(scope, name(node), write);
  };
  const invalidate = (scope: Scope, id: string, write = false): void => {
    const owner = lookup(scope, id);
    if (!owner) return;
    for (const value of owner.names.get(id) ?? []) {
      const def = definitions.get(value);
      if (!def) continue;
      if (write) initialized.delete(value);
      if (functions.has(kind(def.init))) continue;
      initialized.delete(value);
      definitions.delete(value);
      expose(def.scope, def.init, write);
    }
  };
  H.finishBoundary({
    scopes,
    receivers,
    pending,
    clearCache: readCache.clear,
    invalidate,
  });
};
