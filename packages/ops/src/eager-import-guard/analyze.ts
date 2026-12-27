import * as posix from "node:path/posix";

import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  type Permission,
  isReviewedImport,
  permitGlobal,
  permitImport,
} from "./policy.ts";
import {
  type AstNode,
  type Binding,
  type Imported,
  type ParseProgram,
  type Scope,
  type SourceModule,
  SELF,
  child,
  childrenOf,
  isClassField,
  isErased,
  isFunction,
  isMember,
  keyText,
  lineOf,
  list,
  lookup,
  offsetOf,
  parseModule,
  parseProgram,
  storeTarget,
  text,
  unwrap,
} from "./syntax.ts";

type Use = "evaluated" | "called" | "escaped";

interface Site {
  readonly module: SourceModule;
  readonly scope: Scope;
  readonly use: Use;
  readonly top: boolean;
}

export interface Finding {
  readonly entry: string;
  readonly statement: number;
  readonly file: string;
  readonly line: number;
  readonly offset: number;
  readonly reason: string;
  readonly via: ReadonlyArray<string>;
}

interface Chain {
  readonly root: AstNode;
  readonly path: ReadonlyArray<string>;
}

type Target =
  | { readonly kind: "value"; readonly permission: Permission }
  | { readonly kind: "external"; readonly permission: Permission }
  | { readonly kind: "binding"; readonly binding: Binding }
  | {
      readonly kind: "relative";
      readonly module: SourceModule;
      readonly path: ReadonlyArray<string>;
    }
  | { readonly kind: "expression" };

const grant = (target: Target): Permission =>
  target.kind === "value" || target.kind === "external"
    ? target.permission
    : "allow";

const isRelative = Str.startsWith(".");
const CALLS = /^(?:Call|OptionalCall|New|TaggedTemplate)Expression$/u;
const IMPLICIT = new Set(["then", "toJSON", "toString", "valueOf"]);
const COLLECTIONS = new Set(["Map", "Set", "WeakMap", "WeakSet"]);
const META = new Set(["dirname", "filename", "url"]);

const isSelf = (node: AstNode): boolean =>
  node.type === "ThisExpression" || node.type === "Super";

const chainOf = (node: AstNode): Chain => {
  const path: Array<string> = [];
  let root = unwrap(node);
  while (isMember(root)) {
    const object = child("object")(root);
    if (object === undefined) break;
    path.unshift(keyText("property")(root) ?? "*");
    root = unwrap(object);
  }
  return { root, path };
};

const encodeRefusalKey = Schema.encodeSync(
  Schema.fromJsonString(Schema.Unknown)
);

export const auditImports = ({
  sources,
  parseSource = parseProgram,
}: {
  readonly sources: ReadonlyMap<string, string>;
  readonly parseSource?: ParseProgram;
}): ReadonlyArray<Finding> => {
  const modules = new Map<string, SourceModule>();
  const refusals = new Map<string, Finding>();
  const refuse = (finding: Finding): void => {
    const { entry: from, statement: at, file, offset, reason } = finding;
    const key = encodeRefusalKey([from, at, file, offset, reason]);
    if (!refusals.has(key)) refusals.set(key, finding);
  };
  for (const [file, source] of sources) {
    const parsed = parseModule({ file, source, parseSource });
    if (Result.isSuccess(parsed)) modules.set(file, parsed.success);
    else
      refuse({
        entry: file,
        statement: 0,
        file,
        line: 0,
        offset: 0,
        reason: parsed.failure,
        via: [],
      });
  }
  if (sources.size === 0)
    refuse({
      entry: "",
      statement: 0,
      file: "",
      line: 0,
      offset: 0,
      reason: "no source files to check",
      via: [],
    });

  let entry = "";
  let statement = 0;
  const trail: Array<string> = [];
  const report = (site: Site, node: AstNode, what: string): void => {
    refuse({
      entry,
      statement,
      file: site.module.file,
      line: lineOf(node),
      offset: offsetOf(node),
      reason: `${what} during module evaluation`,
      via: [...trail],
    });
  };

  const resolveFile = (from: string, specifier: string) =>
    modules.get(posix.join(posix.dirname(from), specifier));

  const targetOfImport = (
    from: string,
    { specifier, path }: Imported,
    rest: ReadonlyArray<string>
  ): Target => {
    const full = [...path, ...rest];
    if (!isRelative(specifier))
      return {
        kind: "external",
        permission: permitImport({ specifier, path: full }),
      };
    const module = resolveFile(from, specifier);
    return module === undefined
      ? { kind: "value", permission: "refuse" }
      : resolveExport(module, full, new Set());
  };

  const resolveExport = (
    module: SourceModule,
    path: ReadonlyArray<string>,
    seen: Set<SourceModule>
  ): Target => {
    const [name, ...rest] = path;
    if (name === undefined || name === "*" || seen.has(module))
      return { kind: "relative", module, path };
    seen.add(module);
    const known = module.exports.get(name);
    if (known === undefined) {
      for (const specifier of module.stars) {
        const next = resolveFile(module.file, specifier);
        if (next === undefined) continue;
        const target = resolveExport(next, path, seen);
        if (target.kind !== "relative") return target;
      }
      return { kind: "relative", module, path };
    }
    if ("imported" in known)
      return targetOfImport(module.file, known.imported, rest);
    const scope = module.scopes.get(module.program);
    const binding =
      scope === undefined ? undefined : lookup(known.local)(scope);
    if (binding === undefined) return { kind: "value", permission: "refuse" };
    return binding.imported === undefined
      ? { kind: "binding", binding }
      : targetOfImport(module.file, binding.imported, rest);
  };

  const targetOf = ({ root, path }: Chain, site: Site): Target => {
    if (root.type === "MetaProperty")
      return {
        kind: "value",
        permission: META.has(path[0] ?? "") ? "allow" : "refuse",
      };
    if (isSelf(root)) {
      const owner = lookup(SELF)(site.scope);
      return owner === undefined
        ? { kind: "expression" }
        : { kind: "binding", binding: owner };
    }
    if (root.type !== "Identifier") return { kind: "expression" };
    const name = text("name")(root);
    const binding = lookup(name)(site.scope);
    if (binding === undefined)
      return { kind: "value", permission: permitGlobal([name, ...path]) };
    return binding.imported === undefined
      ? { kind: "binding", binding }
      : targetOfImport(site.module.file, binding.imported, path);
  };

  const owners = new Map<Scope, SourceModule>();
  for (const module of modules.values())
    for (const scope of module.scopes.values()) owners.set(scope, module);

  const invoked = new Map<Binding, Use>();
  const invokeBinding = (binding: Binding, site: Site, node: AstNode): void => {
    const known = invoked.get(binding);
    if (known === "escaped" || known === site.use) return;
    invoked.set(binding, site.use);
    trail.push(`${site.module.file}:${String(lineOf(node))}`);
    for (const value of binding.values) {
      const module = owners.get(value.scope) ?? site.module;
      visit(value.node, {
        module,
        scope: value.scope,
        use: site.use,
        top: false,
      });
    }
    trail.pop();
  };

  const invokedModules = new Set<SourceModule>();
  const invokeModule = (
    module: SourceModule,
    path: ReadonlyArray<string>,
    site: Site,
    node: AstNode
  ): void => {
    if (path.length > 0 && path[0] !== "*") {
      report(site, node, `calls the unresolved export ${Arr.join(path, ".")}`);
      return;
    }
    if (invokedModules.has(module)) return;
    invokedModules.add(module);
    for (const name of module.exports.keys())
      follow(resolveExport(module, [name], new Set()), site, node, name);
    for (const specifier of module.stars) {
      const next = resolveFile(module.file, specifier);
      if (next === undefined)
        report(site, node, `reaches the unchecked module ${specifier}`);
      else invokeModule(next, [], site, node);
    }
  };

  const follow = (
    target: Target,
    site: Site,
    node: AstNode,
    label: string
  ): void => {
    const permission = grant(target);
    if (
      permission === "refuse" &&
      (target.kind === "value" || site.use !== "evaluated")
    )
      report(site, node, `uses ${label}`);
    if (site.use === "evaluated") return;
    if (permission === "run")
      report(site, node, `runs an effect through ${label}`);
    if (target.kind === "binding") invokeBinding(target.binding, site, node);
    if (target.kind === "relative")
      invokeModule(target.module, target.path, site, node);
  };

  const labelOf = ({ root, path }: Chain): string =>
    Arr.join(
      [
        root.type === "MetaProperty"
          ? "import.meta"
          : text("name")(root) || root.type,
        ...path,
      ],
      "."
    );

  const visitReference = (node: AstNode, site: Site): void => {
    const chain = chainOf(node);
    if (chain.path.includes("constructor"))
      report(site, node, `reads ${labelOf(chain)}`);
    follow(targetOf(chain, site), site, node, labelOf(chain));
    for (
      let part = unwrap(node);
      isMember(part);
      part = unwrap(child("object")(part) ?? part)
    ) {
      const property = child("property")(part);
      if (part["computed"] === true && property !== undefined)
        visit(property, { ...site, use: "evaluated" });
      if (child("object")(part) === undefined) break;
    }
    if (
      !/^(?:Identifier|MetaProperty)$/u.test(chain.root.type) &&
      !isSelf(chain.root)
    )
      visit(chain.root, site);
  };

  const permissionOf = (callee: AstNode, site: Site): Permission => {
    const plain = unwrap(callee);
    if (CALLS.test(plain.type)) {
      const inner = permissionOf(child("callee")(plain) ?? plain, site);
      return inner === "defer" || inner === "wrap" ? inner : "allow";
    }
    return grant(targetOf(chainOf(plain), site));
  };

  const isMemo = (args: ReadonlyArray<AstNode>, site: Site): boolean => {
    const [only, ...more] = args;
    const call = only === undefined ? undefined : unwrap(only);
    if (call?.type !== "CallExpression" || more.length > 0) return false;
    const callee = child("callee")(call);
    if (callee === undefined) return false;
    const chain = chainOf(callee);
    const name = chain.path.at(-1) ?? "";
    const binding = lookup(text("name")(chain.root))(site.scope);
    return (
      (name === "cached" || binding?.imported?.path.at(-1) === "cached") &&
      permissionOf(callee, site) === "defer"
    );
  };

  const isStore = (callee: AstNode, site: Site): boolean => {
    const stored = storeTarget(callee);
    const values =
      stored === undefined ? [] : (lookup(stored)(site.scope)?.values ?? []);
    const [first] = values;
    const made = first === undefined ? undefined : child("init")(first.node);
    const maker = made === undefined ? undefined : unwrap(made);
    if (first === undefined || maker?.type !== "NewExpression") return false;
    const name = text("name")(child("callee")(maker));
    return COLLECTIONS.has(name) && lookup(name)(first.scope) === undefined;
  };

  const visitCall = (node: AstNode, site: Site): void => {
    const callee = child("callee")(node) ?? child("tag")(node);
    if (callee === undefined) return;
    const args = [
      ...list("arguments")(node),
      ...Arr.filter([child("quasi")(node)], (part) => part !== undefined),
    ];
    const permission = permissionOf(callee, site);
    const memo = permission === "run" && isMemo(args, site);
    const called = site.use === "evaluated" ? "called" : "escaped";
    const store = isStore(callee, site);
    visit(callee, { ...site, use: memo || store ? "evaluated" : called });
    const kept = permission === "wrap" || store ? site.use : "escaped";
    const argUse = permission === "defer" || memo ? "evaluated" : kept;
    for (const arg of args) visit(arg, { ...site, use: argUse });
  };

  const visitTarget = (node: AstNode, site: Site): void => {
    const plain = unwrap(node);
    if (plain.type === "Identifier") return;
    if (!isMember(plain)) {
      visitPattern(plain, site);
      return;
    }
    const chain = chainOf(plain);
    if (/^(?:value|external)$/u.test(targetOf(chain, site).kind))
      report(site, node, `writes ${labelOf(chain)}`);
    visitReference(plain, site);
  };

  const visitPattern = (node: AstNode, site: Site): void => {
    const plain = unwrap(node);
    if (plain.type === "Identifier") return;
    if (isMember(plain)) {
      visitTarget(plain, site);
      return;
    }
    const parameter = child("parameter")(plain);
    if (parameter !== undefined) {
      visitPattern(parameter, { ...site, use: "escaped" });
      return;
    }
    const right = child("right")(plain);
    if (plain.type === "AssignmentPattern" && right !== undefined)
      visit(right, site);
    const key = child("key")(plain);
    if (plain["computed"] === true && key !== undefined) visit(key, site);
    for (const part of [
      ...list("elements")(plain),
      ...list("properties")(plain),
      child("left")(plain),
      child("argument")(plain),
      plain.type === "ObjectProperty" ? child("value")(plain) : undefined,
    ])
      if (part !== undefined) visitPattern(part, site);
  };

  const visitFunction = (node: AstNode, site: Site): void => {
    const key = child("key")(node);
    if (node["computed"] === true && key !== undefined) visit(key, site);
    const use = isImplicit(node) ? "escaped" : site.use;
    if (use === "evaluated") return;
    const scope = site.module.scopes.get(node) ?? site.scope;
    const inner: Site = {
      ...site,
      scope,
      use: use === "escaped" ? use : "evaluated",
      top: false,
    };
    for (const param of list("params")(node)) visitPattern(param, inner);
    const body = child("body")(node);
    if (body !== undefined) visit(body, inner);
  };

  const isImplicit = (node: AstNode): boolean => {
    if (node["kind"] === "get" || node["kind"] === "set") return true;
    if (child("key")(node) === undefined) return false;
    const name = keyText("key")(node);
    return name === undefined || IMPLICIT.has(name);
  };

  const visitProperty = (node: AstNode, site: Site): void => {
    const scope = site.module.scopes.get(node) ?? site.scope;
    const key = child("key")(node);
    if (node["computed"] === true && key !== undefined) visit(key, site);
    const value = child("value")(node);
    if (value === undefined) return;
    const instance = node.type !== "ObjectProperty" && node["static"] !== true;
    const use = isImplicit(node) ? "escaped" : site.use;
    if (instance && use === "evaluated") return;
    visit(value, {
      ...site,
      scope,
      use,
      top: site.top && !instance,
    });
  };

  const visit = (node: AstNode, outer: Site): void => {
    if (isErased(node)) return;
    const scope = outer.module.scopes.get(node) ?? outer.scope;
    const site = { ...outer, scope };
    if (isFunction(node)) visitFunction(node, outer);
    else if (CALLS.test(node.type)) visitCall(node, site);
    else if (
      node.type === "Identifier" ||
      node.type === "MetaProperty" ||
      isSelf(node) ||
      isMember(node)
    )
      visitReference(node, site);
    else if (node.type === "ObjectProperty" || isClassField(node))
      visitProperty(node, outer);
    else if (node.type === "VariableDeclarator") {
      const id = child("id")(node);
      const init = child("init")(node);
      if (id !== undefined) visitPattern(id, site);
      if (init !== undefined) visit(init, site);
    } else if (node.type === "ImportExpression")
      report(site, node, "imports a module dynamically");
    else if (
      node.type === "TSImportEqualsDeclaration" ||
      node.type === "TSExportAssignment"
    )
      report(site, node, "loads a CommonJS module");
    else if (/^(?:Import|ExportAll)/u.test(node.type)) return;
    else if (node.type === "ExportNamedDeclaration") {
      const declaration = child("declaration")(node);
      if (declaration !== undefined) visit(declaration, site);
    } else visitOther(node, site);
  };

  const visitOther = (node: AstNode, site: Site): void => {
    const waits =
      node.type === "AwaitExpression" ||
      node["await"] === true ||
      node["kind"] === "await using";
    if (waits && site.top) report(site, node, "awaits");
    if (/^(?:Labeled|Break|Continue)/u.test(node.type)) {
      const body = child("body")(node);
      if (body !== undefined) visit(body, site);
      return;
    }
    const operand = child("argument")(node);
    if (node.type === "ThrowStatement" && operand !== undefined) {
      visit(operand, { ...site, use: "escaped" });
      return;
    }
    if (
      node.type === "UnaryExpression" &&
      node["operator"] === "typeof" &&
      operand?.type === "Identifier"
    )
      return;
    if (
      operand !== undefined &&
      (node.type === "UpdateExpression" || node["operator"] === "delete")
    ) {
      visitTarget(operand, site);
      return;
    }
    const left = child("left")(node);
    if (
      left !== undefined &&
      /^(?:Assignment|ForIn|ForOf)/u.test(node.type) &&
      left.type !== "VariableDeclaration"
    ) {
      visitTarget(left, site);
      const use = unwrap(left).type === "Identifier" ? site.use : "escaped";
      for (const part of childrenOf(node))
        if (part !== left) visit(part, { ...site, use });
      return;
    }
    const id = child("id")(node);
    const param = child("param")(node);
    if (param !== undefined) visitPattern(param, site);
    for (const part of childrenOf(node))
      if (part !== id && part !== param) visit(part, site);
  };

  for (const module of modules.values()) {
    const scope = module.scopes.get(module.program);
    if (scope === undefined) continue;
    const site: Site = { module, scope, use: "evaluated", top: true };
    entry = module.file;
    statement = 0;
    for (const node of module.unreviewed)
      refuse({
        entry,
        statement,
        file: module.file,
        line: lineOf(node),
        offset: offsetOf(node),
        reason: `contains the unreviewed syntax ${node.type}`,
        via: [],
      });
    for (const { node, specifier, bare } of module.imports) {
      if (bare) report(site, node, `imports ${specifier} for its side effects`);
      if (
        isRelative(specifier)
          ? resolveFile(module.file, specifier) === undefined
          : !isReviewedImport(specifier)
      )
        report(site, node, `loads the unreviewed module ${specifier}`);
    }
    for (const node of list("body")(module.program)) {
      statement = offsetOf(node);
      invoked.clear();
      invokedModules.clear();
      visit(node, site);
    }
  }
  return Arr.sort(
    refusals.values(),
    Order.combine(
      Order.mapInput(Order.String, (finding: Finding) => finding.file),
      Order.mapInput(Order.Number, (finding: Finding) => finding.offset)
    )
  );
};
