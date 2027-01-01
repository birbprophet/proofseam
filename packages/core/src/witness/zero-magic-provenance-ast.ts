import * as A from "effect/Array";
import * as Str from "effect/String";
import type { Node as RustNode } from "web-tree-sitter";

import { rustPathSegments, unrawRust } from "./zero-magic-provenance-types.ts";

export type Path = ReadonlyArray<string>;

export interface ModuleScope {
  readonly id: string;
  readonly parent: ModuleScope | undefined;
  readonly declared: Map<string, { readonly alias: boolean; path?: Path }>;
  readonly imports: Map<string, Path | undefined>;
  readonly globs: Array<Path | undefined>;
  readonly children: Map<string, ModuleScope>;
  readonly files: Set<string>;
  readonly macros: Array<Path | undefined>;
  readonly outer: ModuleScope | undefined;
  readonly module: ModuleScope | undefined;
}

export interface GlobTask {
  readonly scope: ModuleScope;
  readonly path: Path;
  readonly hops: number;
}

export interface Supplier {
  readonly scope: ModuleScope;
  readonly hops: number;
}

export interface TraitRef {
  readonly scope: ModuleScope;
  readonly path: Path | undefined;
}

export type Generics = ReadonlyMap<string, ReadonlyArray<TraitRef>>;

export interface Env {
  readonly self: Path | undefined;
  readonly generics: Generics;
}

export interface Context extends Env {
  readonly scope: ModuleScope;
  readonly origins: Map<string, Origin>;
  readonly frames: Map<string, number | undefined>;
}

export interface MemberSource {
  readonly scope: ModuleScope;
  readonly path: Path | undefined;
  readonly names: ReadonlySet<string>;
  readonly traits: ReadonlyArray<TraitRef>;
}

export type Origin =
  | { readonly kind: "module"; readonly scope: ModuleScope }
  | {
      readonly kind: "local";
      readonly scope: ModuleScope;
      readonly name: string;
    }
  | { readonly kind: "generic"; readonly traits: ReadonlyArray<TraitRef> }
  | { readonly kind: "member" }
  | {
      readonly kind: "path";
      readonly path: Path;
      readonly globbed?: number | undefined;
    }
  | { readonly kind: "unknown"; readonly named?: boolean }
  | { readonly kind: "exhausted" }
  | { readonly kind: "absent" };

const UNKNOWN: Origin = { kind: "unknown" };
const NAMED_UNKNOWN: Origin = { kind: "unknown", named: true };
const ABSENT: Origin = { kind: "absent" };
const EXHAUSTED: Origin = { kind: "exhausted" };
const NO_ENV: Env = { self: undefined, generics: new Map() };
const GLOB_PROBE = "<glob>";
const MAX_HOPS = 32;
const MAX_STEPS = 20_000;
const MAX_FILE_STEPS = 2_000_000;

export const RUST_STANDARD = new Set([
  "alloc",
  "core",
  "f32",
  "f64",
  "i128",
  "i16",
  "i32",
  "i64",
  "i8",
  "isize",
  "std",
  "u128",
  "u16",
  "u32",
  "u64",
  "u8",
  "usize",
]);

const RUST_PRELUDE = new Set([
  "Box",
  "Clone",
  "Default",
  "Err",
  "From",
  "Into",
  "Iterator",
  "None",
  "Ok",
  "Option",
  "Result",
  "Some",
  "String",
  "ToString",
  "TryFrom",
  "TryInto",
  "Vec",
  "_",
]);

const RUST_TYPE_ONLY_GENERICS = new Set([
  "Box",
  "Option",
  "Result",
  "Vec",
]);

export const INERT_ITEM_MACROS = new Set([
  "declare_id",
  "entrypoint",
  "security_txt",
]);

const RUST_DECLARED = new Set([
  "const_item",
  "enum_item",
  "function_item",
  "static_item",
  "struct_item",
  "trait_item",
  "type_item",
  "union_item",
]);

const isScreaming = (name: string): boolean =>
  /^[A-Z][A-Z0-9_]*$/u.test(name);
export const isUpper = (name: string): boolean => /^[A-Z]/u.test(name);

export const isNamedUnknown = (origin: Origin): boolean =>
  origin.kind === "unknown" && origin.named === true;

const isLocalType = (origin: Origin): boolean =>
  origin.kind === "local" || origin.kind === "generic";

const isKnown = (origin: Origin): boolean =>
  origin.kind !== "path" &&
  origin.kind !== "unknown" &&
  origin.kind !== "exhausted" &&
  origin.kind !== "absent";

const settleNamed = (origin: Origin): Origin =>
  origin.kind === "absent" || origin.kind === "unknown"
    ? NAMED_UNKNOWN
    : origin;

const settle = (origin: Origin): Origin =>
  origin.kind === "absent" ? UNKNOWN : origin;

const stripTsExtension = (module: string): string =>
  Str.replace(/(?:\/index)?\.[cm]?[jt]sx?$/u, "")(module);

export const itemMacros = (
  items: ReadonlyArray<RustNode>
): ReadonlyArray<Path | undefined> =>
  A.flatMap(items, (item) => {
    const call =
      item.type === "expression_statement" ? item.namedChildren[0] : item;
    return call?.type === "macro_invocation"
      ? [rustPathSegments(call.childForFieldName("macro"))]
      : [];
  });

export const nameOf = (node: RustNode): string | undefined => {
  const name = node.childForFieldName("name")?.text;
  return name === undefined ? undefined : unrawRust(name);
};

const childrenOf = (node: RustNode | null): ReadonlyArray<RustNode> =>
  node === null ? [] : node.namedChildren;

const memberNames = (node: RustNode): ReadonlySet<string> =>
  new Set(
    A.flatMap(childrenOf(node.childForFieldName("body")), (item) => {
      const name = nameOf(item);
      return name === undefined ? [] : [name];
    })
  );

const traitRefs = (
  node: RustNode | null,
  scope: ModuleScope
): ReadonlyArray<TraitRef> =>
  A.flatMap(childrenOf(node), (bound) =>
    bound.type === "lifetime" ? [] : [{ scope, path: rustPathSegments(bound) }]
  );

const addImport = (
  bound: Set<string>,
  scope: ModuleScope,
  name: string,
  path: Path | undefined
): void => {
  bound.add(name);
  const prev = scope.imports.get(name);
  const same =
    !scope.imports.has(name) ||
    (prev !== undefined &&
      path !== undefined &&
      A.join(prev, "::") === A.join(path, "::"));
  scope.imports.set(name, same ? path : undefined);
};

const addUse = (
  bound: Set<string>,
  node: RustNode,
  prefix: Path,
  scope: ModuleScope
): void => {
  if (node.type === "use_list") {
    for (const child of node.namedChildren) addUse(bound, child, prefix, scope);
    return;
  }
  if (node.type === "scoped_use_list") {
    const path = node.childForFieldName("path");
    const list = node.childForFieldName("list");
    const segments = path === null ? [] : (rustPathSegments(path) ?? []);
    if (list !== null) addUse(bound, list, [...prefix, ...segments], scope);
    return;
  }
  if (node.type === "use_wildcard") {
    const inner = node.namedChildren[0];
    const segments = inner === undefined ? [] : rustPathSegments(inner);
    scope.globs.push(
      segments === undefined ? undefined : [...prefix, ...segments]
    );
    return;
  }
  const aliased = node.type === "use_as_clause";
  const target = aliased ? node.childForFieldName("path") : node;
  const segments = rustPathSegments(target);
  if (segments === undefined) return;
  const full =
    segments.length === 1 && segments[0] === "self"
      ? prefix
      : [...prefix, ...segments];
  const alias = aliased ? node.childForFieldName("alias")?.text : undefined;
  const name = alias === undefined ? full.at(-1) : unrawRust(alias);
  if (name !== undefined && name !== "_") addImport(bound, scope, name, full);
};

export const provOps = {
  resolveSpecifier: (file: string, specifier: string): string | undefined => {
    const relative = Str.startsWith(".")(specifier);
    const parts = Str.split("/")(specifier);
    if (!relative)
      return A.some(parts, (part) => part === "." || part === "..")
        ? undefined
        : specifier;
    const out = Str.split("/")(file).slice(0, -1);
    for (const part of parts) {
      if (part === "" || part === ".") continue;
      if (part !== "..") out.push(part);
      else if (out.pop() === undefined) return undefined;
    }
    return A.join(out, "/");
  },
  append: <T>(index: Map<string, Array<T>>, name: string, item: T): void => {
    const items = index.get(name);
    if (items === undefined) index.set(name, [item]);
    else items.push(item);
  },
  makeScope: (
    id: string,
    moduleOf: (scope: ModuleScope) => ModuleScope,
    parent?: ModuleScope,
    outer?: ModuleScope
  ): ModuleScope => ({
    id,
    parent,
    declared: new Map(),
    imports: new Map(),
    globs: [],
    children: new Map(),
    files: new Set(),
    macros: [],
    outer,
    module: outer === undefined ? undefined : moduleOf(outer),
  }),
  binds: (scope: ModuleScope, name: string): boolean =>
    scope.imports.has(name) ||
    scope.children.has(name) ||
    scope.files.has(name) ||
    scope.declared.has(name),
  traitRefs,
  makeContext: (scope: ModuleScope, env: Env): Context => ({
    ...env,
    scope,
    origins: new Map(),
    frames: new Map(),
  }),
  visitNodeRest: (input: {
    readonly node: RustNode;
    readonly scope: ModuleScope;
    readonly isMember: boolean;
    readonly name: string | undefined;
    readonly body: RustNode | null;
    readonly bound: Set<string>;
    readonly localMacros: Set<string>;
    readonly constGenerics: Set<string>;
    readonly members: Array<MemberSource>;
    readonly visitAll: (
      nodes: ReadonlyArray<RustNode>,
      scope: ModuleScope,
      isMember: boolean
    ) => void;
  }): void => {
    const {
      body,
      bound,
      constGenerics,
      isMember,
      localMacros,
      members,
      name,
      node,
      scope,
      visitAll,
    } = input;
    if (node.type === "use_declaration") {
      const arg = node.childForFieldName("argument");
      if (arg !== null) addUse(bound, arg, [], scope);
      return;
    }
    if (node.type === "extern_crate_declaration") {
      const alias = node.childForFieldName("alias")?.text;
      const crate = name ?? "self";
      addImport(bound, scope, alias === undefined ? crate : unrawRust(alias), [
        "::",
        crate,
      ]);
      return;
    }
    if (node.type === "macro_definition") {
      localMacros.add(name ?? "");
      return;
    }
    if (node.type === "foreign_mod_item") {
      for (const item of memberNames(node))
        addImport(bound, scope, item, ["::", "extern", item]);
      return;
    }
    const hasConstParameter = A.some(
      childrenOf(node.childForFieldName("type_parameters")),
      (param) => param.type === "const_parameter"
    );
    if (hasConstParameter && name !== undefined) constGenerics.add(name);
    if (!isMember && name !== undefined && RUST_DECLARED.has(node.type)) {
      const alias =
        node.type === "type_item"
          ? rustPathSegments(node.childForFieldName("type"))
          : undefined;
      if (scope.declared.get(name)?.alias !== true)
        scope.declared.set(name, {
          alias: node.type === "type_item",
          ...(alias === undefined ? {} : { path: alias }),
        });
    }
    if (node.type === "impl_item") {
      const trait = node.childForFieldName("trait");
      members.push({
        scope,
        path: rustPathSegments(node.childForFieldName("type")),
        names: memberNames(node),
        traits:
          trait === null ? [] : [{ scope, path: rustPathSegments(trait) }],
      });
      visitAll(childrenOf(body), scope, true);
      return;
    }
    if (node.type === "trait_item" && name !== undefined) {
      members.push({
        scope,
        path: [name],
        names: memberNames(node),
        traits: traitRefs(node.childForFieldName("bounds"), scope),
      });
      visitAll(childrenOf(body), scope, true);
      return;
    }
    if (node.type === "enum_item" && name !== undefined)
      members.push({
        scope,
        path: [name],
        names: memberNames(node),
        traits: [],
      });
    visitAll(node.namedChildren, scope, false);
  },
  enterNonBlock: (
    node: RustNode,
    current: Context,
    contexts: Array<Context>,
    genericsWithin: (
      node: RustNode,
      scope: ModuleScope,
      outer: Generics
    ) => Generics
  ): void => {
    const { scope } = current;
    const name = nameOf(node) ?? "";
    if (node.type === "mod_item") {
      contexts.push(
        provOps.makeContext(scope.children.get(name) ?? scope, NO_ENV)
      );
      return;
    }
    const owner =
      node.type === "impl_item"
        ? rustPathSegments(node.childForFieldName("type"))
        : [name];
    const ownsSelf =
      node.type !== "function_item" &&
      node.type !== "function_signature_item";
    contexts.push(
      provOps.makeContext(scope, {
        self: ownsSelf ? owner : current.self,
        generics: genericsWithin(node, scope, current.generics),
      })
    );
  },
  fillGenerics: (
    out: Map<string, ReadonlyArray<TraitRef>>,
    node: RustNode,
    scope: ModuleScope
  ): Generics => {
    for (const param of childrenOf(node.childForFieldName("type_parameters"))) {
      const name = nameOf(param);
      if (name !== undefined && param.type !== "lifetime_parameter")
        out.set(name, traitRefs(param.childForFieldName("bounds"), scope));
    }
    for (const clause of node.namedChildren) {
      if (clause.type !== "where_clause") continue;
      for (const predicate of clause.namedChildren) {
        const name = predicate.childForFieldName("left")?.text ?? "";
        const known = out.get(name);
        if (known !== undefined)
          out.set(name, [
            ...known,
            ...traitRefs(predicate.childForFieldName("bounds"), scope),
          ]);
      }
    }
    return out;
  },
  matchesTrustedTs: (
    resolved: string,
    entries: ReadonlyArray<string>,
    hasPrefix: (s: ReadonlyArray<string>, p: ReadonlyArray<string>) => boolean
  ): boolean => {
    const target = Str.split("/")(stripTsExtension(resolved));
    return A.some(
      entries,
      (entry) =>
        hasPrefix(Str.split("/")(resolved), Str.split("/")(entry)) ||
        hasPrefix(target, Str.split("/")(stripTsExtension(entry)))
    );
  },
  stepNonCrate: (
    scope: ModuleScope,
    head: string,
    rest: Path,
    next: number,
    tasks: Array<GlobTask>,
    moduleOf: (s: ModuleScope) => ModuleScope
  ): boolean => {
    if (head === "self" || head === "super") {
      const owner = moduleOf(scope);
      const target = head === "self" ? owner : owner.parent;
      if (target !== undefined)
        tasks.push({ scope: target, path: rest, hops: next });
      return true;
    }
    const target = scope.imports.get(head);
    const child = scope.children.get(head);
    if (target !== undefined && target[0] !== head) {
      tasks.push({ scope, path: [...target, ...rest], hops: next });
      return true;
    }
    if (child !== undefined) {
      tasks.push({
        scope: child,
        path: [...(target ?? [head]).slice(1), ...rest],
        hops: next,
      });
      return true;
    }
    return false;
  },
  walkSpecial: (input: {
    readonly scope: ModuleScope;
    readonly head: string;
    readonly rest: Path;
    readonly path: Path;
    readonly env: Env | undefined;
    readonly seen: ReadonlySet<string>;
    readonly moduleOf: (s: ModuleScope) => ModuleScope;
    readonly walk: (
      s: ModuleScope,
      p: Path,
      e: Env | undefined,
      v: ReadonlySet<string>
    ) => Origin;
    readonly extend: (
      o: Origin,
      r: Path,
      v: ReadonlySet<string>
    ) => Origin;
  }): Origin | undefined => {
    const { env, extend, head, moduleOf, path, rest, scope, seen, walk } =
      input;
    if (head === "crate") return { kind: "path", path };
    if (head === "self")
      return settle(walk(moduleOf(scope), rest, undefined, seen));
    if (head === "super") {
      const { parent } = moduleOf(scope);
      return parent === undefined
        ? { kind: "path", path }
        : settle(walk(parent, rest, undefined, seen));
    }
    if (head === "Self") {
      const self = env?.self;
      return self === undefined || self[0] === "Self"
        ? UNKNOWN
        : extend(
            walk(
              scope,
              self,
              { ...NO_ENV, generics: env?.generics ?? NO_ENV.generics },
              seen
            ),
            rest,
            seen
          );
    }
    const traits = env?.generics.get(head);
    if (traits !== undefined)
      return extend({ kind: "generic", traits }, rest, seen);
    return undefined;
  },
  walkDeclared: (
    scope: ModuleScope,
    head: string,
    rest: Path,
    seen: ReadonlySet<string>,
    walk: (
      s: ModuleScope,
      p: Path,
      e: Env | undefined,
      v: ReadonlySet<string>
    ) => Origin,
    extend: (o: Origin, r: Path, v: ReadonlySet<string>) => Origin
  ): Origin | undefined => {
    const item = scope.declared.get(head);
    if (item === undefined) return undefined;
    return item.alias && rest.length > 0
      ? extend(
          item.path === undefined
            ? UNKNOWN
            : walk(scope, item.path, NO_ENV, seen),
          rest,
          seen
        )
      : extend({ kind: "local", scope, name: head }, rest, seen);
  },
  isImportedIn: (
    start: ModuleScope,
    name: string,
    isSpent: () => boolean
  ): boolean => {
    let scope: ModuleScope | undefined = start;
    while (scope !== undefined && !scope.imports.has(name)) {
      if (isSpent()) return true;
      scope = scope.outer;
    }
    return scope !== undefined;
  },
  isBareOrigin: (
    path: Path,
    origin: Origin,
    isImported: (name: string) => boolean
  ): boolean =>
    path.length === 1 &&
    origin.kind === "path" &&
    origin.globbed === undefined &&
    origin.path.length === 1 &&
    origin.path[0] === path[0] &&
    !isImported(path[0] ?? ""),
  traitHas: (
    traits: ReadonlyArray<TraitRef>,
    member: string,
    seen: ReadonlySet<string>,
    isSpent: () => boolean,
    walk: (
      s: ModuleScope,
      p: Path,
      e: Env | undefined,
      v: ReadonlySet<string>
    ) => Origin,
    hasMember: (
      s: ModuleScope,
      n: string,
      m: string,
      v: ReadonlySet<string>
    ) => boolean
  ): boolean =>
    A.some(traits, (ref) => {
      if (isSpent()) return true;
      if (ref.path === undefined) return false;
      const origin = walk(ref.scope, ref.path, NO_ENV, seen);
      return (
        origin.kind === "local" &&
        hasMember(origin.scope, origin.name, member, seen)
      );
    }),
  extendPath: (
    origin: Extract<Origin, { readonly kind: "path" }>,
    rest: Path
  ): Origin => ({
    kind: "path",
    path: [...origin.path, ...rest],
    globbed:
      origin.globbed === undefined ? undefined : origin.globbed + rest.length,
  }),
  UNKNOWN,
  NAMED_UNKNOWN,
  ABSENT,
  EXHAUSTED,
  NO_ENV,
  GLOB_PROBE,
  MAX_HOPS,
  MAX_STEPS,
  MAX_FILE_STEPS,
  RUST_PRELUDE,
  RUST_TYPE_ONLY_GENERICS,
  isScreaming,
  isLocalType,
  isKnown,
  settle,
  settleNamed,
};
