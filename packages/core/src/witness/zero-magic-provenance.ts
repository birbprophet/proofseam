import * as A from "effect/Array";
import * as Str from "effect/String";
import type { Node as RustNode } from "web-tree-sitter";

import type * as C from "../contract/index.ts";

export type BindingKind = "trivial" | "magic" | "shadowed-config" | "dynamic";
export type Provenance = "unset" | "unverified" | "input" | "verified";

export type LoaderRole = "loader" | "factory" | "namespace" | "derived";

export interface Binding {
  readonly kind: BindingKind;
  readonly prov: Provenance;
  readonly path?: ReadonlyArray<string> | undefined;
  readonly external?: boolean | undefined;
  readonly item?: boolean | undefined;
  readonly role?: LoaderRole | undefined;
}

const RANK: Readonly<Record<Provenance, number>> = {
  unset: 0,
  unverified: 1,
  input: 2,
  verified: 3,
};

export const meetProvenance = (xs: ReadonlyArray<Provenance>): Provenance =>
  A.reduce(xs, "verified" as Provenance, (a, b) =>
    RANK[a] <= RANK[b] ? a : b
  );

export const meetAll = (xs: ReadonlyArray<Provenance>): Provenance =>
  meetProvenance(["input", ...xs]);

const sameBinding = (a: Binding | undefined, b: Binding): boolean =>
  a !== undefined &&
  a.kind === b.kind &&
  a.prov === b.prov &&
  a.external === b.external &&
  a.role === b.role;

export class ScopeStack {
  private readonly frames: Array<Map<string, Binding>> = [
    new Map<string, Binding>(),
  ];

  push(): void {
    this.frames.push(new Map());
  }

  pop(): void {
    if (this.frames.length > 1) this.frames.pop();
  }

  set(name: string, binding: Binding): boolean {
    const top = this.frames[this.frames.length - 1];
    if (top === undefined || sameBinding(top.get(name), binding)) return false;
    top.set(name, binding);
    return true;
  }

  assign(name: string, binding: Binding): void {
    for (let i = this.frames.length - 1; i >= 0; i -= 1) {
      const prev = this.frames[i]?.get(name);
      if (prev !== undefined) {
        this.frames[i]?.set(name, {
          kind: binding.kind,
          prov:
            prev.prov === "unset"
              ? binding.prov
              : meetProvenance([prev.prov, binding.prov]),
        });
        return;
      }
    }
    this.set(name, binding);
  }

  depth(): number {
    return this.frames.length;
  }

  frameOf(name: string): number {
    let found = -1;
    for (const [i, frame] of this.frames.entries())
      if (frame.has(name)) found = i;
    return found;
  }

  get(name: string): Binding | undefined {
    for (let i = this.frames.length - 1; i >= 0; i -= 1) {
      const found = this.frames[i]?.get(name);
      if (found !== undefined) return found;
    }
    return undefined;
  }

  kind(name: string): BindingKind | undefined {
    return this.get(name)?.kind;
  }
}

export const isTrustedRoot = (input: {
  readonly name: string;
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
}): boolean =>
  input.policy.governedConfigRoots.has(input.name) ||
  input.policy.liveStateRoots.has(input.name);

const hasPrefix = (
  segments: ReadonlyArray<string>,
  prefix: ReadonlyArray<string>
): boolean =>
  prefix.length > 0 &&
  prefix.length <= segments.length &&
  A.every(prefix, (part, i) => segments[i] === part);

const trustedModules = (
  policy: C.ResolvedZeroMagicConstantPolicy
): ReadonlyArray<string> => [
  ...policy.governedConfigModules,
  ...policy.liveStateModules,
];

const stripTsExtension = (module: string): string =>
  Str.replace(/(?:\/index)?\.[cm]?[jt]sx?$/u, "")(module);

const resolveSpecifier = (
  file: string,
  specifier: string
): string | undefined => {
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
};

export const isTrustedTsModule = (input: {
  readonly file: string;
  readonly specifier: string;
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
}): boolean => {
  const { file, specifier, policy } = input;
  const resolved = resolveSpecifier(file, specifier);
  if (resolved === undefined) return false;
  const entries = Str.startsWith(".")(specifier)
    ? [...policy.governedConfigModules]
    : trustedModules(policy);
  const target = Str.split("/")(stripTsExtension(resolved));
  return A.some(
    entries,
    (entry) =>
      hasPrefix(Str.split("/")(resolved), Str.split("/")(entry)) ||
      hasPrefix(target, Str.split("/")(stripTsExtension(entry)))
  );
};

export const isLiveStateCall = (input: {
  readonly path: ReadonlyArray<string>;
  readonly minSegments?: number | undefined;
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
}): boolean =>
  A.some([...input.policy.liveStateCalls], (entry) => {
    const want = Str.split(".")(Str.replaceAll("::", ".")(entry));
    return (
      want.length >= (input.minSegments ?? 1) &&
      hasPrefix(input.path.slice(-want.length), want)
    );
  });

export const unrawRust = (name: string): string =>
  Str.replace(/^r#/u, "")(name);

export const rustPathSegments = (
  node: RustNode | null
): ReadonlyArray<string> | undefined => {
  if (node === null) return undefined;
  if (
    node.type === "scoped_identifier" ||
    node.type === "scoped_type_identifier"
  ) {
    const path = node.childForFieldName("path");
    const name = node.childForFieldName("name");
    const head = path === null ? ["::"] : rustPathSegments(path);
    return head === undefined || name === null
      ? undefined
      : [...head, unrawRust(name.text)];
  }
  if (
    node.type === "generic_type" ||
    node.type === "generic_type_with_turbofish"
  )
    return rustPathSegments(node.childForFieldName("type"));
  if (node.type === "generic_function")
    return rustPathSegments(node.childForFieldName("function"));
  if (node.type === "bracketed_type")
    return rustPathSegments(node.namedChildren[0] ?? null);
  return node.namedChildCount === 0 && node.type !== "metavariable"
    ? [unrawRust(node.text)]
    : undefined;
};

const RUST_STANDARD = new Set([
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

const RUST_TYPE_ONLY_GENERICS = new Set(["Box", "Option", "Result", "Vec"]);

const isScreaming = (name: string): boolean => /^[A-Z][A-Z0-9_]*$/u.test(name);
const isUpper = (name: string): boolean => /^[A-Z]/u.test(name);

export interface RustNames {
  readonly enter: (node: RustNode, depth: number) => void;
  readonly blockFrame: (name: string) => number | undefined;
  readonly leave: () => void;
  readonly resolve: (
    path: ReadonlyArray<string>
  ) => ReadonlyArray<string> | undefined;
  readonly isTrusted: (path: ReadonlyArray<string>) => boolean;
  readonly isTrustedCall: (path: ReadonlyArray<string>) => boolean;
  readonly isLocal: (path: ReadonlyArray<string>) => boolean;
  readonly isExternalValue: (path: ReadonlyArray<string>) => boolean;
  readonly isExternalConstArgument: (path: ReadonlyArray<string>) => boolean;
  readonly takesOnlyTypes: (path: ReadonlyArray<string>) => boolean;
  readonly isImported: (name: string) => boolean;
  readonly isReexported: (name: string) => boolean;
  readonly hasUntrustedGlob: () => boolean;
}

type Path = ReadonlyArray<string>;

interface ModuleScope {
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

interface GlobTask {
  readonly scope: ModuleScope;
  readonly path: Path;
  readonly hops: number;
}

interface Supplier {
  readonly scope: ModuleScope;
  readonly hops: number;
}

interface TraitRef {
  readonly scope: ModuleScope;
  readonly path: Path | undefined;
}

type Generics = ReadonlyMap<string, ReadonlyArray<TraitRef>>;

interface Env {
  readonly self: Path | undefined;
  readonly generics: Generics;
}

interface Context extends Env {
  readonly scope: ModuleScope;
  readonly origins: Map<string, Origin>;
  readonly frames: Map<string, number | undefined>;
}

interface MemberSource {
  readonly scope: ModuleScope;
  readonly path: Path | undefined;
  readonly names: ReadonlySet<string>;
  readonly traits: ReadonlyArray<TraitRef>;
}

type Origin =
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
const MIN_CERTAINTY = 2;
const GLOB_PROBE = "<glob>";
const MAX_HOPS = 32;
const MAX_STEPS = 20_000;
const MAX_FILE_STEPS = 2_000_000;

const isNamedUnknown = (origin: Origin): boolean =>
  origin.kind === "unknown" && origin.named === true;

const append = <T>(
  index: Map<string, Array<T>>,
  name: string,
  item: T
): void => {
  const items = index.get(name);
  if (items === undefined) index.set(name, [item]);
  else items.push(item);
};

const isLocalType = (origin: Origin): boolean =>
  origin.kind === "local" || origin.kind === "generic";

const makeScope = (
  id: string,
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
});

const moduleOf = (scope: ModuleScope): ModuleScope => scope.module ?? scope;

const binds = (scope: ModuleScope, name: string): boolean =>
  scope.imports.has(name) ||
  scope.children.has(name) ||
  scope.files.has(name) ||
  scope.declared.has(name);

const itemMacros = (
  items: ReadonlyArray<RustNode>
): ReadonlyArray<Path | undefined> =>
  A.flatMap(items, (item) => {
    const call =
      item.type === "expression_statement" ? item.namedChildren[0] : item;
    return call?.type === "macro_invocation"
      ? [rustPathSegments(call.childForFieldName("macro"))]
      : [];
  });

const INERT_ITEM_MACROS = new Set(["declare_id", "entrypoint", "security_txt"]);

const nameOf = (node: RustNode): string | undefined => {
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

const genericsWithin = (
  node: RustNode,
  scope: ModuleScope,
  outer: Generics
): Generics => {
  const out = new Map(outer);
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
};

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

export const collectRustNames = (input: {
  readonly root: RustNode;
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
}): RustNames => {
  const { root, policy } = input;
  const top = makeScope("");
  const members: Array<MemberSource> = [];
  const constGenerics = new Set<string>();
  const blocks = new Map<number, ModuleScope>();
  const bound = new Set<string>();
  const localMacros = new Set<string>();

  const addImport = (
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

  const addUse = (node: RustNode, prefix: Path, scope: ModuleScope): void => {
    if (node.type === "use_list") {
      for (const child of node.namedChildren) addUse(child, prefix, scope);
      return;
    }
    if (node.type === "scoped_use_list") {
      const path = node.childForFieldName("path");
      const list = node.childForFieldName("list");
      const segments = path === null ? [] : (rustPathSegments(path) ?? []);
      if (list !== null) addUse(list, [...prefix, ...segments], scope);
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
    if (name !== undefined && name !== "_") addImport(scope, name, full);
  };

  const visitAll = (
    nodes: ReadonlyArray<RustNode>,
    scope: ModuleScope,
    isMember: boolean
  ): void => {
    for (const node of nodes) visit(node, scope, isMember);
  };

  const visit = (
    node: RustNode,
    scope: ModuleScope,
    isMember: boolean
  ): void => {
    const name = nameOf(node);
    const body = node.childForFieldName("body");
    if (node.type === "use_declaration") {
      const arg = node.childForFieldName("argument");
      if (arg !== null) addUse(arg, [], scope);
      return;
    }
    if (node.type === "extern_crate_declaration") {
      const alias = node.childForFieldName("alias")?.text;
      const crate = name ?? "self";
      addImport(scope, alias === undefined ? crate : unrawRust(alias), [
        "::",
        crate,
      ]);
      return;
    }
    if (node.type === "macro_definition") {
      localMacros.add(name ?? "");
      return;
    }
    if (node.type === "block") {
      const inner = makeScope(
        `${scope.id}::{${String(node.id)}}`,
        undefined,
        scope
      );
      blocks.set(node.id, inner);
      visitAll(node.namedChildren, inner, false);
      return;
    }
    if (node.type === "foreign_mod_item") {
      for (const item of memberNames(node))
        addImport(scope, item, ["::", "extern", item]);
      return;
    }
    if (node.type === "mod_item" && name !== undefined) {
      bound.add(name);
      if (body === null) {
        scope.files.add(name);
        return;
      }
      const child =
        scope.children.get(name) ??
        makeScope(`${scope.id}::${name}`, moduleOf(scope));
      scope.children.set(name, child);
      child.macros.push(...itemMacros(body.namedChildren));
      visitAll(body.namedChildren, child, false);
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
  };
  top.macros.push(...itemMacros(root.namedChildren));
  visitAll(root.namedChildren, top, false);

  const hasPrefixIn = (path: Path, entries: ReadonlySet<string>): boolean => {
    let prefix = "";
    for (const part of path) {
      if (isSpent()) return false;
      prefix = prefix === "" ? part : `${prefix}::${part}`;
      if (entries.has(prefix)) return true;
    }
    return false;
  };
  const trustedPrefixes = new Set(trustedModules(policy));
  const isModuleTrusted = (path: Path): boolean =>
    hasPrefixIn(path, trustedPrefixes);

  const makeContext = (scope: ModuleScope, env: Env): Context => ({
    ...env,
    scope,
    origins: new Map(),
    frames: new Map(),
  });
  const root0 = makeContext(top, NO_ENV);
  const contexts: Array<Context> = [root0];
  const context = (): Context => contexts.at(-1) ?? root0;
  let budget = { steps: 0, spent: false };
  const startBudget = (): void => {
    budget = { steps: 0, spent: false };
  };

  let fileSteps = 0;
  const isFileSpent = (): boolean => fileSteps > MAX_FILE_STEPS;
  const charge = (): void => {
    budget.steps += 1;
    fileSteps += 1;
    budget.spent ||= budget.steps > MAX_STEPS || isFileSpent();
  };
  const isSpent = (): boolean => {
    charge();
    return budget.spent;
  };

  const traitHas = (
    traits: ReadonlyArray<TraitRef>,
    member: string,
    seen: ReadonlySet<string>
  ): boolean =>
    A.some(traits, (ref) => {
      if (isSpent()) return true;
      if (ref.path === undefined) return false;
      const origin = walk(ref.scope, ref.path, NO_ENV, seen);
      return (
        origin.kind === "local" &&
        hasMember(origin.scope, origin.name, member, seen)
      );
    });

  const hasMember = (
    scope: ModuleScope,
    name: string,
    member: string,
    seen: ReadonlySet<string>
  ): boolean => {
    const key = `member ${scope.id} ${name} ${member}`;
    if (seen.has(key)) return false;
    const next = new Set([...seen, key]);
    return A.some(members, (source) => {
      if (isSpent()) return true;
      if (!source.names.has(member) && source.traits.length === 0) return false;
      if (source.path === undefined) return false;
      const owner = walk(source.scope, source.path, NO_ENV, next);
      return (
        owner.kind === "local" &&
        owner.scope === scope &&
        owner.name === name &&
        (source.names.has(member) || traitHas(source.traits, member, next))
      );
    });
  };

  const extend = (
    origin: Origin,
    rest: Path,
    seen: ReadonlySet<string>
  ): Origin => {
    const member = rest[0];
    if (member === undefined) return origin;
    switch (origin.kind) {
      case "module":
        return walk(origin.scope, rest, undefined, seen);
      case "local":
        return hasMember(origin.scope, origin.name, member, seen)
          ? { kind: "member" }
          : UNKNOWN;
      case "generic":
        return traitHas(origin.traits, member, seen)
          ? { kind: "member" }
          : UNKNOWN;
      case "path":
        return {
          kind: "path",
          path: [...origin.path, ...rest],
          globbed:
            origin.globbed === undefined
              ? undefined
              : origin.globbed + rest.length,
        };
      case "exhausted":
      case "absent":
      case "member":
      case "unknown":
        return UNKNOWN;
    }
  };

  const certainty = (origin: Origin): number => {
    if (origin.kind === "absent") return 0;
    if (origin.kind === "unknown") return origin.named === true ? 2.5 : 2;
    if (origin.kind === "exhausted") return 5;
    if (origin.kind !== "path") return 3;
    if (origin.globbed !== undefined) return 1;
    return isModuleTrusted(origin.path) ? 3 : 4;
  };

  const throughGlob = (
    scope: ModuleScope,
    glob: Path | undefined,
    path: Path,
    seen: ReadonlySet<string>
  ): Origin => {
    const head = path[0] ?? "";
    const origin =
      glob === undefined ? UNKNOWN : walk(scope, glob, NO_ENV, seen);
    if (origin.kind === "module")
      return walk(origin.scope, path, undefined, seen);
    if (origin.kind === "local")
      return hasMember(origin.scope, origin.name, head, seen)
        ? { kind: "member" }
        : ABSENT;
    if (origin.kind === "absent") return ABSENT;
    const isProven =
      origin.kind === "path" &&
      origin.globbed === undefined &&
      isModuleTrusted(origin.path);
    if (!isProven) return UNKNOWN;
    return path.length === 1 || isUpper(head)
      ? {
          kind: "path",
          path: [...origin.path, ...path],
          globbed: path.length,
        }
      : ABSENT;
  };

  const isOpaqueMacro = (
    scope: ModuleScope,
    macro: Path | undefined,
    seen: ReadonlySet<string>
  ): boolean => {
    const name = macro?.at(-1) ?? "";
    if (!INERT_ITEM_MACROS.has(name) || localMacros.has(name)) return true;
    const path = macro ?? [];
    const origin = walk(scope, path, NO_ENV, seen);
    const isAmbient =
      origin.kind === "absent" ||
      (origin.kind === "path" && origin.path.length === 1);
    return !isAmbient && !isTrustedOrigin(origin);
  };

  const throughGlobs = (
    scope: ModuleScope,
    path: Path,
    seen: ReadonlySet<string>
  ): Origin => {
    let best: Origin = A.some(
      scope.macros,
      (macro) => isSpent() || isOpaqueMacro(scope, macro, seen)
    )
      ? UNKNOWN
      : ABSENT;
    for (const glob of scope.globs) {
      if (isSpent()) return EXHAUSTED;
      const found = throughGlob(scope, glob, path, seen);
      if (certainty(found) > certainty(best)) best = found;
    }
    return best;
  };

  const isUnclaimed = (origin: Origin, path: Path): boolean =>
    origin.kind === "absent" ||
    (origin.kind === "unknown" && !isNamedUnknown(origin)) ||
    (origin.kind === "path" &&
      (RUST_STANDARD.has(origin.path[0] ?? "") ||
        A.join(origin.path, "::") === A.join(path, "::")));

  const settleNamed = (origin: Origin): Origin =>
    origin.kind === "absent" || origin.kind === "unknown"
      ? NAMED_UNKNOWN
      : origin;

  const settle = (origin: Origin): Origin =>
    origin.kind === "absent" ? UNKNOWN : origin;

  const reachable = new Map<ModuleScope, ReadonlySet<ModuleScope>>();
  const reachableFrom = (start: ModuleScope): ReadonlySet<ModuleScope> => {
    const known = reachable.get(start);
    if (known !== undefined) return known;
    const found = new Set<ModuleScope>();
    const explored = new Set<ModuleScope>();
    const visited = new Set<string>();
    const waiting = new Map<string, Array<GlobTask>>();
    const awaited = new Set<string>();
    const suppliers = new Map<string, Array<Supplier>>();
    const tasks: Array<GlobTask> = [];
    const pair = (task: GlobTask, supplier: Supplier): void => {
      const hops = Math.max(task.hops, supplier.hops) + 1;
      tasks.push({ scope: supplier.scope, path: task.path, hops });
    };
    const explore = (scope: ModuleScope, hops: number): void => {
      if (explored.has(scope)) return;
      explored.add(scope);
      for (const glob of scope.globs) {
        if (isSpent()) return;
        if (glob !== undefined) tasks.push({ scope, path: glob, hops });
      }
      for (const name of [...scope.imports.keys(), ...scope.children.keys()]) {
        if (isSpent()) return;
        const supplier = { scope, hops };
        append(suppliers, name, supplier);
        for (const task of waiting.get(name) ?? []) {
          if (isSpent()) return;
          pair(task, supplier);
        }
      }
    };
    const step = ({ scope, path, hops }: GlobTask): void => {
      const [head, ...rest] = path;
      if (head === undefined) {
        found.add(scope);
        explore(scope, hops + 1);
        return;
      }
      if (head === "::") return;
      const next = hops + 1;
      if (head === "crate") {
        for (let k = 0; k <= rest.length; k += 1)
          tasks.push({ scope: top, path: rest.slice(k), hops: next });
        return;
      }
      if (head === "self" || head === "super") {
        const owner = moduleOf(scope);
        const target = head === "self" ? owner : owner.parent;
        if (target !== undefined)
          tasks.push({ scope: target, path: rest, hops: next });
        return;
      }
      const target = scope.imports.get(head);
      const child = scope.children.get(head);
      if (target !== undefined && target[0] !== head)
        tasks.push({ scope, path: [...target, ...rest], hops: next });
      else if (child !== undefined)
        tasks.push({
          scope: child,
          path: [...(target ?? [head]).slice(1), ...rest],
          hops: next,
        });
      else {
        const request = A.join(path, "::");
        if (!awaited.has(request)) {
          awaited.add(request);
          const task = { scope, path, hops };
          append(waiting, head, task);
          for (const supplier of suppliers.get(head) ?? []) {
            if (isSpent()) return;
            pair(task, supplier);
          }
        }
        explore(scope, next);
        if (scope.outer !== undefined)
          tasks.push({ scope: scope.outer, path, hops });
      }
    };
    explore(start, 0);
    for (let cur = start.outer; cur !== undefined; cur = cur.outer) {
      if (isSpent()) return found;
      found.add(cur);
      explore(cur, 0);
    }
    for (const task of tasks) {
      const key = `${task.scope.id} ${A.join(task.path, "::")}`;
      if (visited.has(key)) continue;
      visited.add(key);
      budget.spent ||= task.hops >= MAX_HOPS;
      if (isSpent()) return found;
      step(task);
    }
    if (!budget.spent) reachable.set(start, found);
    return found;
  };

  const crateOrigin = (
    scope: ModuleScope,
    path: Path,
    seen: ReadonlySet<string>
  ): Origin => {
    const head = path[0] ?? "";
    let best: Origin = ABSENT;
    if (bound.has(head))
      for (const owner of reachableFrom(scope)) {
        if (isSpent()) return EXHAUSTED;
        if (!binds(owner, head)) continue;
        const found = walk(owner, path, undefined, seen);
        if (certainty(found) > certainty(best)) best = found;
      }
    return best.kind === "absent" ? { kind: "path", path } : best;
  };

  const walk = (
    scope: ModuleScope,
    path: Path,
    env: Env | undefined,
    visited: ReadonlySet<string>
  ): Origin => {
    const [head, ...rest] = path;
    if (head === undefined) return { kind: "module", scope };
    budget.spent ||= visited.size >= MAX_HOPS;
    if (isSpent()) return EXHAUSTED;
    const key = `${scope.id} ${String(env === undefined)} ${A.join(path, "::")}`;
    if (visited.has(key)) return ABSENT;
    const seen = new Set([...visited, key]);
    if (head === "::") return { kind: "path", path: rest };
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
    const child = scope.children.get(head);
    if (scope.imports.has(head)) {
      const target = scope.imports.get(head);
      if (target === undefined || scope.declared.has(head))
        return NAMED_UNKNOWN;
      if (target[0] !== head)
        return settleNamed(
          extend(walk(scope, target, NO_ENV, seen), rest, seen)
        );
      if (child === undefined)
        return { kind: "path", path: [...target, ...rest] };
      return settleNamed(
        walk(child, [...target.slice(1), ...rest], undefined, seen)
      );
    }
    if (scope.files.has(head)) return { kind: "path", path: ["self", ...path] };
    if (child !== undefined) return settle(walk(child, rest, undefined, seen));
    const item = scope.declared.get(head);
    if (item !== undefined)
      return item.alias && rest.length > 0
        ? extend(
            item.path === undefined
              ? UNKNOWN
              : walk(scope, item.path, NO_ENV, seen),
            rest,
            seen
          )
        : extend({ kind: "local", scope, name: head }, rest, seen);
    if (env === NO_ENV && path.length > 1 && !isUpper(head))
      return crateOrigin(scope, path, seen);
    const globbed = throughGlobs(scope, path, seen);
    if (globbed.kind === "unknown" && globbed.named !== true) {
      const beyond =
        scope.outer === undefined ? ABSENT : walk(scope.outer, path, env, seen);
      return isUnclaimed(beyond, path) ? globbed : NAMED_UNKNOWN;
    }
    if (globbed.kind !== "absent") return globbed;
    if (scope.outer !== undefined) return walk(scope.outer, path, env, seen);
    if (env !== undefined) return { kind: "path", path };
    return ABSENT;
  };

  const originOf = (path: Path): Origin => {
    const current = context();
    const key = A.join(path, "::");
    startBudget();
    if (isFileSpent()) return EXHAUSTED;
    const cached = current.origins.get(key);
    if (cached !== undefined) return cached;
    const found = walk(current.scope, path, current, new Set());
    const origin = budget.spent ? EXHAUSTED : found;
    current.origins.set(key, origin);
    startBudget();
    return origin;
  };

  const isImported = (name: string): boolean => {
    startBudget();
    let scope: ModuleScope | undefined = context().scope;
    while (scope !== undefined && !scope.imports.has(name)) {
      if (isSpent()) return true;
      scope = scope.outer;
    }
    return scope !== undefined;
  };

  const isBare = (path: Path): boolean => {
    const origin = originOf(path);
    return (
      path.length === 1 &&
      origin.kind === "path" &&
      origin.globbed === undefined &&
      origin.path.length === 1 &&
      origin.path[0] === path[0] &&
      !isImported(path[0] ?? "")
    );
  };

  const isKnown = (origin: Origin): boolean =>
    origin.kind !== "path" &&
    origin.kind !== "unknown" &&
    origin.kind !== "exhausted" &&
    origin.kind !== "absent";

  const isTrustedOrigin = (origin: Origin): boolean =>
    origin.kind === "path" &&
    isModuleTrusted(origin.path) &&
    (origin.globbed === undefined || origin.globbed === 1);

  const isTrustedCallOrigin = (origin: Origin): boolean =>
    isTrustedOrigin(origin) ||
    (origin.kind === "path" &&
      isModuleTrusted(origin.path) &&
      isLiveStateCall({
        path: origin.path,
        policy,
        minSegments: origin.globbed,
      }));

  const isStandard = (origin: Origin): boolean =>
    origin.kind === "path" && RUST_STANDARD.has(origin.path[0] ?? "");

  const isPrelude = (name: string): boolean => {
    if (!RUST_PRELUDE.has(name)) return false;
    const origin = originOf([name]);
    return (
      isBare([name]) || (origin.kind === "unknown" && origin.named !== true)
    );
  };

  const blockFrames = new Map<ModuleScope, number>();
  const blockFrame = (name: string): number | undefined => {
    const { scope: inner, frames } = context();
    if (!isFileSpent() && frames.has(name)) return frames.get(name);
    startBudget();
    let scope = inner;
    let frame: number | undefined;
    while (frame === undefined && scope.outer !== undefined) {
      const isNamed = scope.imports.has(name) || scope.declared.has(name);
      if (
        isSpent() ||
        isNamed ||
        certainty(throughGlobs(scope, [name], new Set())) >= MIN_CERTAINTY
      )
        frame = blockFrames.get(scope);
      scope = scope.outer;
    }
    frames.set(name, frame);
    return frame;
  };

  const hasUntrustedGlob = (): boolean => {
    const { kind } = originOf([GLOB_PROBE]);
    return kind === "unknown" || kind === "exhausted";
  };

  const isUngoverned = (path: Path): boolean => {
    const origin = originOf(path);
    return (
      !isPrelude(path[0] ?? "") &&
      !isKnown(origin) &&
      !isTrustedOrigin(origin) &&
      !isStandard(origin)
    );
  };

  return {
    blockFrame,
    enter: (node, depth) => {
      const current = context();
      const { scope } = current;
      if (node.type === "block") {
        const block = blocks.get(node.id) ?? scope;
        blockFrames.set(block, depth);
        contexts.push(makeContext(block, current));
        return;
      }
      const name = nameOf(node) ?? "";
      if (node.type === "mod_item") {
        contexts.push(makeContext(scope.children.get(name) ?? scope, NO_ENV));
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
        makeContext(scope, {
          self: ownsSelf ? owner : current.self,
          generics: genericsWithin(node, scope, current.generics),
        })
      );
    },
    leave: () => {
      if (contexts.length > 1) contexts.pop();
    },
    resolve: (path) => {
      const origin = originOf(path);
      return origin.kind === "path" ? origin.path : undefined;
    },
    isTrusted: (path) => isTrustedOrigin(originOf(path)),
    isTrustedCall: (path) => isTrustedCallOrigin(originOf(path)),
    isLocal: (path) =>
      isKnown(originOf(path)) ||
      (path.length > 1 && isLocalType(originOf(path.slice(0, -1)))),
    isExternalValue: (path) => {
      const name = path.at(-1) ?? "";
      const isCandidate = path.length > 1 || isUpper(name) || !isBare(path);
      return isCandidate && isUngoverned(path);
    },
    isExternalConstArgument: (path) => {
      const name = path.at(-1) ?? "";
      const isCandidate =
        path.length > 1 ||
        !isBare(path) ||
        (isScreaming(name) && name.length > 1);
      return (
        isCandidate &&
        name !== "Self" &&
        !(path.length > 1 && isLocalType(originOf(path.slice(0, -1)))) &&
        isUngoverned(path)
      );
    },
    takesOnlyTypes: (path) => {
      const name = path[0] ?? "";
      if (path.length === 1 && isPrelude(name))
        return RUST_TYPE_ONLY_GENERICS.has(name);
      const origin = originOf(path);
      if (origin.kind === "local") return !constGenerics.has(origin.name);
      return (
        origin.kind === "path" &&
        isTrustedOrigin(origin) &&
        hasPrefixIn(origin.path, policy.liveStateModules)
      );
    },
    isImported,
    isReexported: (name) =>
      !isBare([name]) &&
      (originOf([name]).kind === "path" ||
        originOf([name]).kind === "exhausted" ||
        isNamedUnknown(originOf([name]))),
    hasUntrustedGlob,
  };
};
