import * as A from "effect/Array";
import * as Str from "effect/String";
import type { Node as RustNode } from "web-tree-sitter";

import type * as C from "../contract/index.ts";

export type BindingKind = "trivial" | "magic" | "shadowed-config" | "dynamic";
export type Provenance = "unset" | "unverified" | "input" | "verified";

export type LoaderRole = "loader" | "factory";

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
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
}): boolean =>
  A.some([...input.policy.liveStateCalls], (entry) => {
    const want = Str.split(".")(Str.replaceAll("::", ".")(entry));
    return hasPrefix(input.path.slice(-want.length), want);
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
  readonly enter: (node: RustNode) => void;
  readonly leave: () => void;
  readonly resolve: (
    path: ReadonlyArray<string>
  ) => ReadonlyArray<string> | undefined;
  readonly isTrusted: (path: ReadonlyArray<string>) => boolean;
  readonly isLocal: (path: ReadonlyArray<string>) => boolean;
  readonly isExternalValue: (path: ReadonlyArray<string>) => boolean;
  readonly isExternalConstArgument: (path: ReadonlyArray<string>) => boolean;
  readonly takesOnlyTypes: (path: ReadonlyArray<string>) => boolean;
  readonly isImported: (name: string) => boolean;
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
}

interface TraitRef {
  readonly scope: ModuleScope;
  readonly path: Path | undefined;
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
  | { readonly kind: "generic"; readonly name: string }
  | { readonly kind: "member" }
  | {
      readonly kind: "path";
      readonly path: Path;
      readonly globbed?: number | undefined;
    }
  | { readonly kind: "unknown" };

const UNKNOWN: Origin = { kind: "unknown" };

const isLocalType = (origin: Origin): boolean =>
  origin.kind === "local" || origin.kind === "generic";

const makeScope = (id: string, parent?: ModuleScope): ModuleScope => ({
  id,
  parent,
  declared: new Map(),
  imports: new Map(),
  globs: [],
  children: new Map(),
  files: new Set(),
});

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
  const bounds = new Map<string, Array<TraitRef>>();
  const constGenerics = new Set<string>();

  const addImport = (
    scope: ModuleScope,
    name: string,
    path: Path | undefined
  ): void => {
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

  const traitRefs = (
    node: RustNode | null,
    scope: ModuleScope
  ): ReadonlyArray<TraitRef> =>
    A.flatMap(childrenOf(node), (bound) =>
      bound.type === "lifetime"
        ? []
        : [{ scope, path: rustPathSegments(bound) }]
    );

  const addGenerics = (node: RustNode, scope: ModuleScope): void => {
    const owner = nameOf(node);
    for (const param of childrenOf(node.childForFieldName("type_parameters"))) {
      const name = nameOf(param);
      if (name === undefined || param.type === "lifetime_parameter") continue;
      if (param.type === "const_parameter" && owner !== undefined)
        constGenerics.add(owner);
      bounds.set(name, [
        ...(bounds.get(name) ?? []),
        ...traitRefs(param.childForFieldName("bounds"), scope),
      ]);
    }
    for (const clause of node.namedChildren) {
      if (clause.type !== "where_clause") continue;
      for (const predicate of clause.namedChildren) {
        const name = predicate.childForFieldName("left")?.text ?? "";
        bounds.set(name, [
          ...(bounds.get(name) ?? []),
          ...traitRefs(predicate.childForFieldName("bounds"), scope),
        ]);
      }
    }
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
    if (node.type === "foreign_mod_item") {
      for (const item of memberNames(node))
        addImport(scope, item, ["::", "extern", item]);
      return;
    }
    if (node.type === "mod_item" && name !== undefined) {
      if (body === null) {
        scope.files.add(name);
        return;
      }
      const child =
        scope.children.get(name) ?? makeScope(`${scope.id}::${name}`, scope);
      scope.children.set(name, child);
      visitAll(body.namedChildren, child, false);
      return;
    }
    addGenerics(node, scope);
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
  visitAll(root.namedChildren, top, false);

  const isModuleTrusted = (path: Path): boolean =>
    A.some(trustedModules(policy), (entry) =>
      hasPrefix(path, Str.split("::")(entry))
    );

  const contexts: Array<{
    readonly scope: ModuleScope;
    readonly self: Path | undefined;
  }> = [{ scope: top, self: undefined }];
  const context = () => contexts.at(-1) ?? { scope: top, self: undefined };

  const traitHas = (
    traits: ReadonlyArray<TraitRef>,
    member: string,
    seen: ReadonlySet<string>
  ): boolean =>
    A.some(traits, (ref) => {
      if (ref.path === undefined) return false;
      const origin = walk(ref.scope, ref.path, false, seen);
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
      if (!source.names.has(member) && source.traits.length === 0) return false;
      if (source.path === undefined) return false;
      const owner = walk(source.scope, source.path, false, next);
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
        return walk(origin.scope, rest, true, seen);
      case "local":
        return hasMember(origin.scope, origin.name, member, seen)
          ? { kind: "member" }
          : UNKNOWN;
      case "generic":
        return traitHas(bounds.get(origin.name) ?? [], member, seen)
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
      case "member":
      case "unknown":
        return UNKNOWN;
    }
  };

  const throughGlobs = (
    scope: ModuleScope,
    path: Path,
    seen: ReadonlySet<string>
  ): Origin | undefined => {
    const head = path[0] ?? "";
    let trusted: Path | undefined;
    let isOpaque = false;
    for (const glob of scope.globs) {
      const origin =
        glob === undefined ? UNKNOWN : walk(scope, glob, false, seen);
      if (origin.kind === "module") {
        const found = walk(origin.scope, path, true, seen);
        if (found.kind !== "unknown") return found;
      } else if (origin.kind === "local") {
        if (hasMember(origin.scope, origin.name, head, seen))
          return { kind: "member" };
      } else if (origin.kind === "path" && isModuleTrusted(origin.path))
        trusted ??= origin.path;
      else isOpaque = true;
    }
    if (isOpaque) return UNKNOWN;
    return trusted !== undefined && (path.length === 1 || isUpper(head))
      ? {
          kind: "path",
          path: [...trusted, ...path],
          globbed: path.length,
        }
      : undefined;
  };

  const walk = (
    scope: ModuleScope,
    path: Path,
    isMemberOnly: boolean,
    visited: ReadonlySet<string>
  ): Origin => {
    const [head, ...rest] = path;
    if (head === undefined) return { kind: "module", scope };
    const key = `${scope.id} ${String(isMemberOnly)} ${A.join(path, "::")}`;
    if (visited.has(key)) return UNKNOWN;
    const seen = new Set([...visited, key]);
    if (head === "::") return { kind: "path", path: rest };
    if (head === "crate") return { kind: "path", path };
    if (head === "self") return walk(scope, rest, true, seen);
    if (head === "super")
      return scope.parent === undefined
        ? { kind: "path", path }
        : walk(scope.parent, rest, true, seen);
    if (head === "Self") {
      const { self } = context();
      return self === undefined || self[0] === "Self"
        ? UNKNOWN
        : extend(walk(scope, self, false, seen), rest, seen);
    }
    const child = scope.children.get(head);
    if (scope.imports.has(head)) {
      const target = scope.imports.get(head);
      const isAmbiguous = scope.declared.has(head) || bounds.has(head);
      if (target === undefined || isAmbiguous) return UNKNOWN;
      if (target[0] !== head)
        return extend(walk(scope, target, false, seen), rest, seen);
      if (child === undefined)
        return { kind: "path", path: [...target, ...rest] };
      return walk(child, [...target.slice(1), ...rest], true, seen);
    }
    if (scope.files.has(head)) return { kind: "path", path: ["self", ...path] };
    if (child !== undefined) return walk(child, rest, true, seen);
    const item = scope.declared.get(head);
    if (item !== undefined)
      return item.alias && rest.length > 0
        ? extend(
            item.path === undefined
              ? UNKNOWN
              : walk(scope, item.path, false, seen),
            rest,
            seen
          )
        : extend({ kind: "local", scope, name: head }, rest, seen);
    if (!isMemberOnly && bounds.has(head))
      return extend({ kind: "generic", name: head }, rest, seen);
    if (!isMemberOnly && path.length > 1 && isModuleTrusted(path))
      return { kind: "path", path };
    const globbed = throughGlobs(scope, path, seen);
    if (globbed !== undefined) return globbed;
    return isMemberOnly ? UNKNOWN : { kind: "path", path };
  };

  const originOf = (path: Path): Origin =>
    walk(context().scope, path, false, new Set());

  const isKnown = (origin: Origin): boolean =>
    origin.kind !== "path" && origin.kind !== "unknown";

  const isTrustedOrigin = (origin: Origin): boolean =>
    origin.kind === "path" &&
    isModuleTrusted(origin.path) &&
    (origin.globbed === undefined ||
      origin.globbed === 1 ||
      isLiveStateCall({ path: origin.path, policy }));

  const isStandard = (origin: Origin): boolean =>
    origin.kind === "path" && RUST_STANDARD.has(origin.path[0] ?? "");

  const isPrelude = (name: string): boolean => {
    const { scope } = context();
    return (
      RUST_PRELUDE.has(name) &&
      !scope.imports.has(name) &&
      !scope.declared.has(name)
    );
  };

  const hasUntrustedGlob = (): boolean => {
    const { scope } = context();
    return A.some(scope.globs, (glob) => {
      const origin =
        glob === undefined ? UNKNOWN : walk(scope, glob, false, new Set());
      return !isKnown(origin) && !isTrustedOrigin(origin);
    });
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
    enter: (node) => {
      const { scope } = context();
      const name = nameOf(node);
      if (node.type === "mod_item")
        contexts.push({
          scope: scope.children.get(name ?? "") ?? scope,
          self: undefined,
        });
      else
        contexts.push({
          scope,
          self:
            node.type === "trait_item"
              ? [name ?? ""]
              : rustPathSegments(node.childForFieldName("type")),
        });
    },
    leave: () => {
      if (contexts.length > 1) contexts.pop();
    },
    resolve: (path) => {
      const origin = originOf(path);
      return origin.kind === "path" ? origin.path : undefined;
    },
    isTrusted: (path) => isTrustedOrigin(originOf(path)),
    isLocal: (path) =>
      isKnown(originOf(path)) ||
      (path.length > 1 && isLocalType(originOf(path.slice(0, -1)))),
    isExternalValue: (path) => {
      const name = path.at(-1) ?? "";
      const isCandidate =
        path.length > 1 ||
        isUpper(name) ||
        context().scope.imports.has(name) ||
        hasUntrustedGlob();
      return isCandidate && isUngoverned(path);
    },
    isExternalConstArgument: (path) => {
      const name = path.at(-1) ?? "";
      const isCandidate =
        path.length > 1 ||
        context().scope.imports.has(name) ||
        hasUntrustedGlob() ||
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
        A.some([...policy.liveStateModules], (entry) =>
          hasPrefix(origin.path, Str.split("::")(entry))
        )
      );
    },
    isImported: (name) => context().scope.imports.has(name),
    hasUntrustedGlob,
  };
};
