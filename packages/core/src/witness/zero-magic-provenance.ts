import * as A from "effect/Array";
import * as Str from "effect/String";
import type { Node as RustNode } from "web-tree-sitter";

import type * as C from "../contract/index.ts";

export type BindingKind = "trivial" | "magic" | "shadowed-config" | "dynamic";
export type Provenance = "unset" | "unverified" | "input" | "verified";

export interface Binding {
  readonly kind: BindingKind;
  readonly prov: Provenance;
  readonly path?: ReadonlyArray<string> | undefined;
  readonly external?: boolean | undefined;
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
  a.external === b.external;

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

export interface RustNames {
  readonly resolve: (
    path: ReadonlyArray<string>
  ) => ReadonlyArray<string> | undefined;
  readonly isTrusted: (path: ReadonlyArray<string>) => boolean;
  readonly takesOnlyTypes: (path: ReadonlyArray<string>) => boolean;
  readonly isImported: (name: string) => boolean;
  readonly isFunction: (name: string) => boolean;
  readonly isExternalValue: (path: ReadonlyArray<string>) => boolean;
  readonly isExternalConstArgument: (path: ReadonlyArray<string>) => boolean;
  readonly hasUntrustedGlob: boolean;
}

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

const RUST_VALUES = new Set([
  "const_item",
  "const_parameter",
  "enum_variant",
  "function_item",
  "function_signature_item",
  "static_item",
  "struct_item",
]);

const RUST_DECLARED = new Set([
  "struct_item",
  "enum_item",
  "union_item",
  "type_item",
  "trait_item",
  "mod_item",
  "const_item",
  "static_item",
  "type_parameter",
  "const_parameter",
  "associated_type",
]);

export const collectRustNames = (input: {
  readonly root: RustNode;
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
}): RustNames => {
  const { root, policy } = input;
  const declared = new Set<string>();
  const functions = new Set<string>();
  const fileModules = new Set<string>();
  const values = new Set<string>();
  const constGenerics = new Set<string>();
  const imports = new Map<string, ReadonlyArray<string> | undefined>();
  const globs: Array<ReadonlyArray<string> | undefined> = [];

  const addImport = (
    name: string,
    path: ReadonlyArray<string> | undefined
  ): void => {
    const prev = imports.get(name);
    const same =
      !imports.has(name) ||
      (prev !== undefined &&
        path !== undefined &&
        A.join(prev, "::") === A.join(path, "::"));
    imports.set(name, same ? path : undefined);
  };

  const addUse = (
    node: RustNode,
    prefix: ReadonlyArray<string>,
    modDepth: number
  ): void => {
    if (node.type === "use_list") {
      for (const child of node.namedChildren) addUse(child, prefix, modDepth);
      return;
    }
    if (node.type === "scoped_use_list") {
      const path = node.childForFieldName("path");
      const list = node.childForFieldName("list");
      const segments = path === null ? [] : (rustPathSegments(path) ?? []);
      if (list !== null) addUse(list, [...prefix, ...segments], modDepth);
      return;
    }
    if (node.type === "use_wildcard") {
      const inner = node.namedChildren[0];
      const segments = inner === undefined ? [] : rustPathSegments(inner);
      const path =
        segments === undefined ? undefined : [...prefix, ...segments];
      const parentOfInline =
        modDepth > 0 && path?.length === 1 && path[0] === "super";
      if (!parentOfInline) globs.push(path);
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
    if (name !== undefined) addImport(name, full);
  };

  const visit = (node: RustNode, modDepth: number): void => {
    if (node.type === "use_declaration") {
      const arg = node.childForFieldName("argument");
      if (arg !== null) addUse(arg, [], modDepth);
      return;
    }
    const name = node.childForFieldName("name")?.text;
    if (name !== undefined) {
      if (RUST_VALUES.has(node.type)) values.add(unrawRust(name));
      if (
        A.some(
          node.childForFieldName("type_parameters")?.namedChildren ?? [],
          (param) => param.type === "const_parameter"
        )
      )
        constGenerics.add(unrawRust(name));
      if (node.type === "extern_crate_declaration") {
        const alias = node.childForFieldName("alias")?.text;
        addImport(unrawRust(alias ?? name), [unrawRust(name)]);
      } else if (node.type === "function_item") functions.add(unrawRust(name));
      else if (RUST_DECLARED.has(node.type)) {
        declared.add(unrawRust(name));
        if (node.type === "mod_item" && node.childForFieldName("body") === null)
          fileModules.add(unrawRust(name));
      }
    }
    const depth = node.type === "mod_item" ? modDepth + 1 : modDepth;
    for (const child of node.namedChildren) visit(child, depth);
  };
  visit(root, 0);

  const isModuleTrusted = (path: ReadonlyArray<string>): boolean =>
    A.some(trustedModules(policy), (entry) =>
      hasPrefix(path, Str.split("::")(entry))
    );
  const expand = (
    path: ReadonlyArray<string>
  ): ReadonlyArray<string> | undefined => {
    let cur = path;
    const seen = new Set<string>();
    for (;;) {
      const head = cur[0];
      if (head === "::") return cur.slice(1);
      if (head === undefined || declared.has(head)) return undefined;
      if (!imports.has(head) || seen.has(head)) return cur;
      seen.add(head);
      const target = imports.get(head);
      if (target === undefined) return undefined;
      cur = [...target, ...cur.slice(1)];
    }
  };
  const expandedGlobs = A.map(globs, (path) =>
    path === undefined ? undefined : expand(path)
  );
  const hasUntrustedGlob = A.some(
    expandedGlobs,
    (path) => path === undefined || !isModuleTrusted(path)
  );
  const trustedGlob = expandedGlobs[0];

  const resolve = (
    path: ReadonlyArray<string>
  ): ReadonlyArray<string> | undefined => {
    const expanded = expand(path);
    if (expanded === undefined || isModuleTrusted(expanded)) return expanded;
    const head = path[0] ?? "";
    const unqualified =
      !imports.has(head) &&
      (path.length === 1 || (path.length === 2 && isUpper(head)));
    return !unqualified || hasUntrustedGlob || trustedGlob === undefined
      ? expanded
      : [...trustedGlob, ...expanded];
  };

  const isTrusted = (path: ReadonlyArray<string>): boolean => {
    const resolved = resolve(path);
    return resolved !== undefined && isModuleTrusted(resolved);
  };

  const isLocal = (path: ReadonlyArray<string>): boolean => {
    const names = path[0] === "self" ? path.slice(1) : path;
    if (
      A.some(names.slice(1), (name) => fileModules.has(name)) ||
      (names.length > 1 && imports.has(names.at(-1) ?? ""))
    )
      return false;
    let head = names[0];
    const seen = new Set<string>();
    while (head !== undefined && imports.has(head) && !seen.has(head)) {
      seen.add(head);
      head = imports.get(head)?.[0];
    }
    return (
      head !== undefined &&
      !fileModules.has(head) &&
      (head === "Self" || declared.has(head) || functions.has(head))
    );
  };

  const isExternal = (path: ReadonlyArray<string>): boolean => {
    const head = path[0] ?? "";
    return (
      !isTrusted(path) &&
      !RUST_STANDARD.has(expand(path)?.[0] ?? "") &&
      (imports.has(head) || !RUST_PRELUDE.has(head))
    );
  };

  return {
    resolve,
    isTrusted,
    isExternalValue: (path) => {
      const name = path.at(-1) ?? "";
      const candidate =
        path.length > 1 ||
        isUpper(name) ||
        imports.has(name) ||
        hasUntrustedGlob;
      return (
        candidate &&
        !(isLocal(path) && (path.length === 1 || values.has(name))) &&
        isExternal(path)
      );
    },
    isExternalConstArgument: (path) => {
      const name = path.at(-1) ?? "";
      const candidate =
        path.length > 1 ||
        imports.has(name) ||
        hasUntrustedGlob ||
        (isScreaming(name) && name.length > 1);
      return candidate && !isLocal(path) && isExternal(path);
    },
    takesOnlyTypes: (path) => {
      const name = path.at(-1) ?? "";
      if (path.length === 1 && !imports.has(name) && declared.has(name))
        return !constGenerics.has(name);
      if (path.length === 1 && RUST_TYPE_ONLY_GENERICS.has(name))
        return !imports.has(name);
      const resolved = resolve(path);
      return (
        resolved !== undefined &&
        A.some([...policy.liveStateModules], (entry) =>
          hasPrefix(resolved, Str.split("::")(entry))
        )
      );
    },
    isImported: (name) => imports.has(name),
    isFunction: (name) => functions.has(name),
    hasUntrustedGlob,
  };
};
