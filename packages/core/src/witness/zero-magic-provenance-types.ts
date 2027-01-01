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

export const isLiveStateCall = (input: {
  readonly path: ReadonlyArray<string>;
  readonly minSegments?: number | undefined;
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
}): boolean =>
  A.some([...input.policy.liveStateCalls], (entry) => {
    const want = Str.split(".")(Str.replaceAll("::", ".")(entry));
    const tail = input.path.slice(-want.length);
    return (
      want.length >= (input.minSegments ?? 1) &&
      want.length > 0 &&
      want.length <= tail.length &&
      A.every(want, (part, i) => tail[i] === part)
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
