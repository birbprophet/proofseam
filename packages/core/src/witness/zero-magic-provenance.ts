import * as A from "effect/Array";
import * as Str from "effect/String";
import type { Node as RustNode } from "web-tree-sitter";

import type * as C from "../contract/index.ts";
import {
  type Context,
  type Env,
  type Generics,
  type GlobTask,
  INERT_ITEM_MACROS,
  isNamedUnknown,
  isUpper,
  itemMacros,
  type MemberSource,
  type ModuleScope,
  nameOf,
  type Origin,
  type Path,
  provOps,
  RUST_STANDARD,
  type Supplier,
  type TraitRef,
} from "./zero-magic-provenance-ast.ts";
import {
  isLiveStateCall,
  type RustNames,
} from "./zero-magic-provenance-types.ts";

export * from "./zero-magic-provenance-types.ts";

const isScreaming = provOps.isScreaming;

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

export const isTrustedTsModule = (input: {
  readonly file: string;
  readonly specifier: string;
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
}): boolean => {
  const { file, specifier, policy } = input;
  const resolved = provOps.resolveSpecifier(file, specifier);
  if (resolved === undefined) return false;
  const entries = Str.startsWith(".")(specifier)
    ? [...policy.governedConfigModules]
    : trustedModules(policy);
  return provOps.matchesTrustedTs(resolved, entries, hasPrefix);
};

const MIN_CERTAINTY = 2;
const ABSENT = provOps.ABSENT;
const EXHAUSTED = provOps.EXHAUSTED;
const MAX_HOPS = provOps.MAX_HOPS;
const NAMED_UNKNOWN = provOps.NAMED_UNKNOWN;
const NO_ENV = provOps.NO_ENV;
const UNKNOWN = provOps.UNKNOWN;

const moduleOf = (scope: ModuleScope): ModuleScope => scope.module ?? scope;

const makeScope = (id: string, parent?: ModuleScope, outer?: ModuleScope) =>
  provOps.makeScope(id, moduleOf, parent, outer);

const genericsWithin = (
  node: RustNode,
  scope: ModuleScope,
  outer: Generics
): Generics => {
  const out = new Map(outer);
  return provOps.fillGenerics(out, node, scope);
};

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
    provOps.visitNodeRest({
      node,
      scope,
      isMember,
      name,
      body,
      bound,
      localMacros,
      constGenerics,
      members,
      visitAll,
    });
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

  const root0 = provOps.makeContext(top, NO_ENV);
  const contexts: Array<Context> = [root0];
  const context = (): Context => contexts.at(-1) ?? root0;
  let budget = { steps: 0, spent: false };
  const startBudget = (): void => {
    budget = { steps: 0, spent: false };
  };

  let fileSteps = 0;
  const isFileSpent = (): boolean => fileSteps > provOps.MAX_FILE_STEPS;
  const isSpent = (): boolean => {
    budget.steps += 1;
    fileSteps += 1;
    budget.spent ||= budget.steps > provOps.MAX_STEPS || isFileSpent();
    return budget.spent;
  };

  const traitHas = (
    traits: ReadonlyArray<TraitRef>,
    member: string,
    seen: ReadonlySet<string>
  ): boolean =>
    provOps.traitHas(traits, member, seen, isSpent, walk, hasMember);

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
        return provOps.extendPath(origin, rest);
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
        provOps.append(suppliers, name, supplier);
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
      if (!provOps.stepNonCrate(scope, head, rest, next, tasks, moduleOf)) {
        const request = A.join(path, "::");
        if (!awaited.has(request)) {
          awaited.add(request);
          const task = { scope, path, hops };
          provOps.append(waiting, head, task);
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
        if (!provOps.binds(owner, head)) continue;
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
    const special = provOps.walkSpecial({
      scope,
      head,
      rest,
      path,
      env,
      seen,
      moduleOf,
      walk,
      extend,
    });
    if (special !== undefined) return special;
    const child = scope.children.get(head);
    if (scope.imports.has(head)) {
      const target = scope.imports.get(head);
      if (target === undefined || scope.declared.has(head))
        return NAMED_UNKNOWN;
      if (target[0] !== head)
        return provOps.settleNamed(
          extend(walk(scope, target, NO_ENV, seen), rest, seen)
        );
      if (child === undefined)
        return { kind: "path", path: [...target, ...rest] };
      return provOps.settleNamed(
        walk(child, [...target.slice(1), ...rest], undefined, seen)
      );
    }
    if (scope.files.has(head)) return { kind: "path", path: ["self", ...path] };
    if (child !== undefined)
      return provOps.settle(walk(child, rest, undefined, seen));
    const declared = provOps.walkDeclared(
      scope,
      head,
      rest,
      seen,
      walk,
      extend
    );
    if (declared !== undefined) return declared;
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
    return provOps.isImportedIn(context().scope, name, isSpent);
  };

  const isBare = (path: Path): boolean =>
    provOps.isBareOrigin(path, originOf(path), isImported);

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
    if (!provOps.RUST_PRELUDE.has(name)) return false;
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

  const isUngoverned = (path: Path): boolean => {
    const origin = originOf(path);
    return (
      !isPrelude(path[0] ?? "") &&
      !provOps.isKnown(origin) &&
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
        contexts.push(provOps.makeContext(block, current));
        return;
      }
      provOps.enterNonBlock(node, current, contexts, genericsWithin);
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
      provOps.isKnown(originOf(path)) ||
      (path.length > 1 && provOps.isLocalType(originOf(path.slice(0, -1)))),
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
        !(
          path.length > 1 && provOps.isLocalType(originOf(path.slice(0, -1)))
        ) &&
        isUngoverned(path)
      );
    },
    takesOnlyTypes: (path) => {
      const name = path[0] ?? "";
      if (path.length === 1 && isPrelude(name))
        return provOps.RUST_TYPE_ONLY_GENERICS.has(name);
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
    hasUntrustedGlob: () => {
      const { kind } = originOf([provOps.GLOB_PROBE]);
      return kind === "unknown" || kind === "exhausted";
    },
  };
};
