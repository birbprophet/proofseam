import * as A from "effect/Array";

import { TS_JS_WALKER_PRESET } from "../ast-walker.ts";
import {
  type Chain,
  type Chains,
  isNode,
  type KeyOfFn,
  list,
  ndSharedOps,
  type Node,
} from "./shared.ts";

const { sameChain, startsWith, text, unwrap } = ndSharedOps;

const EFFECT_MODULE_CHAINS = new Map<string, Chain>([
  ["effect", ["effect"]],
  ["effect/Effect", ["effect", "Effect"]],
  ["effect/Clock", ["effect", "Clock"]],
  ["effect/Random", ["effect", "Random"]],
  ["effect/DateTime", ["effect", "DateTime"]],
  ["effect/Function", ["effect", "Function"]],
  ["effect/testing", ["effect", "testing"]],
  ["effect/testing/TestClock", ["effect", "testing", "TestClock"]],
  ["fs", ["fs"]],
  ["node:fs", ["fs"]],
  ["fs/promises", ["fs"]],
  ["node:fs/promises", ["fs"]],
]);

const EFFECT_RUNNERS = new Set([
  "runSync",
  "runPromise",
  "runFork",
  "runSyncExit",
  "runPromiseExit",
  "runCallback",
]);

const EFFECT_RUNNERS_WITH = new Set([
  "runSyncWith",
  "runPromiseWith",
  "runForkWith",
  "runSyncExitWith",
  "runPromiseExitWith",
  "runCallbackWith",
]);

export const CLOCK_MEMBERS = new Set([
  "currentTimeMillis",
  "currentTimeNanos",
  "monotonicTimeNanos",
  "clockWith",
]);

export const DATETIME_CLOCK_MEMBERS = new Set([
  "now",
  "nowAsDate",
  "nowInCurrentZone",
]);

export const DATETIME_UNSAFE_MEMBERS = new Set(["nowUnsafe"]);

export const RANDOM_MEMBERS = new Set([
  "next",
  "nextInt",
  "nextBoolean",
  "nextBetween",
  "nextIntBetween",
  "choice",
  "shuffle",
]);

export const EXTRA_RNG_CRYPTO_MEMBERS = new Set(["randomBytes", "randomInt"]);

export const EFFECT_COMBINATORS = new Set([
  "gen",
  "sync",
  "suspend",
  "try",
  "tryPromise",
  "promise",
  "succeed",
  "fail",
  "map",
  "flatMap",
  "tap",
  "andThen",
  "all",
  "zip",
  "forEach",
  "catchAll",
  "catchTag",
  "ensuring",
  "scoped",
  "when",
  "fork",
]);

export const EFFECT_RUNNER_NAMES = [...EFFECT_RUNNERS, ...EFFECT_RUNNERS_WITH];

const collectsEffectImports = (
  nodes: ReadonlyArray<Node>,
  staticString: (v: unknown) => string | undefined
): boolean =>
  A.some(nodes, (n) => {
    if (n["type"] === "ImportDeclaration" && n["importKind"] !== "type") {
      const mod = staticString(n["source"]);
      return mod !== undefined && EFFECT_MODULE_CHAINS.has(mod);
    }
    if (
      n["type"] === "TSImportEqualsDeclaration" &&
      n["importKind"] !== "type"
    ) {
      const ref = n["moduleReference"];
      if (isNode(ref) && ref["type"] === "TSExternalModuleReference") {
        const mod = staticString(ref["expression"]);
        return mod !== undefined && EFFECT_MODULE_CHAINS.has(mod);
      }
    }
    return false;
  });

const collectEffectImportMap = (
  nodes: ReadonlyArray<Node>,
  staticString: (v: unknown) => string | undefined,
  keyOf: KeyOfFn
): ReadonlyMap<string, Chain> => {
  const imports = new Map<string, Chain>();
  for (const node of nodes) {
    if (node["type"] === "ImportDeclaration" && node["importKind"] !== "type") {
      const mod = staticString(node["source"]);
      const chain =
        mod === undefined ? undefined : EFFECT_MODULE_CHAINS.get(mod);
      if (chain === undefined) continue;
      for (const spec of list(node["specifiers"])) {
        if (!isNode(spec) || spec["importKind"] === "type") continue;
        const local = text(spec["local"], "name");
        if (local === undefined) continue;
        if (spec["type"] === "ImportNamespaceSpecifier") {
          imports.set(local, chain);
        } else if (spec["type"] === "ImportDefaultSpecifier") {
          imports.set(local, chain);
        } else if (spec["type"] === "ImportSpecifier") {
          const imported = keyOf(spec["imported"], false);
          if (imported !== undefined) imports.set(local, [...chain, imported]);
        }
      }
    } else if (
      node["type"] === "TSImportEqualsDeclaration" &&
      node["importKind"] !== "type"
    ) {
      const local = text(node["id"], "name");
      const ref = node["moduleReference"];
      if (
        local !== undefined &&
        isNode(ref) &&
        ref["type"] === "TSExternalModuleReference"
      ) {
        const mod = staticString(ref["expression"]);
        const chain =
          mod === undefined ? undefined : EFFECT_MODULE_CHAINS.get(mod);
        if (chain !== undefined) imports.set(local, chain);
      }
    }
  }
  return imports;
};

export interface EffectBinding {
  readonly init?: Node | undefined;
  readonly key?: string | undefined;
}

interface LexicalScope {
  readonly parent?: LexicalScope;
  readonly names: Map<string, EffectBinding>;
}

const blockScopes = new Set([
  "BlockStatement",
  "SwitchStatement",
  "ForStatement",
  "ForInStatement",
  "ForOfStatement",
  "CatchClause",
  "ClassExpression",
]);

const effectBindings = (
  root: Node | undefined,
  deps: {
    readonly ownsVars: (node: Node) => boolean;
    readonly targetsOf: (target: unknown) => ReadonlyArray<Node>;
    readonly wrappers: ReadonlySet<string>;
    readonly keyOf: KeyOfFn;
  }
): ((node: Node) => EffectBinding | undefined) => {
  const locations = new Map<Node, LexicalScope>();
  const visit = (
    node: Node,
    outer: LexicalScope,
    owner: LexicalScope
  ): void => {
    if (node["declare"] === true) return;
    const type = text(node, "type") ?? "";
    const fn = deps.ownsVars(node);
    const scope =
      fn || blockScopes.has(type)
        ? { parent: outer, names: new Map<string, EffectBinding>() }
        : outer;
    const vars = fn ? scope : owner;
    const bind = (
      target: unknown,
      dest: LexicalScope,
      binding: EffectBinding = {}
    ) => {
      for (const leaf of deps.targetsOf(target)) {
        const name = text(leaf, "name");
        if (name !== undefined) dest.names.set(name, binding);
      }
    };
    if (type === "Identifier") locations.set(node, scope);
    if (type === "FunctionDeclaration" || type === "ClassDeclaration")
      bind(node["id"], outer);
    if (type === "FunctionExpression" || type === "ClassExpression")
      bind(node["id"], scope);
    if (fn) for (const param of list(node["params"])) bind(param, scope);
    if (type === "CatchClause") bind(node["param"], scope);
    if (type === "VariableDeclaration") {
      const dest = node["kind"] === "var" ? vars : scope;
      for (const decl of list(node["declarations"])) {
        if (!isNode(decl)) continue;
        const id = unwrap(decl["id"], deps.wrappers);
        const init = unwrap(decl["init"], deps.wrappers);
        if (id === undefined) continue;
        if (id["type"] === "Identifier") bind(id, dest, { init });
        else {
          bind(id, dest);
          for (const prop of list(id["properties"])) {
            if (!isNode(prop) || text(prop["value"], "type") !== "Identifier")
              continue;
            const key = deps.keyOf(prop["key"], prop["computed"] === true);
            if (key !== undefined) bind(prop["value"], dest, { init, key });
          }
        }
      }
    }
    for (const child of TS_JS_WALKER_PRESET.adapter.childrenOf(node))
      visit(
        child.node,
        type === "SwitchStatement" && child.node === node["discriminant"]
          ? outer
          : scope,
        vars
      );
  };
  const global: LexicalScope = { names: new Map() };
  if (root !== undefined) visit(root, global, global);
  return (node: Node) => {
    const name = text(node, "name") ?? "";
    let scope = locations.get(node);
    while (scope !== undefined) {
      const binding = scope.names.get(name);
      if (binding !== undefined) return binding;
      scope = scope.parent;
    }
    return undefined;
  };
};

export interface ProvideFlags {
  readonly clockFixed: boolean;
  readonly randomFixed: boolean;
}

const mergeProvide = (a: ProvideFlags, b: ProvideFlags): ProvideFlags => ({
  clockFixed: a.clockFixed || b.clockFixed,
  randomFixed: a.randomFixed || b.randomFixed,
});

export const NO_PROVIDE: ProvideFlags = {
  clockFixed: false,
  randomFixed: false,
};

const isChainMatch = (chain: Chain, prefix: Chain, member: string): boolean =>
  chain.length === prefix.length + 1 &&
  startsWith(chain, prefix) &&
  chain[prefix.length] === member;

const isEffectMethod = (chain: Chain, name: string): boolean =>
  isChainMatch(chain, ["effect", "Effect"], name);

export const isPipeChain = (chain: Chain): boolean =>
  sameChain(chain, ["effect", "Function", "pipe"]) ||
  sameChain(chain, ["effect", "pipe"]);

export const isRunnerChain = (chain: Chain): boolean => {
  if (chain.length === 3 && chain[0] === "effect" && chain[1] === "Effect")
    return EFFECT_RUNNERS.has(chain[2] ?? "");
  return false;
};

export const isRunnerWithChain = (chain: Chain): boolean => {
  if (chain.length === 3 && chain[0] === "effect" && chain[1] === "Effect")
    return EFFECT_RUNNERS_WITH.has(chain[2] ?? "");
  return false;
};

export const makeProvidesHelpers = (deps: {
  readonly wrappers: ReadonlySet<string>;
  readonly resolveEff: (v: unknown) => Chains;
  readonly bindingOf: (node: Node) => EffectBinding | undefined;
}) => {
  const provisions = new Map<Node, ProvideFlags>();
  const providesFromExpr = (
    v: unknown,
    seen = new Set<Node>()
  ): ProvideFlags => {
    const node = unwrap(v, deps.wrappers);
    if (node === undefined || seen.has(node)) return NO_PROVIDE;
    seen.add(node);
    const t = text(node, "type") ?? "";
    if (t === "Identifier") {
      const chains = deps.resolveEff(node);
      const isClock = A.some(
        chains,
        (c) =>
          isChainMatch(c, ["effect", "Clock"], "Clock") ||
          isChainMatch(c, ["effect", "testing", "TestClock"], "layer") ||
          isChainMatch(c, ["effect", "testing", "TestClock"], "make") ||
          isChainMatch(c, ["effect", "TestClock"], "layer") ||
          isChainMatch(c, ["effect", "TestClock"], "make")
      );
      const isRand = A.some(chains, (c) =>
        isChainMatch(c, ["effect", "Random"], "Random")
      );
      if (isClock || isRand)
        return { clockFixed: isClock, randomFixed: isRand };
      const init = deps.bindingOf(node)?.init;
      if (init === undefined) return NO_PROVIDE;
      const known = provisions.get(init);
      if (known !== undefined) return known;
      const summary = providesFromExpr(init, seen);
      provisions.set(init, summary);
      return summary;
    }
    if (t === "MemberExpression") {
      const chains = deps.resolveEff(node);
      const isClock = A.some(
        chains,
        (c) =>
          isChainMatch(c, ["effect", "Clock"], "Clock") ||
          isChainMatch(c, ["effect", "testing", "TestClock"], "layer") ||
          isChainMatch(c, ["effect", "testing", "TestClock"], "make") ||
          isChainMatch(c, ["effect", "testing"], "TestClock") ||
          isChainMatch(c, ["effect", "TestClock"], "layer") ||
          isChainMatch(c, ["effect", "TestClock"], "make")
      );
      const isRand = A.some(chains, (c) =>
        isChainMatch(c, ["effect", "Random"], "Random")
      );
      return { clockFixed: isClock, randomFixed: isRand };
    }
    if (t === "CallExpression") {
      const calleeChains = deps.resolveEff(node["callee"]);
      if (
        A.some(
          calleeChains,
          (c) =>
            isChainMatch(c, ["effect", "testing", "TestClock"], "layer") ||
            isChainMatch(c, ["effect", "testing", "TestClock"], "make") ||
            isChainMatch(c, ["effect", "TestClock"], "layer") ||
            isChainMatch(c, ["effect", "TestClock"], "make")
        )
      )
        return { clockFixed: true, randomFixed: false };
      if (
        A.some(calleeChains, (c) =>
          isChainMatch(c, ["effect", "Random"], "withSeed")
        )
      )
        return { clockFixed: false, randomFixed: true };
      const args = list(node["arguments"]);
      let acc = NO_PROVIDE;
      for (const arg of args)
        acc = mergeProvide(acc, providesFromExpr(arg, seen));
      return acc;
    }
    if (t === "ArrayExpression") {
      let acc = NO_PROVIDE;
      for (const el of list(node["elements"]))
        acc = mergeProvide(acc, providesFromExpr(el, seen));
      return acc;
    }
    return NO_PROVIDE;
  };

  const provideEffectFromStage = (stage: Node): ProvideFlags => {
    if (stage["type"] !== "CallExpression") return NO_PROVIDE;
    const calleeChains = deps.resolveEff(stage["callee"]);
    const args = list(stage["arguments"]);
    if (
      A.some(calleeChains, (c) => isEffectMethod(c, "provide")) &&
      args.length >= 1
    ) {
      return providesFromExpr(args[args.length - 1]);
    }
    if (
      A.some(
        calleeChains,
        (c) =>
          isEffectMethod(c, "provideService") ||
          isEffectMethod(c, "provideServiceEffect")
      ) &&
      args.length >= 1
    ) {
      return providesFromExpr(args[0]);
    }
    if (
      A.some(calleeChains, (c) =>
        isChainMatch(c, ["effect", "Random"], "withSeed")
      )
    )
      return { clockFixed: false, randomFixed: true };
    return NO_PROVIDE;
  };

  return { provideEffectFromStage, providesFromExpr };
};

export const ndEffectBindOps = {
  collectEffectImportMap,
  collectsEffectImports,
  effectBindings,
  isChainMatch,
  isEffectMethod,
  mergeProvide,
};
