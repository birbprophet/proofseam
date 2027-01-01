import * as A from "effect/Array";

import { TS_JS_WALKER_PRESET } from "../ast-walker.ts";
import {
  EFFECT_COMBINATORS,
  type EffectBinding,
  EXTRA_RNG_CRYPTO_MEMBERS,
  isPipeChain,
  isRunnerChain,
  isRunnerWithChain,
  makeProvidesHelpers,
  ndEffectBindOps,
  NO_PROVIDE,
  type ProvideFlags,
} from "./effect-bindings.ts";
import {
  type Chain,
  type Chains,
  type HubDeps,
  type KeyOfFn,
  list,
  ndSharedOps,
  type Node,
  offsetOf,
} from "./shared.ts";

const {
  collectEffectImportMap,
  effectBindings,
  isChainMatch,
  isEffectMethod,
  mergeProvide,
} = ndEffectBindOps;
const { sameChain, text, unwrap } = ndSharedOps;

type Mode =
  | "run"
  | "value"
  | "thunk"
  | "callback"
  | "generator"
  | "returnEffect";

type BindingLookup = (node: Node) => EffectBinding | undefined;
type BindResolveFn = (bindingOf: BindingLookup) => BindingLookup;
type CheckServiceFn = (
  svc: string,
  mem: string,
  flags: ProvideFlags
) => boolean;

const runEffectAnalysis = (
  nodes: ReadonlyArray<Node>,
  baseResolve: (v: unknown) => Chains,
  hub: HubDeps,
  callbacks: {
    readonly bind: BindResolveFn;
    readonly check: CheckServiceFn;
    readonly ignore: (name: string, run: boolean) => boolean;
  }
): ReadonlyArray<number> => {
  const imports = collectEffectImportMap(nodes, hub.staticString, hub.keyOf);
  if (imports.size === 0) return [];
  const bindingOf = effectBindings(nodes[0], hub);
  return runEffectScan({
    baseResolve,
    bindingOf,
    checkServiceMember: callbacks.check,
    functions: hub.functions,
    globals: hub.globals,
    imports,
    isIgnoredEffectMethod: callbacks.ignore,
    keyOf: hub.keyOf,
    nodes,
    resolveBinding: callbacks.bind(bindingOf),
    wrappers: hub.wrappers,
  });
};

interface EffectScanDeps {
  readonly nodes: ReadonlyArray<Node>;
  readonly imports: ReadonlyMap<string, Chain>;
  readonly baseResolve: (v: unknown) => Chains;
  readonly bindingOf: BindingLookup;
  readonly resolveBinding: BindingLookup;
  readonly checkServiceMember: CheckServiceFn;
  readonly isIgnoredEffectMethod: (name: string, run: boolean) => boolean;
  readonly wrappers: ReadonlySet<string>;
  readonly globals: ReadonlySet<string>;
  readonly functions: ReadonlySet<string>;
  readonly keyOf: KeyOfFn;
}

const runEffectScan = (deps: EffectScanDeps): ReadonlyArray<number> => {
  const {
    baseResolve,
    bindingOf,
    checkServiceMember,
    functions,
    globals,
    imports,
    isIgnoredEffectMethod,
    keyOf,
    nodes,
    resolveBinding,
    wrappers,
  } = deps;
  const checkServiceChains = (
    node: Node,
    chains: Chains,
    flags: ProvideFlags,
    offsets: Array<number>
  ): boolean => {
    for (const c of chains) {
      if (c.length !== 3 || c[0] !== "effect") continue;
      if (checkServiceMember(c[1] ?? "", c[2] ?? "", flags)) {
        offsets.push(offsetOf(node));
        return true;
      }
    }
    return false;
  };
  const aliases = new Map<EffectBinding, Chains>();
  const resolveEff = (v: unknown): Chains => {
    const node = unwrap(v, wrappers);
    if (node === undefined) return [];
    const t = text(node, "type") ?? "";
    if (t === "Identifier") {
      const nm = text(node, "name") ?? "";
      const binding = resolveBinding(node);
      if (binding === undefined) {
        const imported = imports.get(nm);
        return imported === undefined ? [] : [imported];
      }
      const cached = aliases.get(binding);
      if (cached !== undefined) return cached;
      aliases.set(binding, []);
      const chains = resolveEff(binding.init);
      const key = binding.key;
      const result =
        key === undefined ? chains : A.map(chains, (chain) => [...chain, key]);
      aliases.set(binding, result);
      return result;
    }
    if (t === "MemberExpression") {
      const key = keyOf(node["property"], node["computed"] === true);
      if (key === undefined) return [];
      return A.flatMap(resolveEff(node["object"]), (c) => [[...c, key]]);
    }
    return [];
  };

  const { provideEffectFromStage, providesFromExpr } = makeProvidesHelpers({
    bindingOf,
    resolveEff,
    wrappers,
  });

  const offsets: Array<number> = [];

  const isGlobalFetch = (node: Node): boolean => {
    const t = text(node, "type") ?? "";
    if (t === "Identifier" && node["name"] === "fetch")
      return bindingOf(node) === undefined;
    if (t === "MemberExpression") {
      const obj = unwrap(node["object"], wrappers);
      const prop = keyOf(node["property"], node["computed"] === true);
      return (
        obj !== undefined &&
        obj["type"] === "Identifier" &&
        bindingOf(obj) === undefined &&
        globals.has(text(obj, "name") ?? "") &&
        prop === "fetch"
      );
    }
    return false;
  };

  const isProcessEnv = (node: Node): boolean => {
    if (node["type"] !== "MemberExpression") return false;
    const prop = keyOf(node["property"], node["computed"] === true);
    if (prop !== "env") return false;
    const chains = baseResolve(node["object"]);
    return A.some(chains, (c) => sameChain(c, ["process"]));
  };

  const isExtraCryptoRng = (node: Node): boolean => {
    if (node["type"] !== "MemberExpression") return false;
    const prop = keyOf(node["property"], node["computed"] === true);
    if (prop === undefined || !EXTRA_RNG_CRYPTO_MEMBERS.has(prop)) return false;
    const chains = baseResolve(node["object"]);
    return A.some(chains, (c) => sameChain(c, ["crypto"]));
  };

  const summaries = new Map<string, Set<Node>>();
  const scanBody = (
    root: unknown,
    flags: ProvideFlags,
    inInlineBody: boolean | "local",
    mode: Mode = "run"
  ): void => {
    const node = unwrap(root, wrappers);
    if (node === undefined || node["declare"] === true) return;
    const context =
      `${mode}:${String(inInlineBody)}:${String(flags.clockFixed)}:${String(flags.randomFixed)}`;
    let visited = summaries.get(context);
    if (visited === undefined) {
      visited = new Set<Node>();
      summaries.set(context, visited);
    }
    if (visited.has(node)) return;
    visited.add(node);
    const t = text(node, "type") ?? "";
    const reportIo = inInlineBody === true;
    const run = mode === "run";
    const scan = (child: unknown, next: Mode) =>
      scanBody(child, flags, inInlineBody, next);
    if (functions.has(t)) {
      if (mode === "value") return;
      const body = node["body"];
      const returns = mode === "callback" || mode === "run";
      const result =
        text(body, "type") === "BlockStatement" ? "returnEffect" : "run";
      scanBody(body, flags, inInlineBody, returns ? result : "value");
      return;
    }
    if (t === "YieldExpression" || t === "ReturnStatement") {
      scan(
        node["argument"],
        t === "YieldExpression" || mode === "returnEffect" ? "run" : "value"
      );
      return;
    }
    if (t === "VariableDeclarator") {
      scan(node["init"], "value");
      return;
    }
    if (t === "CallExpression") {
      const callee = unwrap(node["callee"], wrappers);
      const args = list(node["arguments"]);
      if (callee !== undefined) {
        const calleeChains = resolveEff(callee);
        if (A.some(calleeChains, isPipeChain) && args.length >= 1) {
          let curFlags = flags;
          for (let i = args.length - 1; i >= 1; i -= 1) {
            const stage = unwrap(args[i], wrappers);
            if (stage !== undefined) {
              curFlags = mergeProvide(curFlags, provideEffectFromStage(stage));
              scanBody(stage, curFlags, inInlineBody, mode);
            }
          }
          scanBody(args[0], curFlags, inInlineBody, mode);
          return;
        }
        if (
          callee["type"] === "MemberExpression" &&
          keyOf(callee["property"], callee["computed"] === true) === "pipe"
        ) {
          let curFlags = flags;
          for (let i = args.length - 1; i >= 0; i -= 1) {
            const stage = unwrap(args[i], wrappers);
            if (stage !== undefined) {
              curFlags = mergeProvide(curFlags, provideEffectFromStage(stage));
              scanBody(stage, curFlags, inInlineBody, mode);
            }
          }
          scanBody(callee["object"], curFlags, inInlineBody, mode);
          return;
        }
        if (
          A.some(calleeChains, (c) => isEffectMethod(c, "provide")) &&
          args.length >= 2
        ) {
          const next = mergeProvide(flags, providesFromExpr(args[1]));
          scanBody(args[0], next, inInlineBody, mode);
          return;
        }
        if (
          A.some(
            calleeChains,
            (c) =>
              isEffectMethod(c, "provideService") ||
              isEffectMethod(c, "provideServiceEffect")
          ) &&
          args.length >= 2
        ) {
          const next = mergeProvide(flags, providesFromExpr(args[1]));
          scanBody(args[0], next, inInlineBody, mode);
          return;
        }
        if (callee["type"] === "CallExpression") {
          const innerChains = resolveEff(callee["callee"]);
          if (
            A.some(innerChains, (c) =>
              isChainMatch(c, ["effect", "Random"], "withSeed")
            )
          ) {
            const next = mergeProvide(flags, {
              clockFixed: false,
              randomFixed: true,
            });
            for (const arg of args) scanBody(arg, next, inInlineBody, mode);
            return;
          }
          if (
            A.some(innerChains, (c) => isEffectMethod(c, "provide")) &&
            list(callee["arguments"]).length >= 1
          ) {
            const next = mergeProvide(
              flags,
              providesFromExpr(list(callee["arguments"])[0])
            );
            for (const arg of args) scanBody(arg, next, inInlineBody, mode);
            return;
          }
          if (
            A.some(
              innerChains,
              (c) =>
                isEffectMethod(c, "provideService") ||
                isEffectMethod(c, "provideServiceEffect")
            ) &&
            list(callee["arguments"]).length >= 1
          ) {
            const next = mergeProvide(
              flags,
              providesFromExpr(list(callee["arguments"])[0])
            );
            for (const arg of args) scanBody(arg, next, inInlineBody, mode);
            return;
          }
        }
        if (run && checkServiceChains(node, calleeChains, flags, offsets)) {
          for (const arg of args) scanBody(arg, flags, inInlineBody, mode);
          return;
        }
        if (
          reportIo &&
          A.some(calleeChains, (c) => c.length === 2 && c[0] === "fs")
        ) {
          offsets.push(offsetOf(node));
          for (const arg of args) scanBody(arg, flags, inInlineBody, mode);
          return;
        }
        if (reportIo && isGlobalFetch(callee)) {
          offsets.push(offsetOf(node));
          for (const arg of args) scanBody(arg, flags, inInlineBody, mode);
          return;
        }
        if (inInlineBody !== false && isExtraCryptoRng(callee)) {
          offsets.push(offsetOf(node));
          for (const arg of args) scanBody(arg, flags, inInlineBody, mode);
          return;
        }
        const method = calleeChains[0];
        if (method?.[0] === "effect" && method[1] === "Effect") {
          const name = method[2] ?? "";
          if (isIgnoredEffectMethod(name, run)) {
            for (const arg of args) scan(arg, "value");
            return;
          }
          if (EFFECT_COMBINATORS.has(name)) {
            for (const [index, arg] of args.entries()) {
              const callback = index > 0 || args.length === 1;
              let next: Mode = "run";
              if (name === "gen") next = "generator";
              else if (
                name === "sync" ||
                name === "try" ||
                name === "tryPromise" ||
                name === "promise" ||
                (name === "map" && callback)
              )
                next = "thunk";
              else if (
                name === "suspend" ||
                (callback &&
                  (name === "flatMap" ||
                    name === "tap" ||
                    name === "forEach" ||
                    name === "catchAll"))
              )
                next = "callback";
              else if (name === "forEach" && index === 0) next = "value";
              scanBody(
                arg,
                flags,
                inInlineBody === "local" ? "local" : true,
                next
              );
            }
            return;
          }
        }
        scan(callee, mode);
        for (const arg of args) scan(arg, mode);
        return;
      }
    }
    if (t === "MemberExpression") {
      const chains = resolveEff(node);
      if (run && checkServiceChains(node, chains, flags, offsets)) return;
      if (
        (reportIo && isProcessEnv(node)) ||
        (inInlineBody !== false && isExtraCryptoRng(node))
      ) {
        offsets.push(offsetOf(node));
        return;
      }
      scanBody(node["object"], flags, inInlineBody, mode);
      return;
    }
    if (t === "Identifier") {
      const chains = resolveEff(node);
      if (run && checkServiceChains(node, chains, flags, offsets)) return;
      if (inInlineBody !== false && isExtraCryptoRng(node)) {
        offsets.push(offsetOf(node));
        return;
      }
      const init = bindingOf(node)?.init;
      if (init !== undefined && mode !== "value")
        scanBody(init, flags, "local", mode);
      return;
    }
    for (const { node: child } of TS_JS_WALKER_PRESET.adapter.childrenOf(
      node
    )) {
      if (
        t === "Property" &&
        node["key"] === child &&
        node["computed"] !== true
      )
        continue;
      scan(child, mode);
    }
  };

  const inspectPipeline = (
    target: unknown,
    stages: ReadonlyArray<unknown>,
    initialFlags: ProvideFlags
  ) => {
    const lastStage = unwrap(stages.at(-1), wrappers);
    if (lastStage === undefined) return;
    let runnerFlags = initialFlags;
    let isRunner = false;
    if (A.some(resolveEff(lastStage), isRunnerChain)) {
      isRunner = true;
    } else if (
      lastStage["type"] === "CallExpression" &&
      A.some(resolveEff(lastStage["callee"]), isRunnerWithChain)
    ) {
      isRunner = true;
      runnerFlags = mergeProvide(
        runnerFlags,
        providesFromExpr(list(lastStage["arguments"])[0])
      );
    }
    if (!isRunner) return;
    let curFlags = runnerFlags;
    for (let i = stages.length - 2; i >= 0; i -= 1) {
      const stage = unwrap(stages[i], wrappers);
      if (stage !== undefined) {
        curFlags = mergeProvide(curFlags, provideEffectFromStage(stage));
        scanBody(stage, curFlags, false);
      }
    }
    scanBody(target, curFlags, false);
  };

  for (const node of nodes) {
    if (node["type"] !== "CallExpression") continue;
    const callee = unwrap(node["callee"], wrappers);
    const args = list(node["arguments"]);
    if (callee === undefined) continue;
    const calleeChains = resolveEff(callee);
    if (A.some(calleeChains, isRunnerChain) && args.length >= 1) {
      scanBody(args[0], NO_PROVIDE, false);
      continue;
    }
    if (
      callee["type"] === "CallExpression" &&
      A.some(resolveEff(callee["callee"]), isRunnerWithChain) &&
      args.length >= 1
    ) {
      const svcFlags = providesFromExpr(list(callee["arguments"])[0]);
      scanBody(args[0], svcFlags, false);
      continue;
    }
    if (A.some(calleeChains, isPipeChain) && args.length >= 2) {
      inspectPipeline(args[0], args.slice(1), NO_PROVIDE);
      continue;
    }
    if (
      callee["type"] === "MemberExpression" &&
      keyOf(callee["property"], callee["computed"] === true) === "pipe" &&
      args.length >= 1
    ) {
      inspectPipeline(callee["object"], args, NO_PROVIDE);
    }
  }
  return offsets;
};

export const ndEffectRunOps = { runEffectAnalysis };
