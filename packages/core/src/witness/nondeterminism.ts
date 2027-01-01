import * as A from "effect/Array";
import { dual } from "effect/Function";

import * as E from "./nondeterminism/effect-bindings.ts";
import { ndEffectRunOps } from "./nondeterminism/effect-runners.ts";
import * as S from "./nondeterminism/shared.ts";

export type { NondeterminismAnalysis } from "./nondeterminism/shared.ts";

const O = S.ndSharedOps;
const { DATE_INVOKE_METHODS, isLoaderName, isNode, list, LOADER, offsetOf } = S;
const { isDateTarget, sameChain, text } = O;
const { CLOCK_MEMBERS, DATETIME_UNSAFE_MEMBERS, RANDOM_MEMBERS } = E;

const NAMED_SOURCES: S.Chains = [
  ["Date", "now"],
  ["Math", "random"],
  ["performance", "now"],
  ["performance", "timeOrigin"],
  ["process", "hrtime"],
  ["crypto", "randomUUID"],
  ["crypto", "getRandomValues"],
  ["crypto", "randomInt"],
  ["crypto", "randomFillSync"],
  ["crypto", "randomFill"],
  ["crypto", "generateKeySync"],
];
const TRACKED: S.Chains = [
  ...NAMED_SOURCES,
  ["perf_hooks", "performance"],
  [LOADER],
  ["module", "createRequire"],
  ["process", "getBuiltinModule"],
  ["Reflect", "construct"],
  ["Reflect", "apply"],
  ["Date", "bind"],
  ["Date", "call"],
  ["Date", "apply"],
];
const GLOBALS = new Set(["globalThis", "window", "self", "global"]);
const MODULES = new Map([
  ["crypto", "crypto"],
  ["node:crypto", "crypto"],
  ["perf_hooks", "perf_hooks"],
  ["node:perf_hooks", "perf_hooks"],
  ["process", "process"],
  ["node:process", "process"],
  ["module", "module"],
  ["node:module", "module"],
]);
const WRAPPERS = new Set([
  "ParenthesizedExpression",
  "ChainExpression",
  "TSAsExpression",
  "TSSatisfiesExpression",
  "TSNonNullExpression",
  ...S.EXTRA_WRAPPERS,
]);
const LOGICAL_ASSIGNMENTS = new Set(["??=", "||=", "&&="]);

const distinct = (chains: S.Chains) => A.dedupeWith(chains, sameChain);
const { isSource, withoutSources } = S.makeChainPreds(NAMED_SOURCES);
const isStaticNonStringKey = (v: unknown) =>
  O.isStaticNonStringKey(v, WRAPPERS);
const isFixedDateArgList = (v: unknown) => O.isFixedDateArgList(v, WRAPPERS);

const extend = (chain: S.Chain, key: string): S.Chains => {
  const [root] = chain;
  if (root === undefined && GLOBALS.has(key)) return [[]];
  if (
    chain.length === 1 &&
    (key === "default" ||
      (root === "crypto" && key === "webcrypto") ||
      (root === "module" && key === "Module"))
  )
    return [chain];
  const next =
    (root === "perf_hooks" && key === "performance") ||
    (root === "module" && key === LOADER)
      ? [key]
      : [...chain, key];
  return A.some(TRACKED, (s) => O.startsWith(s, next)) ? [next] : [];
};

const staticString = (v: unknown): string | undefined => {
  if (!isNode(v)) return undefined;
  if (WRAPPERS.has(text(v, "type") ?? "")) return staticString(v["expression"]);
  if (v["type"] === "Literal") return text(v, "value");
  if (S.isBinaryAdd(v)) {
    const left = staticString(v["left"]);
    return O.addRight(left, () => staticString(v["right"]));
  }
  if (v["type"] !== "TemplateLiteral") return undefined;
  if (list(v["expressions"]).length === 0) {
    const [quasi] = list(v["quasis"]);
    return isNode(quasi) ? text(quasi["value"], "cooked") : undefined;
  }
  return O.joinTemplate(v, (expressions, i) => {
    const part = staticString(expressions[i]);
    return part;
  });
};

const resolveString = (v: unknown, consts?: S.Consts): string | undefined => {
  if (consts === undefined || consts.size === 0) return staticString(v);
  if (!isNode(v)) return undefined;
  if (WRAPPERS.has(S.nodeType(v)))
    return resolveString(v["expression"], consts);
  if (v["type"] === "Identifier") {
    const name = text(v, "name");
    return name === undefined ? undefined : consts.get(name);
  }
  if (S.isBinaryAdd(v)) {
    const left = resolveString(v["left"], consts);
    return O.addRight(left, () => resolveString(v["right"], consts));
  }
  if (S.isNonEmptyTemplate(v))
    return O.joinTemplate(v, (expressions, i) => {
      const part = resolveString(expressions[i], consts);
      return part;
    });
  return staticString(v);
};

const makeKeyOf = (consts?: S.Consts) => (v: unknown, computed: boolean) =>
  !computed && text(v, "type") === "Identifier"
    ? text(v, "name")
    : resolveString(v, consts);
const keyOf = makeKeyOf();

const walkJsNodes = (
  root: unknown,
  isClosed: (n: S.Node) => boolean = () => false
) => {
  const out: Array<S.Node> = [];
  const unhandled = O.walkJsRoot(
    root,
    (v, cont) => {
      if (!isNode(v) || v["declare"] === true) return;
      out.push(v);
      if (isClosed(v)) return;
      cont();
    },
    (result, unhandled) => {
      for (const item of result.unhandled) unhandled.push(item);
    }
  );
  return { nodes: out, unhandled };
};

const collectNodes = (root: unknown, isClosed?: (n: S.Node) => boolean) =>
  walkJsNodes(root, isClosed).nodes;

const targetsOf = (target: unknown): S.Nodes => {
  if (!isNode(target)) return [];
  const type = S.nodeType(target);
  if (WRAPPERS.has(type)) return targetsOf(target["expression"]);
  if (type === "AssignmentPattern") return targetsOf(target["left"]);
  if (type === "RestElement") return targetsOf(target["argument"]);
  if (type === "TSParameterProperty") return targetsOf(target["parameter"]);
  if (type === "ArrayPattern")
    return A.flatMap(list(target["elements"]), targetsOf);
  if (type === "ObjectPattern")
    return A.flatMap(list(target["properties"]), (property) =>
      targetsOf(
        isNode(property) && property["type"] !== "RestElement"
          ? property["value"]
          : property
      )
    );
  return [target];
};

const FUNCTIONS = new Set([
  "FunctionDeclaration",
  "FunctionExpression",
  "ArrowFunctionExpression",
]);
const ownsVars = (node: S.Node) => {
  const type = S.nodeType(node);
  return (
    FUNCTIONS.has(type) || type === "StaticBlock" || type === "TSModuleBlock"
  );
};
const bindsLoader = (t: unknown) =>
  A.some(targetsOf(t), (leaf) => text(leaf, "name") === LOADER);
const variablesBindLoader = (v: unknown, hoisted: boolean) =>
  isNode(v) &&
  v["type"] === "VariableDeclaration" &&
  (v["kind"] === "var") === hoisted &&
  A.some(list(v["declarations"]), (d) => isNode(d) && bindsLoader(d["id"]));
const statementBindsLoader = (v: unknown): boolean => {
  if (!isNode(v) || v["declare"] === true) return false;
  switch (S.nodeType(v)) {
    case "ExportNamedDeclaration":
    case "ExportDefaultDeclaration":
      return statementBindsLoader(v["declaration"]);
    case "FunctionDeclaration":
    case "ClassDeclaration":
      return bindsLoader(v["id"]);
    case "TSImportEqualsDeclaration":
      return v["importKind"] !== "type" && bindsLoader(v["id"]);
    case "ImportDeclaration":
      return (
        v["importKind"] !== "type" &&
        A.some(
          list(v["specifiers"]),
          (specifier) =>
            isNode(specifier) &&
            specifier["importKind"] !== "type" &&
            bindsLoader(specifier["local"])
        )
      );
    default:
      return variablesBindLoader(v, false);
  }
};
const bindsLoaderInScope = (node: S.Node) => {
  switch (S.nodeType(node)) {
    case "Program":
    case "BlockStatement":
    case "StaticBlock":
    case "TSModuleBlock":
      return A.some(list(node["body"]), statementBindsLoader);
    case "SwitchStatement":
      return A.some(S.caseConsequents(node), statementBindsLoader);
    case "FunctionExpression":
      return (
        bindsLoader(node["id"]) || A.some(list(node["params"]), bindsLoader)
      );
    case "FunctionDeclaration":
    case "ArrowFunctionExpression":
      return O.anyParam(node, bindsLoader);
    case "ClassExpression":
      return bindsLoader(node["id"]);
    case "CatchClause":
      return bindsLoader(node["param"]);
    case "ForStatement":
      return variablesBindLoader(node["init"], false);
    case "ForOfStatement":
    case "ForInStatement":
      return variablesBindLoader(node["left"], false);
    default:
      return false;
  }
};
const replacedLoaderRegions = (program: S.Node) => {
  const body = list(program["body"]);
  return A.flatMap(body, (statement, i) => {
    const exported = S.declOf(statement);
    const decl = isNode(exported) ? exported : statement;
    if (!isNode(decl)) return [];
    const declared = list(decl["declarations"]);
    return A.flatMap(declared, (d, j) =>
      isNode(d) &&
      isNode(d["init"]) &&
      bindsLoader(d["id"]) &&
      !A.some(collectNodes(d["init"]), isLoaderName)
        ? [[...declared.slice(j + 1), ...body.slice(i + 1)]]
        : []
    );
  });
};
const shadowedRegions = (node: S.Node) => {
  const hoists = O.hasHoisted(
    node,
    ownsVars,
    collectNodes,
    variablesBindLoader
  );
  return [
    ...(node["type"] === "Program" ? replacedLoaderRegions(node) : []),
    ...(hoists ? [node["body"]] : []),
    ...(bindsLoaderInScope(node) ? [node["cases"] ?? node] : []),
  ];
};
const shadowedLoaders = (nodes: S.Nodes) =>
  new Set(
    A.filter(
      A.some(nodes, isLoaderName)
        ? A.flatMap(A.flatMap(nodes, shadowedRegions), (r) => collectNodes(r))
        : [],
      isLoaderName
    )
  );

const makeResolver = (
  aliases: S.AliasMap,
  shadowed: S.NodeSet,
  consts?: S.Consts
) => {
  const rk = makeKeyOf(consts);
  const moduleChains = O.makeModuleChains(MODULES, resolveString, consts);
  const resolve = (v: unknown): S.Chains => distinct(alt(v));
  const alt = (v: unknown): S.Chains => {
    if (!isNode(v)) return [];
    const type = S.nodeType(v);
    if (WRAPPERS.has(type)) return resolve(v["expression"]);
    switch (type) {
      case "Identifier": {
        const name = text(v, "name") ?? "";
        return [
          ...(shadowed.has(v) ? [] : extend([], name)),
          ...(aliases.get(name) ?? []),
        ];
      }
      case "MemberExpression":
        return O.resolveMember(v, rk, resolve, extend);
      case "TSQualifiedName":
        return O.withKey(rk(v["right"], false), (key) =>
          A.flatMap(resolve(v["left"]), (chain) => extend(chain, key))
        );
      case "SequenceExpression":
        return resolve(list(v["expressions"]).at(-1));
      case "ConditionalExpression":
        return [...resolve(v["consequent"]), ...resolve(v["alternate"])];
      case "LogicalExpression":
        return [...resolve(v["left"]), ...resolve(v["right"])];
      case "AssignmentExpression":
        return [
          ...(LOGICAL_ASSIGNMENTS.has(text(v, "operator") ?? "")
            ? resolve(v["left"])
            : []),
          ...resolve(v["right"]),
        ];
      case "AwaitExpression":
        return resolve(v["argument"]);
      case "TSExternalModuleReference":
        return moduleChains(v["expression"]);
      case "ImportExpression":
        return moduleChains(v["source"]);
      case "CallExpression": {
        const loaded = moduleChains(list(v["arguments"])[0]);
        return A.flatMap(resolve(v["callee"]), ([root, key]) => {
          if (root === LOADER || key === "getBuiltinModule") return loaded;
          return key === "createRequire" ? [[LOADER]] : [];
        });
      }
      default:
        return [];
    }
  };
  return resolve;
};

const bindingsOf = (node: S.Node, resolve: S.Res, consts?: S.Consts) => {
  const rk = makeKeyOf(consts);
  const mc = O.makeModuleChains(MODULES, resolveString, consts);
  const held = (v: unknown) => withoutSources(resolve(v));
  switch (S.nodeType(node)) {
    case "VariableDeclarator":
      return [{ pattern: node["id"], chains: held(node["init"]) }];
    case "AssignmentExpression":
    case "AssignmentPattern":
      return [{ pattern: node["left"], chains: held(node["right"]) }];
    case "TSImportEqualsDeclaration":
      if (node["importKind"] === "type") return [];
      return [
        { pattern: node["id"], chains: resolve(node["moduleReference"]) },
      ];
    case "ImportDeclaration": {
      const chains = mc(node["source"]);
      if (node["importKind"] === "type") return [];
      return A.flatMap(list(node["specifiers"]), (specifier) => {
        if (!isNode(specifier) || specifier["importKind"] === "type") return [];
        const imported = rk(specifier["imported"], false);
        return [
          {
            pattern: specifier["local"],
            chains:
              imported === undefined
                ? chains
                : A.flatMap(chains, (c) => extend(c, imported)),
          },
        ];
      });
    }
    case "ExportNamedDeclaration": {
      const chains = mc(node["source"]);
      if (node["exportKind"] === "type") return [];
      return A.flatMap(list(node["specifiers"]), (specifier) => {
        const local = O.specLocal(specifier, rk);
        return !isNode(specifier) ||
          specifier["exportKind"] === "type" ||
          local === undefined
          ? []
          : [
              {
                pattern: specifier,
                chains: A.flatMap(chains, (chain) => extend(chain, local)),
              },
            ];
      });
    }
    default:
      return [];
  }
};

const spread = (binding: S.Binding, bind: S.BindFn): void => {
  const { pattern } = binding;
  if (!isNode(pattern) || binding.chains.length === 0) return;
  bind(pattern, binding.chains);
  const chains = withoutSources(binding.chains);
  const type = S.nodeType(pattern);
  if (WRAPPERS.has(type))
    spread({ pattern: pattern["expression"], chains }, bind);
  else if (type === "AssignmentPattern")
    spread({ pattern: pattern["left"], chains }, bind);
  else if (type === "ObjectPattern")
    O.forObjectProps(pattern, (property) => {
      if (property["type"] === "RestElement") {
        spread({ pattern: property["argument"], chains }, bind);
        return;
      }
      const key = O.propKey(property, bind, keyOf);
      if (key !== undefined)
        spread(
          {
            pattern: property["value"],
            chains: A.flatMap(chains, (chain) => extend(chain, key)),
          },
          bind
        );
      else if (O.isUnresolvedProp(property, chains, WRAPPERS))
        bind.onUnresolved?.(property);
    });
};

const aliasesOf = (nodes: S.Nodes, shadowed: S.NodeSet, consts: S.Consts) => {
  const aliases = new Map<string, S.Chains>();
  const resolve = makeResolver(aliases, shadowed, consts);
  const rk = makeKeyOf(consts);
  let grew = true;
  while (grew) {
    grew = false;
    for (const node of nodes)
      for (const b of bindingsOf(node, resolve, consts))
        spread(
          b,
          O.makeBind((p, cs) => {
            const h = O.nextFresh(aliases, p, cs, withoutSources, distinct);
            if (h === undefined) return;
            const [name, known, fresh] = h;
            if (fresh.length === 0) return;
            aliases.set(name, [...known, ...fresh]);
            grew = true;
          }, rk)
        );
  }
  return aliases;
};

const readsWallClock = (node: S.Node, resolve: S.Res) => {
  const built = node["type"] === "NewExpression";
  if (!built && node["type"] !== "CallExpression") return false;
  const callee = resolve(node["callee"]);
  if (
    A.some(callee, (chain) => sameChain(chain, ["Date"])) &&
    (!built ||
      A.every(
        list(node["arguments"]),
        (arg) => text(arg, "type") === "SpreadElement"
      ))
  )
    return true;
  if (built) return false;
  if (
    O.isDateMethod(callee, (chain) => DATE_INVOKE_METHODS.has(chain[1] ?? ""))
  )
    return true;
  const [target, argList] = list(node["arguments"]);
  if (O.isReflectMethod(callee, "construct"))
    return isDateTarget(target, resolve) && !isFixedDateArgList(argList);
  if (O.isReflectMethod(callee, "apply")) return isDateTarget(target, resolve);
  return false;
};

const hasUnresolvedComputedMember = (
  node: S.Node,
  resolve: S.Res,
  rk: S.KeyOfFn,
  written: S.NodeSet
) => {
  const ok = O.isComputedMember(node, written, rk);
  return (
    ok &&
    !isStaticNonStringKey(node["property"]) &&
    resolve(node["object"]).length > 0
  );
};

const writtenMembers = (nodes: S.Nodes) => {
  const written = new Set<S.Node>();
  for (const node of nodes)
    if (
      (node["type"] === "AssignmentExpression" && node["operator"] === "=") ||
      node["type"] === "ForOfStatement" ||
      node["type"] === "ForInStatement"
    )
      O.addWrittenMembers(written, targetsOf(node["left"]));
  return written;
};

const collectsEffectImports = (nodes: S.Nodes) =>
  E.ndEffectBindOps.collectsEffectImports(nodes, staticString);

const analyzeEffectRunners = (nodes: S.Nodes, baseResolve: S.Res) => {
  if (!collectsEffectImports(nodes)) return [];
  return ndEffectRunOps.runEffectAnalysis(nodes, baseResolve, hub, {
    bind: (bindingOf) => (node) => {
      const binding = bindingOf(node);
      return binding;
    },
    check: (svc, mem, flags) => {
      if (svc === "Clock" && CLOCK_MEMBERS.has(mem) && !flags.clockFixed)
        return true;
      if (
        svc === "DateTime" &&
        (DATETIME_UNSAFE_MEMBERS.has(mem) ||
          (E.DATETIME_CLOCK_MEMBERS.has(mem) && !flags.clockFixed))
      )
        return true;
      if (svc === "Random" && RANDOM_MEMBERS.has(mem) && !flags.randomFixed)
        return true;
      return false;
    },
    ignore: (name, run) =>
      name === "cached" || name === "succeed" || name === "fail" || !run,
  });
};

const hasNondeterminismPotentialImpl = (
  nodes: ReadonlySet<string>,
  hasComputed = false
) =>
  hasComputed ||
  nodes.has("Date") ||
  nodes.has("Reflect") ||
  nodes.has("globalThis") ||
  O.hasAny(nodes, S.GLOBAL_OTHER) ||
  (nodes.has("Math") && nodes.has("random")) ||
  (O.hasAny(nodes, S.PERF_MODS) &&
    (nodes.has("now") || nodes.has("timeOrigin"))) ||
  (O.hasAny(nodes, S.PROC_MODS) && nodes.has("hrtime")) ||
  (O.hasAny(nodes, S.CRYPTO_MODS) &&
    (O.hasAny(nodes, S.CRYPTO_OTHER) ||
      nodes.has("randomInt") ||
      nodes.has("generateKeySync"))) ||
  O.hasAny(nodes, E.EFFECT_RUNNER_NAMES);

export const hasNondeterminismPotential: {
  (hasComputed?: boolean): (nodes: ReadonlySet<string>) => boolean;
  (nodes: ReadonlySet<string>, hasComputed?: boolean): boolean;
} = dual(
  (args) => typeof args[0] === "object" && args[0] !== null,
  hasNondeterminismPotentialImpl
);

const hub: S.HubDeps = {
  aliasesOf,
  analyzeEffectRunners,
  bindingsOf,
  collectNodes,
  functions: FUNCTIONS,
  globals: GLOBALS,
  hasPotential: hasNondeterminismPotential,
  keyOf,
  makeKeyOf,
  makeResolver,
  ownsVars,
  resolveString,
  shadowedLoaders,
  spread,
  staticString,
  targetsOf,
  wrappers: WRAPPERS,
  writtenMembers,
};

export const collectAliases = (program: unknown): S.AliasMap =>
  S.ndSharedOps.collectAliasesFor(program, hub);

export const analyzeNondeterminism = (
  program: unknown
): S.NondeterminismAnalysis => {
  const { nodes, unhandled } = walkJsNodes(program);
  const unhandledOffsets = A.map(unhandled, (u) => u.start ?? 0);
  const onNode: S.NodeCheck = (node, resolve, resolveKey, written, offsets) => {
    if (
      readsWallClock(node, resolve) ||
      (node["type"] === "MemberExpression" &&
        !written.has(node) &&
        A.some(resolve(node), isSource)) ||
      hasUnresolvedComputedMember(node, resolve, resolveKey, written)
    )
      offsets.push(offsetOf(node));
  };
  return O.runPotentialAndScan(
    nodes,
    unhandled,
    unhandledOffsets,
    hub,
    onNode,
    (pattern, chains, offsets) => {
      if (A.some(chains, isSource)) offsets.push(offsetOf(pattern));
    }
  );
};

export const nondeterminismOffsets = (
  program: unknown
): ReadonlyArray<number> => analyzeNondeterminism(program).offsets;
