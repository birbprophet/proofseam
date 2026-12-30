import * as A from "effect/Array";
import * as Rec from "effect/Record";

import {
  type AstWalkControl,
  classifyWithPreset,
  type JsNode,
  TS_JS_WALKER_PRESET,
  type UnhandledAstNode,
  walkAst,
} from "./ast-walker.ts";

type Node = Record<string, unknown>;
type Chain = ReadonlyArray<string>;
type Chains = ReadonlyArray<Chain>;

const NAMED_SOURCES: Chains = [
  ["Date", "now"],
  ["Math", "random"],
  ["performance", "now"],
  ["process", "hrtime"],
  ["crypto", "randomUUID"],
  ["crypto", "getRandomValues"],
];
const LOADER = "require";
const TRACKED: Chains = [
  ...NAMED_SOURCES,
  ["perf_hooks", "performance"],
  [LOADER],
  ["module", "createRequire"],
  ["process", "getBuiltinModule"],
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
  "TSTypeAssertion",
  "TSInstantiationExpression",
]);

const LOGICAL_ASSIGNMENTS = new Set(["??=", "||=", "&&="]);

const isNode = (v: unknown): v is Node =>
  typeof v === "object" && v !== null && !A.isArray(v);
const text = (v: unknown, key: string): string | undefined => {
  const value = isNode(v) ? v[key] : undefined;
  return typeof value === "string" ? value : undefined;
};
const list = (v: unknown): ReadonlyArray<unknown> => (A.isArray(v) ? v : []);
const startsWith = (chain: Chain, prefix: Chain): boolean =>
  prefix.length <= chain.length &&
  A.every(prefix, (part, i) => chain[i] === part);
const sameChain = (a: Chain, b: Chain): boolean =>
  a.length === b.length && startsWith(a, b);
const distinct = (chains: Chains): Chains => A.dedupeWith(chains, sameChain);
const isSource = (chain: Chain): boolean =>
  A.some(NAMED_SOURCES, (source) => sameChain(source, chain));
const withoutSources = (chains: Chains): Chains =>
  A.filter(chains, (chain) => !isSource(chain));
const isTracked = (chain: Chain): boolean =>
  A.some(TRACKED, (source) => startsWith(source, chain));

const extend = (chain: Chain, key: string): Chains => {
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
  return isTracked(next) ? [next] : [];
};

const staticString = (v: unknown): string | undefined => {
  if (!isNode(v)) return undefined;
  if (WRAPPERS.has(text(v, "type") ?? "")) return staticString(v["expression"]);
  if (v["type"] === "Literal") return text(v, "value");
  if (v["type"] !== "TemplateLiteral" || list(v["expressions"]).length > 0)
    return undefined;
  const [quasi] = list(v["quasis"]);
  return isNode(quasi) ? text(quasi["value"], "cooked") : undefined;
};
const keyOf = (v: unknown, computed: boolean): string | undefined =>
  !computed && text(v, "type") === "Identifier"
    ? text(v, "name")
    : staticString(v);
const moduleChains = (specifier: unknown): Chains => {
  const name = MODULES.get(staticString(specifier) ?? "");
  return name === undefined ? [] : [[name]];
};

const NONDETERMINISM_CLASSIFICATION = classifyWithPreset({
  extraProvenInert: ["Import"],
  handled: [
    ...TS_JS_WALKER_PRESET.traverseChildren,
    "ExportDefaultSpecifier",
    "ExportNamespaceSpecifier",
    "ExportSpecifier",
    "ImportDefaultSpecifier",
    "ImportNamespaceSpecifier",
    "ImportSpecifier",
    "TSExternalModuleReference",
    "TSImportEqualsDeclaration",
    "TSQualifiedName",
    "TemplateElement",
  ],
  preset: TS_JS_WALKER_PRESET,
});

const walkJsNodes = (
  root: unknown,
  isClosed: (node: Node) => boolean = () => false
): {
  readonly nodes: ReadonlyArray<Node>;
  readonly unhandled: ReadonlyArray<UnhandledAstNode<JsNode>>;
} => {
  const out: Array<Node> = [];
  const unhandled: Array<UnhandledAstNode<JsNode>> = [];
  const inspect = (v: unknown): AstWalkControl => {
    let control: AstWalkControl = "stop";
    const step = (): void => {
      if (!isNode(v) || v["declare"] === true) return;
      out.push(v);
      if (isClosed(v)) return;
      control = "continue";
    };
    step();
    return control;
  };
  const walk = (v: unknown): void => {
    if (A.isArray(v)) {
      for (let i = 0; i < v.length; i += 1) walk(v[i]);
      return;
    }
    if (!isNode(v)) return;
    const result = walkAst({
      adapter: TS_JS_WALKER_PRESET.adapter,
      classification: NONDETERMINISM_CLASSIFICATION,
      onHandled: inspect,
      root: v,
    });
    for (const item of result.unhandled) unhandled.push(item);
  };
  walk(root);
  return { nodes: out, unhandled };
};

const collectNodes = (
  root: unknown,
  isClosed: (node: Node) => boolean = () => false
): ReadonlyArray<Node> => walkJsNodes(root, isClosed).nodes;

const targetsOf = (target: unknown): ReadonlyArray<Node> => {
  if (!isNode(target)) return [];
  const type = text(target, "type") ?? "";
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
const ownsVars = (node: Node): boolean => {
  const type = text(node, "type") ?? "";
  return (
    FUNCTIONS.has(type) || type === "StaticBlock" || type === "TSModuleBlock"
  );
};
const isLoaderName = (node: Node): boolean =>
  node["type"] === "Identifier" && node["name"] === LOADER;
const bindsLoader = (target: unknown): boolean =>
  A.some(targetsOf(target), (leaf) => text(leaf, "name") === LOADER);
const variablesBindLoader = (v: unknown, hoisted: boolean): boolean =>
  isNode(v) &&
  v["type"] === "VariableDeclaration" &&
  (v["kind"] === "var") === hoisted &&
  A.some(list(v["declarations"]), (d) => isNode(d) && bindsLoader(d["id"]));
const statementBindsLoader = (v: unknown): boolean => {
  if (!isNode(v) || v["declare"] === true) return false;
  switch (v["type"]) {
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
const bindsLoaderInScope = (node: Node): boolean => {
  switch (node["type"]) {
    case "Program":
    case "BlockStatement":
    case "StaticBlock":
    case "TSModuleBlock":
      return A.some(list(node["body"]), statementBindsLoader);
    case "SwitchStatement":
      return A.some(
        A.flatMap(list(node["cases"]), (branch) =>
          isNode(branch) ? list(branch["consequent"]) : []
        ),
        statementBindsLoader
      );
    case "FunctionExpression":
      return (
        bindsLoader(node["id"]) || A.some(list(node["params"]), bindsLoader)
      );
    case "FunctionDeclaration":
    case "ArrowFunctionExpression":
      return A.some(list(node["params"]), bindsLoader);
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
const replacedLoaderRegions = (program: Node): ReadonlyArray<unknown> => {
  const body = list(program["body"]);
  return A.flatMap(body, (statement, i) => {
    const exported = isNode(statement) ? statement["declaration"] : undefined;
    const declaration = isNode(exported) ? exported : statement;
    if (!isNode(declaration)) return [];
    const declared = list(declaration["declarations"]);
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
const shadowedRegions = (node: Node): ReadonlyArray<unknown> => {
  const hoists =
    ownsVars(node) &&
    A.some(collectNodes(node["body"], ownsVars), (v) =>
      variablesBindLoader(v, true)
    );
  return [
    ...(node["type"] === "Program" ? replacedLoaderRegions(node) : []),
    ...(hoists ? [node["body"]] : []),
    ...(bindsLoaderInScope(node) ? [node["cases"] ?? node] : []),
  ];
};
const shadowedLoaders = (nodes: ReadonlyArray<Node>): ReadonlySet<Node> =>
  new Set(
    A.filter(
      A.some(nodes, isLoaderName)
        ? A.flatMap(A.flatMap(nodes, shadowedRegions), (region) =>
            collectNodes(region)
          )
        : [],
      isLoaderName
    )
  );

const makeResolver = (
  aliases: ReadonlyMap<string, Chains>,
  shadowed: ReadonlySet<Node>
) => {
  const resolve = (v: unknown): Chains => distinct(alternatives(v));
  const alternatives = (v: unknown): Chains => {
    if (!isNode(v)) return [];
    const type = text(v, "type") ?? "";
    if (WRAPPERS.has(type)) return resolve(v["expression"]);
    switch (type) {
      case "Identifier": {
        const name = text(v, "name") ?? "";
        return [
          ...(shadowed.has(v) ? [] : extend([], name)),
          ...(aliases.get(name) ?? []),
        ];
      }
      case "MemberExpression": {
        const key = keyOf(v["property"], v["computed"] === true);
        return key === undefined
          ? []
          : A.flatMap(resolve(v["object"]), (chain) => extend(chain, key));
      }
      case "TSQualifiedName": {
        const key = keyOf(v["right"], false);
        return key === undefined
          ? []
          : A.flatMap(resolve(v["left"]), (chain) => extend(chain, key));
      }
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

interface Binding {
  readonly pattern: unknown;
  readonly chains: Chains;
}

const bindingsOf = (
  node: Node,
  resolve: (v: unknown) => Chains
): ReadonlyArray<Binding> => {
  const held = (v: unknown): Chains => withoutSources(resolve(v));
  switch (node["type"]) {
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
      const chains = moduleChains(node["source"]);
      if (node["importKind"] === "type") return [];
      return A.flatMap(list(node["specifiers"]), (specifier) => {
        if (!isNode(specifier) || specifier["importKind"] === "type") return [];
        const imported = keyOf(specifier["imported"], false);
        return [
          {
            pattern: specifier["local"],
            chains:
              imported === undefined
                ? chains
                : A.flatMap(chains, (chain) => extend(chain, imported)),
          },
        ];
      });
    }
    case "ExportNamedDeclaration": {
      const chains = moduleChains(node["source"]);
      if (node["exportKind"] === "type") return [];
      return A.flatMap(list(node["specifiers"]), (specifier) => {
        const local = isNode(specifier)
          ? keyOf(specifier["local"], false)
          : undefined;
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

const spread = (
  binding: Binding,
  bind: (pattern: Node, chains: Chains) => void
): void => {
  const { pattern } = binding;
  if (!isNode(pattern) || binding.chains.length === 0) return;
  bind(pattern, binding.chains);
  const chains = withoutSources(binding.chains);
  const type = text(pattern, "type") ?? "";
  if (WRAPPERS.has(type))
    spread({ pattern: pattern["expression"], chains }, bind);
  else if (type === "AssignmentPattern")
    spread({ pattern: pattern["left"], chains }, bind);
  else if (type === "ObjectPattern")
    for (const property of list(pattern["properties"])) {
      if (!isNode(property)) continue;
      if (property["type"] === "RestElement") {
        spread({ pattern: property["argument"], chains }, bind);
        continue;
      }
      const key = keyOf(property["key"], property["computed"] === true);
      if (key !== undefined)
        spread(
          {
            pattern: property["value"],
            chains: A.flatMap(chains, (chain) => extend(chain, key)),
          },
          bind
        );
    }
};

const aliasesOf = (
  nodes: ReadonlyArray<Node>,
  shadowed: ReadonlySet<Node>
): ReadonlyMap<string, Chains> => {
  const aliases = new Map<string, Chains>();
  const resolve = makeResolver(aliases, shadowed);
  let grew = true;
  while (grew) {
    grew = false;
    for (const node of nodes)
      for (const binding of bindingsOf(node, resolve))
        spread(binding, (pattern, chains) => {
          const name =
            pattern["type"] === "Identifier"
              ? text(pattern, "name")
              : undefined;
          if (name === undefined) return;
          const known = aliases.get(name) ?? [];
          const fresh = A.filter(
            withoutSources(distinct(chains)),
            (chain) => !A.some(known, (k) => sameChain(k, chain))
          );
          if (fresh.length === 0) return;
          aliases.set(name, [...known, ...fresh]);
          grew = true;
        });
  }
  return aliases;
};
export const collectAliases = (
  program: unknown
): ReadonlyMap<string, Chains> => {
  const nodes = collectNodes(program);
  return aliasesOf(nodes, shadowedLoaders(nodes));
};

const readsWallClock = (
  node: Node,
  resolve: (v: unknown) => Chains
): boolean => {
  const built = node["type"] === "NewExpression";
  if (!built && node["type"] !== "CallExpression") return false;
  return (
    A.some(resolve(node["callee"]), (chain) => sameChain(chain, ["Date"])) &&
    (!built ||
      A.every(
        list(node["arguments"]),
        (arg) => text(arg, "type") === "SpreadElement"
      ))
  );
};

const writtenMembers = (nodes: ReadonlyArray<Node>): ReadonlySet<Node> => {
  const written = new Set<Node>();
  for (const node of nodes)
    if (
      (node["type"] === "AssignmentExpression" && node["operator"] === "=") ||
      node["type"] === "ForOfStatement" ||
      node["type"] === "ForInStatement"
    )
      for (const target of targetsOf(node["left"]))
        if (target["type"] === "MemberExpression") written.add(target);
  return written;
};

const offsetOf = (node: Node): number =>
  typeof node["start"] === "number" ? node["start"] : 0;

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
const CLOCK_MEMBERS = new Set([
  "currentTimeMillis",
  "currentTimeNanos",
  "monotonicTimeNanos",
  "clockWith",
]);
const DATETIME_CLOCK_MEMBERS = new Set([
  "now",
  "nowAsDate",
  "nowInCurrentZone",
]);
const DATETIME_UNSAFE_MEMBERS = new Set(["nowUnsafe"]);
const RANDOM_MEMBERS = new Set([
  "next",
  "nextInt",
  "nextBoolean",
  "nextBetween",
  "nextIntBetween",
  "choice",
  "shuffle",
]);
const EXTRA_RNG_CRYPTO_MEMBERS = new Set(["randomBytes", "randomInt"]);
const EFFECT_COMBINATORS = new Set([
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
const EFFECT_RUNNER_NAMES = [...EFFECT_RUNNERS, ...EFFECT_RUNNERS_WITH];

const unwrap = (v: unknown): Node | undefined => {
  let cur = v;
  while (isNode(cur) && WRAPPERS.has(text(cur, "type") ?? ""))
    cur = cur["expression"];
  return isNode(cur) ? cur : undefined;
};

const collectsEffectImports = (nodes: ReadonlyArray<Node>): boolean =>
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

const scopeDeclaredNames = (node: Node): ReadonlyArray<string> => {
  const names: Array<string> = [];
  const pushTargets = (target: unknown) => {
    for (const leaf of targetsOf(target)) {
      const nm = text(leaf, "name");
      if (nm !== undefined) names.push(nm);
    }
  };
  const pushStmt = (v: unknown) => {
    if (!isNode(v)) return;
    if (v["declare"] === true) return;
    const t = v["type"];
    if (t === "ExportNamedDeclaration" || t === "ExportDefaultDeclaration")
      pushStmt(v["declaration"]);
    else if (t === "FunctionDeclaration" || t === "ClassDeclaration")
      pushTargets(v["id"]);
    else if (t === "VariableDeclaration" && v["kind"] !== "var")
      for (const d of list(v["declarations"]))
        if (isNode(d)) pushTargets(d["id"]);
  };
  const nt = text(node, "type") ?? "";
  if (
    nt === "BlockStatement" ||
    nt === "StaticBlock" ||
    nt === "TSModuleBlock"
  ) {
    for (const stmt of list(node["body"])) pushStmt(stmt);
  } else if (nt === "SwitchStatement") {
    for (const br of list(node["cases"]))
      if (isNode(br))
        for (const stmt of list(br["consequent"])) pushStmt(stmt);
  } else if (nt === "FunctionExpression") {
    pushTargets(node["id"]);
    for (const param of list(node["params"])) pushTargets(param);
  } else if (nt === "FunctionDeclaration" || nt === "ArrowFunctionExpression") {
    for (const param of list(node["params"])) pushTargets(param);
  } else if (nt === "ClassExpression") {
    pushTargets(node["id"]);
  } else if (nt === "CatchClause") {
    pushTargets(node["param"]);
  } else if (nt === "ForStatement") {
    pushStmt(node["init"]);
  } else if (nt === "ForOfStatement" || nt === "ForInStatement") {
    pushStmt(node["left"]);
  }
  return names;
};

const collectHoistedVarNames = (fnNode: Node): ReadonlyArray<string> => {
  if (!ownsVars(fnNode)) return [];
  const names: Array<string> = [];
  for (const v of collectNodes(fnNode["body"], ownsVars)) {
    if (v["type"] === "VariableDeclaration" && v["kind"] === "var") {
      for (const d of list(v["declarations"])) {
        if (!isNode(d)) continue;
        for (const leaf of targetsOf(d["id"])) {
          const nm = text(leaf, "name");
          if (nm !== undefined) names.push(nm);
        }
      }
    }
  }
  return names;
};

const effectShadowedIds = (
  nodes: ReadonlyArray<Node>,
  trackedNames: ReadonlySet<string>
): ReadonlyMap<string, ReadonlySet<Node>> => {
  const out = new Map<string, Set<Node>>();
  const mark = (name: string, region: unknown) => {
    let set = out.get(name);
    if (set === undefined) {
      set = new Set<Node>();
      out.set(name, set);
    }
    for (const n of collectNodes(region)) {
      if (n["type"] === "Identifier" && n["name"] === name) set.add(n);
    }
  };
  for (const node of nodes) {
    if (node["type"] === "Program") {
      for (const stmt of list(node["body"])) {
        if (!isNode(stmt) || stmt["declare"] === true) continue;
        const inner =
          stmt["type"] === "ExportNamedDeclaration" ||
          stmt["type"] === "ExportDefaultDeclaration"
            ? stmt["declaration"]
            : stmt;
        if (!isNode(inner)) continue;
        if (inner["type"] === "VariableDeclaration") {
          for (const d of list(inner["declarations"])) {
            if (!isNode(d)) continue;
            for (const leaf of targetsOf(d["id"])) {
              const nm = text(leaf, "name");
              if (nm !== undefined && trackedNames.has(nm)) {
                mark(nm, inner);
              }
            }
          }
        }
      }
      continue;
    }
    for (const nm of scopeDeclaredNames(node)) {
      if (trackedNames.has(nm)) mark(nm, node["cases"] ?? node);
    }
    for (const nm of collectHoistedVarNames(node)) {
      if (trackedNames.has(nm)) mark(nm, node["body"]);
    }
  }
  return out;
};

interface ProvideFlags {
  readonly clockFixed: boolean;
  readonly randomFixed: boolean;
}

const mergeProvide = (a: ProvideFlags, b: ProvideFlags): ProvideFlags => ({
  clockFixed: a.clockFixed || b.clockFixed,
  randomFixed: a.randomFixed || b.randomFixed,
});

const NO_PROVIDE: ProvideFlags = { clockFixed: false, randomFixed: false };

const isChainMatch = (chain: Chain, prefix: Chain, member: string): boolean =>
  chain.length === prefix.length + 1 &&
  startsWith(chain, prefix) &&
  chain[prefix.length] === member;

const isEffectMethod = (chain: Chain, name: string): boolean =>
  isChainMatch(chain, ["effect", "Effect"], name);

const isPipeChain = (chain: Chain): boolean =>
  sameChain(chain, ["effect", "Function", "pipe"]) ||
  sameChain(chain, ["effect", "pipe"]);

const isRunnerChain = (chain: Chain): boolean => {
  if (chain.length === 3 && chain[0] === "effect" && chain[1] === "Effect")
    return EFFECT_RUNNERS.has(chain[2] ?? "");
  return false;
};

const isRunnerWithChain = (chain: Chain): boolean => {
  if (chain.length === 3 && chain[0] === "effect" && chain[1] === "Effect")
    return EFFECT_RUNNERS_WITH.has(chain[2] ?? "");
  return false;
};

const analyzeEffectRunners = (
  nodes: ReadonlyArray<Node>,
  baseResolve: (v: unknown) => Chains
): ReadonlyArray<number> => {
  if (!collectsEffectImports(nodes)) return [];
  const imports = new Map<string, Chain>();
  const localConsts = new Map<string, Node>();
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
    } else if (node["type"] === "VariableDeclarator") {
      const name =
        isNode(node["id"]) && node["id"]["type"] === "Identifier"
          ? text(node["id"], "name")
          : undefined;
      const init = unwrap(node["init"]);
      if (name !== undefined && init !== undefined && !localConsts.has(name))
        localConsts.set(name, init);
    }
  }
  if (imports.size === 0) return [];
  const shadowed = effectShadowedIds(nodes, new Set(imports.keys()));
  const aliases = new Map<string, Chains>();
  for (const [k, c] of imports) aliases.set(k, [c]);

  const resolveEff = (v: unknown): Chains => {
    const node = unwrap(v);
    if (node === undefined) return [];
    const t = text(node, "type") ?? "";
    if (t === "Identifier") {
      const nm = text(node, "name") ?? "";
      if (shadowed.get(nm)?.has(node) === true) return [];
      return aliases.get(nm) ?? [];
    }
    if (t === "MemberExpression") {
      const key = keyOf(node["property"], node["computed"] === true);
      if (key === undefined) return [];
      return A.flatMap(resolveEff(node["object"]), (c) => [[...c, key]]);
    }
    return [];
  };

  let changed = true;
  while (changed) {
    changed = false;
    for (const node of nodes) {
      if (node["type"] !== "VariableDeclarator") continue;
      const initChains = resolveEff(node["init"]);
      if (initChains.length === 0) continue;
      const id = unwrap(node["id"]);
      if (id === undefined) continue;
      const addAlias = (name: string, chains: Chains) => {
        if (chains.length === 0) return;
        const prev = aliases.get(name) ?? [];
        const fresh = A.filter(
          distinct(chains),
          (c) => !A.some(prev, (p) => sameChain(p, c))
        );
        if (fresh.length > 0) {
          aliases.set(name, [...prev, ...fresh]);
          changed = true;
        }
      };
      if (id["type"] === "Identifier") {
        const nm = text(id, "name");
        if (nm !== undefined) addAlias(nm, initChains);
      } else if (id["type"] === "ObjectPattern") {
        for (const prop of list(id["properties"])) {
          if (!isNode(prop) || prop["type"] === "RestElement") continue;
          const k = keyOf(prop["key"], prop["computed"] === true);
          const val = unwrap(prop["value"]);
          const nm =
            val !== undefined && val["type"] === "Identifier"
              ? text(val, "name")
              : undefined;
          if (k !== undefined && nm !== undefined) {
            addAlias(
              nm,
              A.map(initChains, (c) => [...c, k])
            );
          }
        }
      }
    }
  }

  const providesFromExpr = (
    v: unknown,
    seen = new Set<Node>()
  ): ProvideFlags => {
    const node = unwrap(v);
    if (node === undefined || seen.has(node)) return NO_PROVIDE;
    seen.add(node);
    const t = text(node, "type") ?? "";
    if (t === "Identifier") {
      const chains = resolveEff(node);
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
      const init = localConsts.get(text(node, "name") ?? "");
      return init === undefined ? NO_PROVIDE : providesFromExpr(init, seen);
    }
    if (t === "MemberExpression") {
      const chains = resolveEff(node);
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
      const calleeChains = resolveEff(node["callee"]);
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
    const calleeChains = resolveEff(stage["callee"]);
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

  const offsets: Array<number> = [];

  const checkServiceChains = (
    node: Node,
    chains: Chains,
    flags: ProvideFlags
  ): boolean => {
    for (const c of chains) {
      if (c.length === 3 && c[0] === "effect") {
        const svc = c[1];
        const mem = c[2] ?? "";
        if (svc === "Clock" && CLOCK_MEMBERS.has(mem) && !flags.clockFixed) {
          offsets.push(offsetOf(node));
          return true;
        }
        if (
          svc === "DateTime" &&
          (DATETIME_UNSAFE_MEMBERS.has(mem) ||
            (DATETIME_CLOCK_MEMBERS.has(mem) && !flags.clockFixed))
        ) {
          offsets.push(offsetOf(node));
          return true;
        }
        if (svc === "Random" && RANDOM_MEMBERS.has(mem) && !flags.randomFixed) {
          offsets.push(offsetOf(node));
          return true;
        }
      }
    }
    return false;
  };

  const isGlobalFetch = (node: Node): boolean => {
    const t = text(node, "type") ?? "";
    if (t === "Identifier" && node["name"] === "fetch") return true;
    if (t === "MemberExpression") {
      const obj = unwrap(node["object"]);
      const prop = keyOf(node["property"], node["computed"] === true);
      return (
        obj !== undefined &&
        obj["type"] === "Identifier" &&
        GLOBALS.has(text(obj, "name") ?? "") &&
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

  const SKIP_KEYS = new Set([
    "loc",
    "range",
    "start",
    "end",
    "typeAnnotation",
    "returnType",
    "typeParameters",
    "superTypeParameters",
  ]);

  const scanBody = (
    root: unknown,
    flags: ProvideFlags,
    inInlineBody: boolean,
    viaLocalConst: boolean,
    visited: Set<Node>
  ): void => {
    const node = unwrap(root);
    if (node === undefined || node["declare"] === true || visited.has(node))
      return;
    visited.add(node);
    const t = text(node, "type") ?? "";
    const reportIo = inInlineBody && !viaLocalConst;
    if (t === "CallExpression") {
      const callee = unwrap(node["callee"]);
      const args = list(node["arguments"]);
      if (callee !== undefined) {
        const calleeChains = resolveEff(callee);
        if (A.some(calleeChains, isPipeChain) && args.length >= 1) {
          let curFlags = flags;
          for (let i = args.length - 1; i >= 1; i -= 1) {
            const stage = unwrap(args[i]);
            if (stage !== undefined) {
              curFlags = mergeProvide(curFlags, provideEffectFromStage(stage));
              scanBody(stage, curFlags, inInlineBody, viaLocalConst, visited);
            }
          }
          scanBody(args[0], curFlags, inInlineBody, viaLocalConst, visited);
          return;
        }
        if (
          callee["type"] === "MemberExpression" &&
          keyOf(callee["property"], callee["computed"] === true) === "pipe"
        ) {
          let curFlags = flags;
          for (let i = args.length - 1; i >= 0; i -= 1) {
            const stage = unwrap(args[i]);
            if (stage !== undefined) {
              curFlags = mergeProvide(curFlags, provideEffectFromStage(stage));
              scanBody(stage, curFlags, inInlineBody, viaLocalConst, visited);
            }
          }
          scanBody(
            callee["object"],
            curFlags,
            inInlineBody,
            viaLocalConst,
            visited
          );
          return;
        }
        if (
          A.some(calleeChains, (c) => isEffectMethod(c, "provide")) &&
          args.length >= 2
        ) {
          const next = mergeProvide(flags, providesFromExpr(args[1]));
          scanBody(args[0], next, inInlineBody, viaLocalConst, visited);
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
          scanBody(args[0], next, inInlineBody, viaLocalConst, visited);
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
            for (const arg of args)
              scanBody(arg, next, inInlineBody, viaLocalConst, visited);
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
            for (const arg of args)
              scanBody(arg, next, inInlineBody, viaLocalConst, visited);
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
            for (const arg of args)
              scanBody(arg, next, inInlineBody, viaLocalConst, visited);
            return;
          }
        }
        if (checkServiceChains(node, calleeChains, flags)) {
          for (const arg of args)
            scanBody(arg, flags, inInlineBody, viaLocalConst, visited);
          return;
        }
        if (
          reportIo &&
          A.some(calleeChains, (c) => c.length === 2 && c[0] === "fs")
        ) {
          offsets.push(offsetOf(node));
          for (const arg of args)
            scanBody(arg, flags, inInlineBody, viaLocalConst, visited);
          return;
        }
        if (reportIo && isGlobalFetch(callee)) {
          offsets.push(offsetOf(node));
          for (const arg of args)
            scanBody(arg, flags, inInlineBody, viaLocalConst, visited);
          return;
        }
        if (inInlineBody && isExtraCryptoRng(callee)) {
          offsets.push(offsetOf(node));
          for (const arg of args)
            scanBody(arg, flags, inInlineBody, viaLocalConst, visited);
          return;
        }
        const isComb = A.some(
          calleeChains,
          (c) =>
            c.length === 3 &&
            c[0] === "effect" &&
            c[1] === "Effect" &&
            EFFECT_COMBINATORS.has(c[2] ?? "")
        );
        if (isComb) {
          for (const arg of args)
            scanBody(arg, flags, true, viaLocalConst, visited);
          return;
        }
        scanBody(callee, flags, inInlineBody, viaLocalConst, visited);
        for (const arg of args)
          scanBody(arg, flags, inInlineBody, viaLocalConst, visited);
        return;
      }
    }
    if (t === "MemberExpression") {
      const chains = resolveEff(node);
      if (checkServiceChains(node, chains, flags)) return;
      if (
        (reportIo && isProcessEnv(node)) ||
        (inInlineBody && isExtraCryptoRng(node))
      ) {
        offsets.push(offsetOf(node));
        return;
      }
      scanBody(node["object"], flags, inInlineBody, viaLocalConst, visited);
      return;
    }
    if (t === "Identifier") {
      const chains = resolveEff(node);
      if (checkServiceChains(node, chains, flags)) return;
      if (inInlineBody && isExtraCryptoRng(node)) {
        offsets.push(offsetOf(node));
        return;
      }
      const init = localConsts.get(text(node, "name") ?? "");
      if (init !== undefined && !visited.has(init))
        scanBody(init, flags, inInlineBody, true, visited);
      return;
    }
    for (const [k, child] of Rec.toEntries(node)) {
      if (SKIP_KEYS.has(k)) continue;
      if (t === "VariableDeclarator" && k === "id") continue;
      if (
        (t === "Property" || t === "ObjectProperty") &&
        k === "key" &&
        node["computed"] !== true
      )
        continue;
      if (A.isArray(child)) {
        for (const item of child)
          scanBody(item, flags, inInlineBody, viaLocalConst, visited);
      } else if (isNode(child)) {
        scanBody(child, flags, inInlineBody, viaLocalConst, visited);
      }
    }
  };

  const inspectPipeline = (
    target: unknown,
    stages: ReadonlyArray<unknown>,
    initialFlags: ProvideFlags
  ) => {
    const lastStage = unwrap(stages.at(-1));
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
    const visited = new Set<Node>();
    for (let i = stages.length - 2; i >= 0; i -= 1) {
      const stage = unwrap(stages[i]);
      if (stage !== undefined) {
        curFlags = mergeProvide(curFlags, provideEffectFromStage(stage));
        scanBody(stage, curFlags, false, false, visited);
      }
    }
    scanBody(target, curFlags, false, false, visited);
  };

  for (const node of nodes) {
    if (node["type"] !== "CallExpression") continue;
    const callee = unwrap(node["callee"]);
    const args = list(node["arguments"]);
    if (callee === undefined) continue;
    const calleeChains = resolveEff(callee);
    if (A.some(calleeChains, isRunnerChain) && args.length >= 1) {
      scanBody(args[0], NO_PROVIDE, false, false, new Set<Node>());
      continue;
    }
    if (
      callee["type"] === "CallExpression" &&
      A.some(resolveEff(callee["callee"]), isRunnerWithChain) &&
      args.length >= 1
    ) {
      const svcFlags = providesFromExpr(list(callee["arguments"])[0]);
      scanBody(args[0], svcFlags, false, false, new Set<Node>());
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

export const hasNondeterminismPotential = (
  nodes: ReadonlySet<string>
): boolean =>
  nodes.has("Date") ||
  (nodes.has("Math") && nodes.has("random")) ||
  ((nodes.has("performance") ||
    nodes.has("perf_hooks") ||
    nodes.has("node:perf_hooks")) &&
    nodes.has("now")) ||
  ((nodes.has("process") || nodes.has("node:process")) &&
    nodes.has("hrtime")) ||
  ((nodes.has("crypto") || nodes.has("node:crypto")) &&
    (nodes.has("randomUUID") || nodes.has("getRandomValues"))) ||
  A.some(EFFECT_RUNNER_NAMES, (runner) => nodes.has(runner));

export interface NondeterminismAnalysis {
  readonly offsets: ReadonlyArray<number>;
  readonly unhandled: ReadonlyArray<UnhandledAstNode<JsNode>>;
}

export const analyzeNondeterminism = (
  program: unknown
): NondeterminismAnalysis => {
  const { nodes, unhandled } = walkJsNodes(program);
  const unhandledOffsets = A.map(unhandled, (u) => u.start ?? 0);
  const seen = new Set<string>();
  for (let i = 0; i < nodes.length; i += 1) {
    const n = nodes[i];
    if (n === undefined) continue;
    const t = n["type"];
    if (t === "Identifier" && typeof n["name"] === "string")
      seen.add(n["name"]);
    else if (t === "Literal" && typeof n["value"] === "string")
      seen.add(n["value"]);
    else if (t === "TemplateElement") {
      const val = n["value"];
      if (isNode(val) && typeof val["cooked"] === "string")
        seen.add(val["cooked"]);
    }
  }
  if (!hasNondeterminismPotential(seen))
    return { offsets: unhandledOffsets, unhandled };
  const shadowed = shadowedLoaders(nodes);
  const resolve = makeResolver(aliasesOf(nodes, shadowed), shadowed);
  const written = writtenMembers(nodes);
  const offsets: Array<number> = [...unhandledOffsets];
  for (const node of nodes) {
    if (
      readsWallClock(node, resolve) ||
      (node["type"] === "MemberExpression" &&
        !written.has(node) &&
        A.some(resolve(node), isSource))
    )
      offsets.push(offsetOf(node));
    for (const binding of bindingsOf(node, resolve))
      spread(binding, (pattern, chains) => {
        if (A.some(chains, isSource)) offsets.push(offsetOf(pattern));
      });
  }
  const effectOffsets = analyzeEffectRunners(nodes, resolve);
  if (effectOffsets.length > 0) {
    const dedup = new Set<number>(offsets);
    for (const off of effectOffsets) {
      if (!dedup.has(off)) {
        dedup.add(off);
        offsets.push(off);
      }
    }
  }
  return { offsets, unhandled };
};

export const nondeterminismOffsets = (
  program: unknown
): ReadonlyArray<number> => analyzeNondeterminism(program).offsets;
