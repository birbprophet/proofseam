import * as A from "effect/Array";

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
    (nodes.has("randomUUID") || nodes.has("getRandomValues")));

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
  return { offsets, unhandled };
};

export const nondeterminismOffsets = (
  program: unknown
): ReadonlyArray<number> => analyzeNondeterminism(program).offsets;
