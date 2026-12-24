import * as A from "effect/Array";
import * as Rec from "effect/Record";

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
const TRACKED: Chains = [...NAMED_SOURCES, ["perf_hooks", "performance"]];
const GLOBALS = new Set(["globalThis", "window", "self", "global"]);
const MODULES = new Map([
  ["crypto", "crypto"],
  ["node:crypto", "crypto"],
  ["perf_hooks", "perf_hooks"],
  ["node:perf_hooks", "perf_hooks"],
  ["process", "process"],
  ["node:process", "process"],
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
const isTracked = (chain: Chain): boolean =>
  A.some(TRACKED, (source) => startsWith(source, chain));

const extend = (chain: Chain, key: string): Chains => {
  const [root] = chain;
  if (root === undefined && GLOBALS.has(key)) return [[]];
  if (
    chain.length === 1 &&
    (key === "default" || (root === "crypto" && key === "webcrypto"))
  )
    return [chain];
  const next =
    root === "perf_hooks" && key === "performance" ? [key] : [...chain, key];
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

const collectNodes = (root: unknown): ReadonlyArray<Node> => {
  const out: Array<Node> = [];
  const walk = (v: unknown): void => {
    if (A.isArray(v)) {
      for (const child of v) walk(child);
      return;
    }
    if (!isNode(v)) return;
    if (typeof v["type"] === "string") out.push(v);
    for (const [, child] of Rec.toEntries(v)) walk(child);
  };
  walk(root);
  return out;
};

const makeResolver = (aliases: ReadonlyMap<string, Chains>) => {
  const resolve = (v: unknown): Chains => distinct(alternatives(v));
  const alternatives = (v: unknown): Chains => {
    if (!isNode(v)) return [];
    const type = text(v, "type") ?? "";
    if (WRAPPERS.has(type)) return resolve(v["expression"]);
    switch (type) {
      case "Identifier": {
        const name = text(v, "name") ?? "";
        return [...extend([], name), ...(aliases.get(name) ?? [])];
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
        return resolve(v["right"]);
      case "AwaitExpression":
        return resolve(v["argument"]);
      case "TSExternalModuleReference":
        return moduleChains(v["expression"]);
      case "ImportExpression":
        return moduleChains(v["source"]);
      case "CallExpression": {
        const callee = v["callee"];
        return text(callee, "type") === "Import" ||
          text(callee, "name") === "require"
          ? moduleChains(list(v["arguments"])[0])
          : [];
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
  switch (node["type"]) {
    case "VariableDeclarator":
      return [{ pattern: node["id"], chains: resolve(node["init"]) }];
    case "AssignmentExpression":
    case "AssignmentPattern":
      return [{ pattern: node["left"], chains: resolve(node["right"]) }];
    case "TSImportEqualsDeclaration":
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
                pattern: { ...node, type: "ExportSpecifier" },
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
  const { pattern, chains } = binding;
  if (!isNode(pattern) || chains.length === 0) return;
  bind(pattern, chains);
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

export const collectAliases = (
  program: unknown
): ReadonlyMap<string, Chains> => {
  const nodes = collectNodes(program);
  const aliases = new Map<string, Chains>();
  const resolve = makeResolver(aliases);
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
            distinct(chains),
            (chain) =>
              !isSource(chain) && !A.some(known, (k) => sameChain(k, chain))
          );
          if (fresh.length === 0) return;
          aliases.set(name, [...known, ...fresh]);
          grew = true;
        });
  }
  return aliases;
};

const readsWallClock = (
  node: Node,
  resolve: (v: unknown) => Chains
): boolean => {
  const built = node["type"] === "NewExpression";
  if (!built && node["type"] !== "CallExpression") return false;
  return (
    A.some(resolve(node["callee"]), (chain) => chain[0] === "Date") &&
    (!built ||
      A.every(
        list(node["arguments"]),
        (arg) => text(arg, "type") === "SpreadElement"
      ))
  );
};

const writtenMembers = (nodes: ReadonlyArray<Node>): ReadonlySet<Node> => {
  const written = new Set<Node>();
  const write = (target: unknown): void => {
    if (!isNode(target)) return;
    const type = text(target, "type") ?? "";
    if (type === "MemberExpression") written.add(target);
    else if (WRAPPERS.has(type)) write(target["expression"]);
    else if (type === "AssignmentPattern") write(target["left"]);
    else if (type === "RestElement") write(target["argument"]);
    else if (type === "ArrayPattern")
      for (const element of list(target["elements"])) write(element);
    else if (type === "ObjectPattern")
      for (const property of list(target["properties"]))
        write(
          text(property, "type") === "RestElement" || !isNode(property)
            ? property
            : property["value"]
        );
  };
  for (const node of nodes)
    if (
      (node["type"] === "AssignmentExpression" && node["operator"] === "=") ||
      node["type"] === "ForOfStatement" ||
      node["type"] === "ForInStatement"
    )
      write(node["left"]);
  return written;
};

const offsetOf = (node: Node): number =>
  typeof node["start"] === "number" ? node["start"] : 0;

export const nondeterminismOffsets = (
  program: unknown
): ReadonlyArray<number> => {
  const nodes = collectNodes(program);
  const resolve = makeResolver(collectAliases(program));
  const written = writtenMembers(nodes);
  const offsets: Array<number> = [];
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
  return offsets;
};
