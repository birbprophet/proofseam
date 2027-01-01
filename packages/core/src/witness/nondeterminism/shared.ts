import * as A from "effect/Array";
import { dual } from "effect/Function";

import {
  type AstWalkControl,
  classifyWithPreset,
  type JsNode,
  TS_JS_WALKER_PRESET,
  type UnhandledAstNode,
  walkAst,
} from "../ast-walker.ts";

export interface NondeterminismAnalysis {
  readonly offsets: ReadonlyArray<number>;
  readonly unhandled: ReadonlyArray<UnhandledAstNode<JsNode>>;
}

export type Node = JsNode;
export type Nodes = ReadonlyArray<Node>;
export type NodeSet = ReadonlySet<Node>;
export type Chain = ReadonlyArray<string>;
export type Chains = ReadonlyArray<Chain>;
export type Consts = ReadonlyMap<string, string>;
export type AliasMap = ReadonlyMap<string, Chains>;
export type Res = (v: unknown) => Chains;
export type KeyOfFn = (v: unknown, computed: boolean) => string | undefined;

export interface Binding {
  readonly pattern: unknown;
  readonly chains: Chains;
}

export type BindFn = ((pattern: Node, chains: Chains) => void) & {
  readonly keyOf?: KeyOfFn;
  readonly onUnresolved?: (node: Node) => void;
};

export const LOADER = "require";
export const DATE_INVOKE_METHODS = new Set(["bind", "call", "apply"]);
export const GLOBAL_OTHER = ["window", "self", "global"];
export const PERF_MODS = ["performance", "perf_hooks", "node:perf_hooks"];
export const PROC_MODS = ["process", "node:process"];
export const CRYPTO_MODS = ["crypto", "node:crypto"];
export const CRYPTO_OTHER = [
  "randomUUID",
  "getRandomValues",
  "randomFillSync",
  "randomFill",
];
export const EXTRA_WRAPPERS = ["TSTypeAssertion", "TSInstantiationExpression"];

export const makeChainPreds = (sources: Chains) => {
  const isSource = (c: Chain) => A.some(sources, (s) => sameChain(s, c));
  const withoutSources = (cs: Chains) => A.filter(cs, (c) => !isSource(c));
  return { isSource, withoutSources };
};

const specLocal = (specifier: unknown, rk: KeyOfFn): string | undefined =>
  isNode(specifier) ? rk(specifier["local"], false) : undefined;

const anyParam = (node: Node, pred: (t: unknown) => boolean): boolean =>
  A.some(list(node["params"]), pred);

export const declOf = (statement: unknown): unknown =>
  isNode(statement) ? statement["declaration"] : undefined;

const hasHoisted = (
  node: Node,
  ownsVars: (n: Node) => boolean,
  collectNodes: (r: unknown, closed?: (n: Node) => boolean) => Nodes,
  varsBind: (v: unknown, hoisted: boolean) => boolean
): boolean =>
  ownsVars(node) &&
  A.some(collectNodes(node["body"], ownsVars), (v) => varsBind(v, true));

const withKey = (key: string | undefined, fn: (k: string) => Chains): Chains =>
  key === undefined ? [] : fn(key);

export const makeCollectAliases =
  (hub: HubDeps) =>
  (program: unknown): AliasMap =>
    collectAliasesFor(program, hub);

export const makeOffsets =
  (analyze: (program: unknown) => NondeterminismAnalysis) =>
  (program: unknown): ReadonlyArray<number> =>
    analyze(program).offsets;

export const makePotentialCheck = (
  impl: (nodes: ReadonlySet<string>, hasComputed?: boolean) => boolean
): {
  (hasComputed?: boolean): (nodes: ReadonlySet<string>) => boolean;
  (nodes: ReadonlySet<string>, hasComputed?: boolean): boolean;
} => dual((args) => typeof args[0] === "object" && args[0] !== null, impl);

export const isNode = (v: unknown): v is Node =>
  typeof v === "object" && v !== null && !A.isArray(v);

export const nodeType = (v: Node): string =>
  typeof v["type"] === "string" ? v["type"] : "";

const text = (v: unknown, key: string): string | undefined => {
  const value = isNode(v) ? v[key] : undefined;
  return typeof value === "string" ? value : undefined;
};

export const list = (v: unknown): ReadonlyArray<unknown> =>
  A.isArray(v) ? v : [];

const startsWith = (chain: Chain, prefix: Chain): boolean =>
  prefix.length <= chain.length &&
  A.every(prefix, (part, i) => chain[i] === part);

const sameChain = (a: Chain, b: Chain): boolean =>
  a.length === b.length && startsWith(a, b);

const hasAny = (
  nodes: ReadonlySet<string>,
  names: ReadonlyArray<string>
): boolean => A.some(names, (name) => nodes.has(name));

export const isBinaryAdd = (v: Node): boolean =>
  v["type"] === "BinaryExpression" && v["operator"] === "+";

export const isNonEmptyTemplate = (v: Node): boolean =>
  v["type"] === "TemplateLiteral" && list(v["expressions"]).length > 0;

const addRight = (
  left: string | undefined,
  right: () => string | undefined
): string | undefined => {
  if (left === undefined) return undefined;
  const r = right();
  return r === undefined ? undefined : left + r;
};

const makeModuleChains =
  (
    modules: ReadonlyMap<string, string>,
    resolveString: (v: unknown, consts?: Consts) => string | undefined,
    consts?: Consts
  ) =>
  (spec: unknown): Chains => {
    const name = modules.get(resolveString(spec, consts) ?? "");
    return name === undefined ? [] : [[name]];
  };

const resolveMember = (
  v: Node,
  rk: KeyOfFn,
  resolve: Res,
  extend: (chain: Chain, key: string) => Chains
): Chains => {
  const key = rk(v["property"], v["computed"] === true);
  return key === undefined
    ? []
    : A.flatMap(resolve(v["object"]), (c) => extend(c, key));
};

const isComputedMember = (
  node: Node,
  written: NodeSet,
  resolveKey: KeyOfFn
): boolean =>
  node["type"] === "MemberExpression" &&
  node["computed"] === true &&
  !written.has(node) &&
  resolveKey(node["property"], true) === undefined;

const addWrittenMembers = (written: Set<Node>, targets: Nodes): void => {
  for (const t of targets)
    if (t["type"] === "MemberExpression") written.add(t);
};

export const caseConsequents = (node: Node): ReadonlyArray<unknown> =>
  A.flatMap(list(node["cases"]), (b) =>
    isNode(b) ? list(b["consequent"]) : []
  );

const forObjectProps = (
  pattern: Node,
  onProp: (property: Node) => void
): void => {
  for (const property of list(pattern["properties"])) {
    if (isNode(property)) onProp(property);
  }
};

const isReflectMethod = (callee: Chains, method: string): boolean =>
  A.some(callee, (c) => sameChain(c, ["Reflect", method]));

const isDateMethod = (
  callee: Chains,
  check: (chain: Chain) => boolean
): boolean =>
  A.some(callee, (c) => c.length === 2 && c[0] === "Date" && check(c));

const propKey = (
  property: Node,
  bind: BindFn,
  fallback: KeyOfFn
): string | undefined =>
  (bind.keyOf ?? fallback)(property["key"], property["computed"] === true);

const isUnresolvedProp = (
  property: Node,
  chains: Chains,
  wrappers: ReadonlySet<string>
): boolean =>
  property["computed"] === true &&
  chains.length > 0 &&
  !isStaticNonStringKey(property["key"], wrappers);

export type NodeCheck = (
  node: Node,
  resolve: Res,
  resolveKey: KeyOfFn,
  written: NodeSet,
  offsets: Array<number>
) => void;

const isStaticNonStringKey = (
  v: unknown,
  wrappers: ReadonlySet<string>
): boolean => {
  if (!isNode(v)) return false;
  if (wrappers.has(text(v, "type") ?? ""))
    return isStaticNonStringKey(v["expression"], wrappers);
  return v["type"] === "Literal" && typeof v["value"] !== "string";
};

const unwrap = (
  v: unknown,
  wrappers: ReadonlySet<string>
): Node | undefined => {
  let cur = v;
  while (isNode(cur) && wrappers.has(text(cur, "type") ?? ""))
    cur = cur["expression"];
  return isNode(cur) ? cur : undefined;
};

export const offsetOf = (node: Node): number =>
  typeof node["start"] === "number" ? node["start"] : 0;

const joinTemplate = (
  v: Node,
  partAt: (
    expressions: ReadonlyArray<unknown>,
    index: number
  ) => string | undefined
): string | undefined => {
  const quasis = list(v["quasis"]);
  const expressions = list(v["expressions"]);
  let out = "";
  for (let i = 0; i < quasis.length; i += 1) {
    const quasi = quasis[i];
    const cooked = isNode(quasi) ? text(quasi["value"], "cooked") : undefined;
    if (cooked === undefined) return undefined;
    out += cooked;
    if (i < expressions.length) {
      const part = partAt(expressions, i);
      if (part === undefined) return undefined;
      out += part;
    }
  }
  return out;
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

const walkJsRoot = (
  root: unknown,
  onStep: (v: unknown, cont: () => void) => void,
  onUnhandled: (
    result: { readonly unhandled: ReadonlyArray<UnhandledAstNode<JsNode>> },
    unhandled: Array<UnhandledAstNode<JsNode>>
  ) => void
): ReadonlyArray<UnhandledAstNode<JsNode>> => {
  const unhandled: Array<UnhandledAstNode<JsNode>> = [];
  const inspect = (v: unknown): AstWalkControl => {
    let control: AstWalkControl = "stop";
    onStep(v, () => {
      control = "continue";
    });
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
    onUnhandled(result, unhandled);
  };
  walk(root);
  return unhandled;
};

export const isLoaderName = (node: Node): boolean =>
  node["type"] === "Identifier" && node["name"] === LOADER;

const makeBind = (
  fn: (pattern: Node, chains: Chains) => void,
  resolveKey: KeyOfFn,
  onUnresolved?: (node: Node) => void
): BindFn =>
  Object.assign(
    fn,
    onUnresolved === undefined
      ? { keyOf: resolveKey }
      : { keyOf: resolveKey, onUnresolved }
  );

const nextFresh = (
  aliases: Map<string, Chains>,
  pattern: Node,
  chains: Chains,
  withoutSources: (cs: Chains) => Chains,
  distinct: (cs: Chains) => Chains
): readonly [string, Chains, Chains] | undefined => {
  const name =
    pattern["type"] === "Identifier" ? text(pattern, "name") : undefined;
  if (name === undefined) return undefined;
  const known = aliases.get(name) ?? [];
  const fresh = A.filter(
    withoutSources(distinct(chains)),
    (c) => !A.some(known, (k) => sameChain(k, c))
  );
  return [name, known, fresh];
};

const markAmbiguous = (
  target: unknown,
  ambiguous: Set<string>,
  decls: Map<string, Node>,
  targetsOf: (target: unknown) => Nodes
): void => {
  for (const leaf of targetsOf(target)) {
    const name = leaf["type"] === "Identifier" ? text(leaf, "name") : undefined;
    if (name === undefined) continue;
    ambiguous.add(name);
    decls.delete(name);
  }
};

const constStringsOf = (
  nodes: Nodes,
  deps: {
    readonly functions: ReadonlySet<string>;
    readonly targetsOf: (target: unknown) => Nodes;
    readonly resolveString: (v: unknown, consts?: Consts) => string | undefined;
  }
): Consts => {
  const decls = new Map<string, Node>();
  const ambiguous = new Set<string>();
  const mark = (target: unknown): void =>
    markAmbiguous(target, ambiguous, decls, deps.targetsOf);
  for (const node of nodes) {
    if (node["declare"] === true) continue;
    const t = text(node, "type") ?? "";
    if (t === "VariableDeclaration") {
      const isConst = node["kind"] === "const";
      for (const d of list(node["declarations"])) {
        if (!isNode(d)) continue;
        const id = d["id"];
        if (
          isConst &&
          isNode(id) &&
          id["type"] === "Identifier" &&
          isNode(d["init"])
        ) {
          const name = text(id, "name");
          if (name !== undefined) {
            if (decls.has(name) || ambiguous.has(name)) {
              ambiguous.add(name);
              decls.delete(name);
            } else {
              decls.set(name, d["init"]);
            }
          }
        } else {
          mark(id);
        }
      }
    } else if (deps.functions.has(t)) {
      mark(node["id"]);
      for (const param of list(node["params"])) mark(param);
    } else if (t === "ClassDeclaration" || t === "ClassExpression") {
      mark(node["id"]);
    } else if (t === "CatchClause") {
      mark(node["param"]);
    } else if (t === "AssignmentExpression") {
      mark(node["left"]);
    } else if (t === "ForOfStatement" || t === "ForInStatement") {
      if (
        isNode(node["left"]) &&
        node["left"]["type"] !== "VariableDeclaration"
      )
        mark(node["left"]);
    } else if (t === "ImportDeclaration") {
      if (node["importKind"] !== "type")
        for (const specifier of list(node["specifiers"]))
          if (isNode(specifier) && specifier["importKind"] !== "type")
            mark(specifier["local"]);
    } else if (t === "TSImportEqualsDeclaration") {
      if (node["importKind"] !== "type") mark(node["id"]);
    }
  }
  const values = new Map<string, string>();
  let grew = true;
  while (grew) {
    grew = false;
    for (const [name, init] of decls) {
      if (values.has(name)) continue;
      const resolved = deps.resolveString(init, values);
      if (resolved === undefined) continue;
      values.set(name, resolved);
      grew = true;
    }
  }
  return values;
};

const isFixedDateArgList = (
  v: unknown,
  wrappers: ReadonlySet<string>
): boolean => {
  if (!isNode(v)) return false;
  if (wrappers.has(text(v, "type") ?? ""))
    return isFixedDateArgList(v["expression"], wrappers);
  if (v["type"] !== "ArrayExpression") return false;
  const elements = list(v["elements"]);
  return (
    elements.length > 0 &&
    !A.every(elements, (el) => text(el, "type") === "SpreadElement")
  );
};

const isDateTarget = (v: unknown, resolve: Res): boolean =>
  A.some(resolve(v), (c) => sameChain(c, ["Date"]));

const collectSeenTokens = (
  nodes: Nodes
): { readonly seen: ReadonlySet<string>; readonly hasComputed: boolean } => {
  const seen = new Set<string>();
  let hasComputed = false;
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
    } else if (
      (t === "MemberExpression" || t === "Property") &&
      n["computed"] === true
    )
      hasComputed = true;
  }
  return { hasComputed, seen };
};

const mergeUniqueOffsets = (
  offsets: Array<number>,
  extra: ReadonlyArray<number>
): void => {
  if (extra.length === 0) return;
  const dedup = new Set<number>(offsets);
  for (const off of extra) {
    if (!dedup.has(off)) {
      dedup.add(off);
      offsets.push(off);
    }
  }
};

type AliasesOfFn = (
  nodes: Nodes,
  shadowed: NodeSet,
  consts: Consts
) => AliasMap;
type AnalyzeEffectRunnersFn = (
  nodes: Nodes,
  resolve: Res
) => ReadonlyArray<number>;
type BindingsOfFn = (
  node: Node,
  resolve: Res,
  consts?: Consts
) => ReadonlyArray<Binding>;
type HasPotentialFn = (
  seen: ReadonlySet<string>,
  hasComputed: boolean
) => boolean;
type MakeResolverFn = (
  aliases: AliasMap,
  shadowed: NodeSet,
  consts?: Consts
) => Res;

export interface HubDeps {
  readonly aliasesOf: AliasesOfFn;
  readonly analyzeEffectRunners: AnalyzeEffectRunnersFn;
  readonly bindingsOf: BindingsOfFn;
  readonly collectNodes: (root: unknown) => Nodes;
  readonly functions: ReadonlySet<string>;
  readonly globals: ReadonlySet<string>;
  readonly hasPotential: HasPotentialFn;
  readonly keyOf: KeyOfFn;
  readonly makeKeyOf: (consts?: Consts) => KeyOfFn;
  readonly makeResolver: MakeResolverFn;
  readonly ownsVars: (node: Node) => boolean;
  readonly resolveString: (v: unknown, consts?: Consts) => string | undefined;
  readonly shadowedLoaders: (nodes: Nodes) => NodeSet;
  readonly spread: (binding: Binding, bind: BindFn) => void;
  readonly staticString: (v: unknown) => string | undefined;
  readonly targetsOf: (target: unknown) => Nodes;
  readonly wrappers: ReadonlySet<string>;
  readonly writtenMembers: (nodes: Nodes) => NodeSet;
}

const collectAliasesFor = (program: unknown, hub: HubDeps): AliasMap => {
  const nodes = hub.collectNodes(program);
  const consts = constStringsOf(nodes, hub);
  return hub.aliasesOf(nodes, hub.shadowedLoaders(nodes), consts);
};

const runPotentialAndScan = (
  nodes: Nodes,
  unhandled: ReadonlyArray<UnhandledAstNode<JsNode>>,
  unhandledOffsets: ReadonlyArray<number>,
  hub: HubDeps,
  onNode: (
    node: Node,
    resolve: Res,
    resolveKey: KeyOfFn,
    written: NodeSet,
    offsets: Array<number>
  ) => void,
  onPattern: (pattern: Node, chains: Chains, offsets: Array<number>) => void
): NondeterminismAnalysis => {
  const { hasComputed, seen } = collectSeenTokens(nodes);
  if (!hub.hasPotential(seen, hasComputed))
    return { offsets: unhandledOffsets, unhandled };
  const consts = constStringsOf(nodes, hub);
  const resolveKey = hub.makeKeyOf(consts);
  const shadowed = hub.shadowedLoaders(nodes);
  const resolve = hub.makeResolver(
    hub.aliasesOf(nodes, shadowed, consts),
    shadowed,
    consts
  );
  const written = hub.writtenMembers(nodes);
  const offsets: Array<number> = [...unhandledOffsets];
  const checkBinding = makeBind(
    (pattern, chains) => onPattern(pattern, chains, offsets),
    resolveKey,
    (p) => {
      offsets.push(offsetOf(p));
    }
  );
  for (const node of nodes) {
    onNode(node, resolve, resolveKey, written, offsets);
    for (const b of hub.bindingsOf(node, resolve, consts))
      hub.spread(b, checkBinding);
  }
  mergeUniqueOffsets(offsets, hub.analyzeEffectRunners(nodes, resolve));
  return { offsets, unhandled };
};

export const ndSharedOps = {
  addRight,
  addWrittenMembers,
  anyParam,
  forObjectProps,
  hasAny,
  hasHoisted,
  isComputedMember,
  isDateMethod,
  isDateTarget,
  isFixedDateArgList,
  isReflectMethod,
  isStaticNonStringKey,
  isUnresolvedProp,
  joinTemplate,
  makeBind,
  makeModuleChains,
  nextFresh,
  propKey,
  resolveMember,
  runPotentialAndScan,
  sameChain,
  specLocal,
  startsWith,
  text,
  unwrap,
  walkJsRoot,
  withKey,
};
