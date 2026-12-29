import * as A from "effect/Array";
import { dual } from "effect/Function";
import * as Str from "effect/String";

import {
  type AstWalkControl,
  type AstWalkerAdapter,
  classifyAstNodeKind,
  classifyWithPreset,
  jsChildEntries,
  type JsNode,
  TS_JS_WALKER_PRESET,
  type UnhandledAstNode,
  walkAst,
} from "./ast-walker.ts";
import {
  type AstNode,
  type Binding,
  isComparison,
} from "./obligation-values.ts";

interface Site {
  readonly pos: number;
  readonly fnNode: AstNode | null;
  readonly loops: ReadonlyArray<AstNode>;
}
interface MemberWrite extends Site {
  readonly key: string | null;
}
interface Source {
  readonly pos: number;
  readonly detached: boolean;
}
interface MutationIndex {
  readonly sources: ReadonlyMap<string, ReadonlyArray<Source>>;
  readonly accessors: ReadonlySet<string | null>;
  readonly held: ReadonlySet<string | null>;
  readonly hookKeys: ReadonlySet<string | null>;
  readonly protoAccess: boolean;
  readonly writes: ReadonlyMap<string, ReadonlyArray<Site>>;
  readonly bare: ReadonlyMap<string, ReadonlyArray<Site>>;
  readonly members: ReadonlyArray<MemberWrite>;
  readonly fnLoops: ReadonlyMap<AstNode, ReadonlyArray<AstNode>>;
  readonly fnParents: ReadonlyMap<AstNode, AstNode | null>;
}

const TRANSPARENT = new Set([
  "ParenthesizedExpression",
  "TSAsExpression",
  "TSSatisfiesExpression",
  "TSNonNullExpression",
  "TSTypeAssertion",
  "TSInstantiationExpression",
  "ChainExpression",
]);
const LOOPS = new Set([
  "ForStatement",
  "ForInStatement",
  "ForOfStatement",
  "WhileStatement",
  "DoWhileStatement",
]);
const FAILURES = new Set([
  "fail",
  "die",
  "failSync",
  "dieMessage",
  "failCause",
]);
export const TRIGGERS = new Set([
  "Verify",
  "exploreModel",
  "checkTape",
  "checkTapeProof",
  "FastCheck",
  "fast-check",
  "fc",
]);
export const EXPLORERS = new Set(["Verify.model", "exploreModel"]);
export const NAMED_APIS = new Set([
  "Verify",
  "exploreModel",
  "checkTape",
  "checkTapeProof",
  "assert",
  "expect",
]);
export const API_ROOTS = new Set([
  "Verify",
  "fc",
  "assert",
  "Object",
  "Math",
  "Reflect",
]);
export const EFFECT_FUNCTIONS = new Set([
  "Effect.fn",
  "Effect.fnUntraced",
  "Effect.fnUntracedEager",
]);
export const CHECK_KEYS = [
  "check",
  "assert",
  "invariant",
  "property",
  "prove",
  "holds",
  "predicate",
] as const;
export const INIT_KEYS = ["init", "initial", "state", "vars"] as const;
export const RESHAPERS = new Set([
  "Object.defineProperty",
  "Object.defineProperties",
  "Object.setPrototypeOf",
  "Reflect.defineProperty",
  "Reflect.setPrototypeOf",
]);
export const MODULE_ROOTS = new Set([...API_ROOTS, "Effect"]);
const EQUALITIES = new Set(["eq", "Eq", "equals", "is"]);
const CONTEXT_CALLS = new Set([
  "checkTape",
  "checkTapeProof",
  "exploreModel",
  "asyncProperty",
]);
const OBLIGATION_TYPE_EDGES = new Set([
  "typeAnnotation",
  "returnType",
  "typeParameters",
  "typeArguments",
  "implements",
]);
const isTypeEdge = (edge: string): boolean => {
  const bracket = Str.indexOf("[")(edge);
  const key =
    bracket._tag === "Some" ? Str.slice(0, bracket.value)(edge) : edge;
  return OBLIGATION_TYPE_EDGES.has(key);
};
const OBLIGATION_CLASSIFICATION = classifyWithPreset({
  extraProvenInert: ["Import"],
  preset: TS_JS_WALKER_PRESET,
});
export const OBLIGATION_RUNTIME_ADAPTER: AstWalkerAdapter<JsNode> = {
  ...TS_JS_WALKER_PRESET.adapter,
  childrenOf: (node) =>
    A.filter(jsChildEntries(node), (entry) => !isTypeEdge(entry.edge)),
};
export const isClassifiedObligationNode = (node: AstNode): boolean =>
  classifyAstNodeKind({
    kind: typeOf(node),
    table: OBLIGATION_CLASSIFICATION,
  })._tag === "Classified";
export const findUnhandledObligationNodes = (
  program: AstNode
): ReadonlyArray<UnhandledAstNode<JsNode>> =>
  walkAst({
    adapter: TS_JS_WALKER_PRESET.adapter,
    classification: OBLIGATION_CLASSIFICATION,
    root: program,
  }).unhandled;

export const isNode = (v: unknown): v is AstNode =>
  typeof v === "object" && v !== null && !A.isArray(v);
export const typeOf = (n: unknown): string =>
  isNode(n) && typeof n["type"] === "string" ? n["type"] : "";
export const textOf: {
  (key: string): (n: unknown) => string;
  (n: unknown, key: string): string;
} = dual(2, (n: unknown, key: string): string => {
  const v = isNode(n) ? n[key] : undefined;
  return typeof v === "string" ? v : "";
});
export const nodesOf: {
  (key: string): (n: unknown) => ReadonlyArray<unknown>;
  (n: unknown, key: string): ReadonlyArray<unknown>;
} = dual(2, (n: unknown, key: string): ReadonlyArray<unknown> => {
  const v = isNode(n) ? n[key] : undefined;
  return A.isArray(v) ? v : [];
});
export const startOf = (n: unknown): number =>
  isNode(n) && typeof n["start"] === "number" ? n["start"] : 0;
const endOf = (n: unknown): number =>
  isNode(n) && typeof n["end"] === "number"
    ? n["end"]
    : Number.POSITIVE_INFINITY;
export const isFunction = (n: unknown): n is AstNode => {
  const type = typeOf(n);
  return (
    type === "FunctionDeclaration" ||
    type === "FunctionExpression" ||
    type === "ArrowFunctionExpression"
  );
};
export const unwrap = (n: unknown): unknown => {
  let cur = n;
  while (isNode(cur) && TRANSPARENT.has(typeOf(cur))) cur = cur["expression"];
  return cur;
};
const CHILDREN = new WeakMap<AstNode, ReadonlyArray<AstNode>>();
export const childrenOf = (n: AstNode): ReadonlyArray<AstNode> => {
  const known = CHILDREN.get(n);
  if (known !== undefined) return known;
  const children = A.map(
    OBLIGATION_RUNTIME_ADAPTER.childrenOf(n),
    (entry) => entry.node
  );
  CHILDREN.set(n, children);
  return children;
};
const perNode = <T>(ask: (n: AstNode) => T): ((n: AstNode) => T) => {
  const known = new WeakMap<AstNode, { readonly answer: T }>();
  return (n) => {
    const hit = known.get(n);
    if (hit !== undefined) return hit.answer;
    const answer = ask(n);
    known.set(n, { answer });
    return answer;
  };
};
export const propertyName = (name: string): string =>
  /^[@#\\]/u.test(name) ? `\\${name}` : name;
export const staticKey = (member: AstNode): string | null => {
  const key = member["property"] ?? member["key"];
  if (member["computed"] === true) {
    const inner = unwrap(key);
    if (typeOf(inner) !== "Literal" || !isNode(inner)) return null;
    const v = inner["value"];
    return typeof v === "string" || typeof v === "number"
      ? propertyName(String(v))
      : null;
  }
  if (typeOf(key) === "PrivateIdentifier") return `#${textOf(key, "name")}`;
  if (typeOf(key) === "Identifier") return textOf(key, "name");
  const v = isNode(key) ? key["value"] : undefined;
  return typeof v === "string" || typeof v === "number"
    ? propertyName(String(v))
    : null;
};
const calleeName = (call: AstNode): string => {
  const callee = unwrap(call["callee"]);
  if (typeOf(callee) === "Identifier") return textOf(callee, "name");
  return isNode(callee) && typeOf(callee) === "MemberExpression"
    ? (staticKey(callee) ?? "")
    : "";
};
const rootName = (n: unknown): string => {
  let cur = unwrap(n);
  while (isNode(cur)) {
    const type = typeOf(cur);
    if (type === "Identifier") return textOf(cur, "name");
    if (type === "MemberExpression") cur = unwrap(cur["object"]);
    else if (type === "CallExpression") cur = unwrap(cur["callee"]);
    else return "";
  }
  return "";
};
const isTapeSpec = (spec: AstNode): boolean => {
  if (typeOf(spec) !== "ObjectExpression") return false;
  const keys = A.map(nodesOf(spec, "properties"), (p) =>
    isNode(p) && typeOf(p) === "Property" ? staticKey(p) : null
  );
  return keys.includes("gen") && keys.includes("prop");
};
const isContextCall = (call: AstNode): boolean => {
  const name = calleeName(call);
  if (CONTEXT_CALLS.has(name)) return true;
  const root = rootName(call["callee"]);
  return (
    (root === "Verify" && name === "model") ||
    ((root === "fc" || root === "FastCheck") && name === "assert")
  );
};
const someNode = (
  n: AstNode,
  test: (x: AstNode) => boolean,
  descend: (x: AstNode) => boolean = () => true
): boolean =>
  test(n) ||
  (descend(n) && A.some(childrenOf(n), (c) => someNode(c, test, descend)));
export const hasContextCall = (n: AstNode): boolean =>
  someNode(
    n,
    (x) => isTapeSpec(x) || (typeOf(x) === "CallExpression" && isContextCall(x))
  );
export const hasObligation = (n: AstNode): boolean =>
  someNode(n, (x) => {
    const type = typeOf(x);
    if (type === "ThrowStatement" || isTapeSpec(x)) return true;
    if (type === "ReturnStatement") {
      const arg = unwrap(x["argument"]);
      return isNode(arg) && arg["value"] === false;
    }
    if (type !== "CallExpression") return false;
    const root = rootName(x["callee"]);
    return (
      root === "assert" ||
      root === "expect" ||
      FAILURES.has(calleeName(x)) ||
      isContextCall(x)
    );
  });
export const comparesValues = (n: unknown): boolean => {
  const root = unwrap(n);
  return (
    isNode(root) &&
    someNode(
      root,
      (x) =>
        (typeOf(x) === "BinaryExpression" && isComparison(x["operator"])) ||
        (typeOf(x) === "LogicalExpression" && x["operator"] === "||") ||
        (typeOf(x) === "CallExpression" && EQUALITIES.has(calleeName(x))),
      (x) => !isFunction(x)
    )
  );
};
export const breaksOut = (n: AstNode): boolean =>
  someNode(
    n,
    (x) => typeOf(x) === "BreakStatement",
    (x) => !isFunction(x) && !LOOPS.has(typeOf(x))
  );
export const suspends = (n: AstNode): boolean =>
  someNode(
    n,
    (x) =>
      typeOf(x) === "CallExpression" ||
      typeOf(x) === "NewExpression" ||
      typeOf(x) === "TaggedTemplateExpression" ||
      typeOf(x) === "YieldExpression" ||
      typeOf(x) === "AwaitExpression"
  );
export const leaves = (n: unknown): boolean =>
  isNode(n) &&
  someNode(
    n,
    (x) =>
      typeOf(x) === "ReturnStatement" ||
      typeOf(x) === "ThrowStatement" ||
      typeOf(x) === "BreakStatement" ||
      typeOf(x) === "ContinueStatement",
    (x) => !isFunction(x)
  );
export const usesReceiver = (n: AstNode): boolean =>
  someNode(
    n,
    (x) =>
      typeOf(x) === "ThisExpression" ||
      (typeOf(x) === "Identifier" && textOf(x, "name") === "arguments"),
    (x) => x === n || typeOf(x) !== "FunctionExpression"
  );
export const isOptional = (n: unknown): boolean => {
  let cur = n;
  while (isNode(cur)) {
    if (cur["optional"] === true) return true;
    const type = typeOf(cur);
    if (type === "MemberExpression") cur = cur["object"];
    else if (type === "CallExpression") cur = cur["callee"];
    else if (type === "TSNonNullExpression") cur = cur["expression"];
    else return false;
  }
  return false;
};
const isDetached = (n: unknown): boolean => {
  const x = unwrap(n);
  if (!isNode(x)) return true;
  switch (typeOf(x)) {
    case "Literal":
      return x["regex"] === undefined;
    case "TemplateLiteral":
    case "BinaryExpression":
    case "UpdateExpression":
    case "UnaryExpression":
    case "AwaitExpression":
    case "YieldExpression":
    case "NewExpression":
      return true;
    case "Identifier":
      return textOf(x, "name") === "undefined";
    case "ConditionalExpression":
      return isDetached(x["consequent"]) && isDetached(x["alternate"]);
    case "LogicalExpression":
      return isDetached(x["left"]) && isDetached(x["right"]);
    default:
      return false;
  }
};
export const IMPURE = new Set([
  "NewExpression",
  "TaggedTemplateExpression",
  "YieldExpression",
  "AwaitExpression",
  "ImportExpression",
  "ForOfStatement",
  "SpreadElement",
  "ClassExpression",
  "ClassDeclaration",
]);
export const localNames = perNode((fn): ReadonlySet<string> => {
  const out = new Set<string>();
  const visit = (n: AstNode): void => {
    const type = typeOf(n);
    const declares =
      type === "VariableDeclarator" || type === "FunctionDeclaration";
    if (declares) for (const name of patternNames(n["id"])) out.add(name);
    if (type === "CatchClause")
      for (const name of patternNames(n["param"])) out.add(name);
    if (isFunction(n))
      for (const p of nodesOf(n, "params"))
        for (const name of patternNames(p)) out.add(name);
    for (const c of childrenOf(n)) visit(c);
  };
  for (const c of childrenOf(fn)) visit(c);
  for (const p of nodesOf(fn, "params"))
    for (const name of patternNames(p)) out.add(name);
  return out;
});
export const mentions = (input: {
  readonly program: AstNode;
  readonly names: ReadonlySet<string>;
}): boolean =>
  someNode(input.program, (x) => {
    const type = typeOf(x);
    if (type === "Identifier") return input.names.has(textOf(x, "name"));
    return type === "Literal" && input.names.has(textOf(x, "value"));
  });

export const statesTape = (program: AstNode): boolean =>
  mentions({ program, names: new Set(["gen"]) }) &&
  mentions({ program, names: new Set(["prop"]) });

const FC_MEMBERS = new Set([
  "property",
  "asyncProperty",
  "assert",
  "check",
  "pre",
]);
const DIRECT_TRIGGERS = new Set([
  "Verify",
  "exploreModel",
  "checkTape",
  "checkTapeProof",
  "FastCheck",
  "fast-check",
]);
const TAPE_KEYS = new Set(["gen", "prop"]);
const SPECIFIER_TRAVERSE_KINDS = [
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
] as const;

const TRIGGER_CLASSIFICATION = classifyWithPreset({
  extraProvenInert: ["Import"],
  handled: [
    ...SPECIFIER_TRAVERSE_KINDS,
    "AssignmentExpression",
    "Identifier",
    "Literal",
    "MemberExpression",
    "Property",
  ],
  preset: TS_JS_WALKER_PRESET,
});

const MUTATION_CLASSIFICATION = classifyWithPreset({
  extraProvenInert: ["Import"],
  handled: [...SPECIFIER_TRAVERSE_KINDS],
  preset: TS_JS_WALKER_PRESET,
});

export const hasObligationTrigger = (program: AstNode): boolean => {
  const s = {
    direct: false,
    fc: false,
    fcMember: false,
    fcComputed: false,
    genSlot: false,
    propSlot: false,
    unhandled: false,
  };
  const done = () =>
    s.unhandled ||
    s.direct ||
    (s.fc && (s.fcMember || s.fcComputed)) ||
    (s.genSlot && s.propSlot);
  const noteName = (name: string) => {
    if (DIRECT_TRIGGERS.has(name)) s.direct = true;
    else if (name === "fc") s.fc = true;
    if (FC_MEMBERS.has(name)) s.fcMember = true;
  };
  const walk = (root: unknown, skipIdent: boolean): void => {
    if (done() || !isNode(root)) return;
    const result = walkAst({
      adapter: OBLIGATION_RUNTIME_ADAPTER,
      classification: TRIGGER_CLASSIFICATION,
      handlers: {
        AssignmentExpression: (node): AstWalkControl => {
          if (done()) return "stop";
          const left = unwrap(node["left"]);
          if (
            isNode(left) &&
            left["type"] === "MemberExpression" &&
            left["computed"] !== true
          ) {
            const key = staticKey(left);
            if (key !== null && TAPE_KEYS.has(key)) {
              if (key === "gen") s.genSlot = true;
              else s.propSlot = true;
            }
            walk(left["object"], false);
            walk(node["right"], false);
            return "stop";
          }
          return "continue";
        },
        Identifier: (node, ctx): AstWalkControl => {
          const name = node["name"];
          if (typeof name === "string") {
            noteName(name);
            if (!(skipIdent && ctx.depth === 0)) {
              if (name === "gen") s.genSlot = true;
              else if (name === "prop") s.propSlot = true;
            }
          }
          return "stop";
        },
        Literal: (node): AstWalkControl => {
          const val = node["value"];
          if (typeof val === "string") {
            noteName(val);
            if (val === "gen") s.genSlot = true;
            else if (val === "prop") s.propSlot = true;
          }
          return "stop";
        },
        MemberExpression: (node): AstWalkControl => {
          if (done()) return "stop";
          walk(node["object"], false);
          if (node["computed"] === true) {
            s.fcComputed = true;
            walk(node["property"], false);
          } else walk(node["property"], true);
          return "stop";
        },
        Property: (node): AstWalkControl => {
          if (done()) return "stop";
          const key = staticKey(node);
          if (key !== null) {
            noteName(key);
            if (key === "gen") s.genSlot = true;
            else if (key === "prop") s.propSlot = true;
          }
          if (node["computed"] === true) {
            s.fcComputed = true;
            walk(node["key"], false);
          }
          walk(node["value"], false);
          return "stop";
        },
        TemplateElement: (node): AstWalkControl => {
          const val = node["value"];
          if (isNode(val) && typeof val["cooked"] === "string") {
            const cooked = val["cooked"];
            noteName(cooked);
            if (cooked === "gen") s.genSlot = true;
            else if (cooked === "prop") s.propSlot = true;
          }
          return "stop";
        },
      },
      root,
    });
    if (!result.ok) s.unhandled = true;
  };
  walk(program, false);
  return done();
};

export const patternNames = (pattern: unknown): ReadonlyArray<string> => {
  const p = unwrap(pattern);
  if (!isNode(p)) return [];
  switch (typeOf(p)) {
    case "Identifier":
      return [textOf(p, "name")];
    case "ObjectPattern":
      return A.flatMap(nodesOf(p, "properties"), (x) =>
        patternNames(typeOf(x) === "Property" && isNode(x) ? x["value"] : x)
      );
    case "ArrayPattern":
      return A.flatMap(nodesOf(p, "elements"), patternNames);
    case "AssignmentPattern":
      return patternNames(p["left"]);
    case "RestElement":
      return patternNames(p["argument"]);
    case "TSParameterProperty":
      return patternNames(p["parameter"]);
    default:
      return [];
  }
};
export const patternMembers = (pattern: unknown): ReadonlyArray<AstNode> => {
  const p = unwrap(pattern);
  if (!isNode(p)) return [];
  switch (typeOf(p)) {
    case "MemberExpression":
      return [p];
    case "ObjectPattern":
      return A.flatMap(nodesOf(p, "properties"), (x) =>
        patternMembers(typeOf(x) === "Property" && isNode(x) ? x["value"] : x)
      );
    case "ArrayPattern":
      return A.flatMap(nodesOf(p, "elements"), patternMembers);
    case "AssignmentPattern":
      return patternMembers(p["left"]);
    case "RestElement":
      return patternMembers(p["argument"]);
    default:
      return [];
  }
};
const bareNames = (n: unknown): ReadonlyArray<string> => {
  const x = unwrap(n);
  if (!isNode(x) || isFunction(x)) return [];
  const type = typeOf(x);
  if (type === "Identifier") return [textOf(x, "name")];
  if (type === "MemberExpression" || type === "CallExpression") return [];
  return A.flatMap(childrenOf(x), bareNames);
};

const isPrimitiveLiteral = (n: unknown): boolean => {
  const x = unwrap(n);
  if (!isNode(x)) return false;
  const type = typeOf(x);
  if (type === "Literal") return x["regex"] === undefined;
  if (
    type === "UnaryExpression" &&
    (x["operator"] === "-" ||
      x["operator"] === "+" ||
      x["operator"] === "!" ||
      x["operator"] === "~" ||
      x["operator"] === "void")
  )
    return isPrimitiveLiteral(x["argument"]);
  return false;
};
const PROTO_IDS = new Set([
  "RegExp",
  "getPrototypeOf",
  "setPrototypeOf",
  "__proto__",
  "defineProperty",
  "defineProperties",
  "Reflect",
]);
const PROTO_MEMBERS = new Set([
  "__proto__",
  "constructor",
  "getPrototypeOf",
  "setPrototypeOf",
  "defineProperty",
  "defineProperties",
]);

const collectMutations = (program: AstNode): MutationIndex => {
  const writes = new Map<string, Array<Site>>();
  const bare = new Map<string, Array<Site>>();
  const members: Array<MemberWrite> = [];
  const sources = new Map<string, Array<Source>>();
  const accessors = new Set<string | null>();
  const held = new Set<string | null>();
  const hookKeys = new Set<string | null>();
  let protoAccess = false;
  const supply = (pattern: unknown, value: unknown, pos: number) => {
    const detached =
      typeOf(unwrap(pattern)) === "Identifier" && isDetached(value);
    for (const name of patternNames(pattern)) {
      const list = sources.get(name);
      if (list === undefined) sources.set(name, [{ pos, detached }]);
      else list.push({ pos, detached });
    }
  };
  const fnLoops = new Map<AstNode, ReadonlyArray<AstNode>>();
  const fnParents = new Map<AstNode, AstNode | null>();
  const put = (
    into: Map<string, Array<Site>>,
    names: ReadonlyArray<string>,
    site: Site
  ) => {
    for (const name of names) {
      const list = into.get(name);
      if (list === undefined) into.set(name, [site]);
      else list.push(site);
    }
  };
  const enclosingFn = new Map<AstNode, AstNode | null>();
  const enclosingLoops = new Map<AstNode, ReadonlyArray<AstNode>>();
  const walked = walkAst({
    adapter: OBLIGATION_RUNTIME_ADAPTER,
    classification: MUTATION_CLASSIFICATION,
    onVisit: (n, _role, ctx) => {
      const parent = ctx.ancestors.at(-1);
      const fnNode =
        parent === undefined ? null : (enclosingFn.get(parent) ?? null);
      const loops =
        parent === undefined ? [] : (enclosingLoops.get(parent) ?? []);
      const site: Site = { pos: startOf(n), fnNode, loops };
      const target = (pattern: unknown) => {
        put(writes, patternNames(pattern), site);
        for (const m of patternMembers(pattern))
          members.push({ ...site, key: staticKey(m) });
      };
      const type = typeOf(n);
      if (isFunction(n))
        for (const p of nodesOf(n, "params")) supply(p, n, startOf(p));
      if (type === "ImportDeclaration")
        for (const x of nodesOf(n, "specifiers"))
          if (isNode(x)) supply(x["local"], undefined, site.pos);
      if (type === "VariableDeclarator") supply(n["id"], n["init"], site.pos);
      if (type === "AssignmentExpression") {
        const op = textOf(n, "operator");
        const copies =
          op === "=" || op === "||=" || op === "&&=" || op === "??=";
        supply(n["left"], copies ? n["right"] : undefined, site.pos);
        if (!isPrimitiveLiteral(n["right"]))
          for (const m of patternMembers(n["left"])) hookKeys.add(staticKey(m));
      }
      if (type === "Property" || type === "PropertyDefinition") {
        const key = staticKey(n);
        held.add(key);
        if (!isPrimitiveLiteral(n["value"])) hookKeys.add(key);
      }
      if (type === "MethodDefinition") hookKeys.add(staticKey(n));
      if (type === "ClassDeclaration") supply(n["id"], undefined, site.pos);
      if (n["kind"] === "get" || n["kind"] === "set")
        accessors.add(staticKey(n));
      if (type === "Identifier" && PROTO_IDS.has(textOf(n, "name")))
        protoAccess = true;
      if (type === "MemberExpression" && PROTO_MEMBERS.has(staticKey(n) ?? ""))
        protoAccess = true;
      if (type === "AssignmentExpression") target(n["left"]);
      else if (
        type === "UpdateExpression" ||
        (type === "UnaryExpression" && n["operator"] === "delete")
      )
        target(n["argument"]);
      else if (type === "ForInStatement" || type === "ForOfStatement") {
        if (typeOf(n["left"]) !== "VariableDeclaration") target(n["left"]);
      } else if (type === "VariableDeclaration" && n["kind"] === "var") {
        for (const d of nodesOf(n, "declarations"))
          if (isNode(d) && isNode(d["init"]))
            put(writes, patternNames(d["id"]), site);
      } else if (type === "CallExpression" || type === "NewExpression") {
        put(bare, A.flatMap(nodesOf(n, "arguments"), bareNames), site);
        const callee = unwrap(n["callee"]);
        if (isNode(callee) && typeOf(callee) === "MemberExpression") {
          put(bare, bareNames(callee["object"]), site);
          const objName = rootName(callee["object"]);
          const keyName = staticKey(callee);
          if (RESHAPERS.has(`${objName}.${keyName ?? ""}`)) hookKeys.add(null);
        }
      }
      if (isFunction(n)) {
        fnLoops.set(n, loops);
        fnParents.set(n, fnNode);
      }
      enclosingFn.set(n, isFunction(n) ? n : fnNode);
      enclosingLoops.set(n, LOOPS.has(type) ? [...loops, n] : loops);
    },
    root: program,
  });
  if (!walked.ok) {
    protoAccess = true;
    accessors.add(null);
    hookKeys.add(null);
  }
  return {
    writes,
    bare,
    members,
    fnLoops,
    fnParents,
    sources,
    accessors,
    held,
    hookKeys,
    protoAccess,
  };
};

const encloses = (
  index: MutationIndex,
  outer: AstNode | null,
  inner: AstNode
): boolean => {
  if (outer === null) return true;
  let cur: AstNode | null | undefined = inner;
  while (cur !== null && cur !== undefined) {
    if (cur === outer) return true;
    cur = index.fnParents.get(cur);
  }
  return false;
};
const mayRunLater = (
  index: MutationIndex,
  site: Site,
  fnNode: AstNode
): boolean => {
  if (site.pos >= startOf(fnNode)) return true;
  if (!encloses(index, site.fnNode, fnNode)) return true;
  const loops = index.fnLoops.get(fnNode) ?? [];
  return A.some(site.loops, (l) => loops.includes(l));
};
const inside = (n: AstNode, site: Site): boolean =>
  site.pos >= startOf(n) && site.pos < endOf(n);
export const indexMutations = (program: AstNode) => {
  const index = collectMutations(program);
  const laterSites = (sites: ReadonlyMap<string, ReadonlyArray<Site>>) => {
    const namesOf = perNode(() => new Map<string, ReadonlyArray<Site>>());
    return (b: Binding, fnNode: AstNode): boolean => {
      if (!sites.has(b.name)) return false;
      const names = namesOf(fnNode);
      let known = names.get(b.name);
      if (known === undefined) {
        known = A.filter(sites.get(b.name) ?? [], (w) =>
          mayRunLater(index, w, fnNode)
        );
        names.set(b.name, known);
      }
      return known.length > 0 && A.some(known, (w) => inside(b.scopeNode, w));
    };
  };
  const keysOf = (sites: ReadonlyArray<MemberWrite>) =>
    new Set(A.map(sites, (w) => w.key));
  const memberKeys = keysOf(index.members);
  const holders = new Set([...index.held, ...memberKeys]);
  const written = new WeakMap<Binding, boolean>();
  return {
    mayHold: (key: string): boolean => holders.has(key) || holders.has(null),
    mayWriteMember: (key: string): boolean =>
      memberKeys.has(key) || memberKeys.has(null),
    mayHookKey: (key: string): boolean =>
      index.hookKeys.has(key) || index.hookKeys.has(null),
    mayAccessProto: index.protoAccess,
    hasAccessor: (key: string | null): boolean =>
      index.accessors.size > 0 &&
      (key === null || index.accessors.has(null) || index.accessors.has(key)),
    mayAlias: (b: Binding): boolean => {
      const known = A.filter(index.sources.get(b.name) ?? [], ({ pos }) =>
        inside(b.scopeNode, { pos, fnNode: null, loops: [] })
      );
      return known.length === 0 || A.some(known, (x) => !x.detached);
    },
    isWritten: (b: Binding): boolean => {
      const known = written.get(b);
      if (known !== undefined) return known;
      const found = A.some(index.writes.get(b.name) ?? [], (w) =>
        inside(b.scopeNode, w)
      );
      written.set(b, found);
      return found;
    },
    writtenInClosure: (b: Binding): boolean =>
      A.some(
        index.writes.get(b.name) ?? [],
        (w) => inside(b.scopeNode, w) && w.fnNode !== b.fnNode
      ),
    writtenLater: laterSites(index.writes),
    sharedLater: laterSites(index.bare),
    membersWrittenLater: (fnNode: AstNode): ReadonlySet<string | null> =>
      keysOf(A.filter(index.members, (w) => mayRunLater(index, w, fnNode))),
    mutatedWithin: (n: AstNode) => ({
      names: new Set(
        A.flatMap([...index.writes], ([name, sites]) =>
          A.some(sites, (w) => inside(n, w)) ? [name] : []
        )
      ),
      keys: keysOf(A.filter(index.members, (w) => inside(n, w))),
    }),
  };
};

export const hoistedVars = perNode((body): ReadonlyArray<string> => {
  const out: Array<string> = [];
  const visit = (n: AstNode): void => {
    if (typeOf(n) === "VariableDeclaration" && n["kind"] === "var")
      for (const d of nodesOf(n, "declarations"))
        if (isNode(d)) out.push(...patternNames(d["id"]));
    if (!isFunction(n)) for (const c of childrenOf(n)) visit(c);
  };
  for (const c of childrenOf(body)) visit(c);
  return out;
});
export const declaredNames = (
  statements: ReadonlyArray<unknown>
): ReadonlyArray<string> =>
  A.flatMap(statements, (raw): ReadonlyArray<string> => {
    if (!isNode(raw)) return [];
    const type = typeOf(raw);
    const n =
      Str.startsWith("Export")(type) && isNode(raw["declaration"])
        ? raw["declaration"]
        : raw;
    switch (typeOf(n)) {
      case "VariableDeclaration":
        return n["kind"] === "var"
          ? []
          : A.flatMap(nodesOf(n, "declarations"), (d) =>
              isNode(d) ? patternNames(d["id"]) : []
            );
      case "FunctionDeclaration":
      case "ClassDeclaration":
      case "TSEnumDeclaration":
      case "TSModuleDeclaration":
        return patternNames(n["id"]);
      case "ImportDeclaration":
        return A.flatMap(nodesOf(n, "specifiers"), (s) =>
          isNode(s) ? patternNames(s["local"]) : []
        );
      default:
        return [];
    }
  });
