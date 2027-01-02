import * as A from "effect/Array";

import {
  type AstWalkControl,
  classifyWithPreset,
  type JsNode,
  TS_JS_WALKER_PRESET,
  type UnhandledAstNode,
  walkAst,
} from "./ast-walker.ts";
import {
  API_ROOTS,
  breaksOut,
  CHECK_KEYS,
  childrenOf,
  CONTEXT_CALLS,
  declaredNames,
  EFFECT_FUNCTIONS,
  endOf,
  EQUALITIES,
  EXPLORERS,
  FAILURES,
  hoistedVars,
  IMPURE,
  INIT_KEYS,
  isClassifiedObligationNode,
  isFunction,
  isNode,
  isOptional,
  leaves,
  localNames,
  type MemberWrite,
  mentions,
  MODULE_ROOTS,
  type MutationIndex,
  NAMED_APIS,
  nodesOf,
  OBLIGATION_CLASSIFICATION,
  OBLIGATION_RUNTIME_ADAPTER,
  patternMembers,
  patternNames,
  perNode,
  RESHAPERS,
  type Site,
  SPECIFIER_TRAVERSE_KINDS,
  startOf,
  suspends,
  syntaxCoreOps,
  textOf,
  TRIGGERS,
  typeOf,
  unwrap,
  usesReceiver,
} from "./obligation-syntax-core.ts";
import {
  type AstNode,
  type Binding,
  isComparison,
} from "./obligation-values.ts";

export {
  API_ROOTS,
  breaksOut,
  CHECK_KEYS,
  childrenOf,
  declaredNames,
  EFFECT_FUNCTIONS,
  EXPLORERS,
  hoistedVars,
  IMPURE,
  INIT_KEYS,
  isClassifiedObligationNode,
  isFunction,
  isNode,
  isOptional,
  leaves,
  localNames,
  mentions,
  MODULE_ROOTS,
  NAMED_APIS,
  nodesOf,
  OBLIGATION_RUNTIME_ADAPTER,
  patternMembers,
  patternNames,
  RESHAPERS,
  startOf,
  suspends,
  textOf,
  TRIGGERS,
  typeOf,
  unwrap,
  usesReceiver,
};

const { checkDepth, collectMutations, someNode } = syntaxCoreOps;

export const findUnhandledObligationNodes = (
  program: AstNode
): ReadonlyArray<UnhandledAstNode<JsNode>> =>
  walkAst({
    adapter: TS_JS_WALKER_PRESET.adapter,
    classification: OBLIGATION_CLASSIFICATION,
    root: program,
  }).unhandled;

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

const isDetached = (n: unknown, depth = 0): boolean => {
  checkDepth(depth);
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
      return (
        isDetached(x["consequent"], depth + 1) &&
        isDetached(x["alternate"], depth + 1)
      );
    case "LogicalExpression":
      return (
        isDetached(x["left"], depth + 1) && isDetached(x["right"], depth + 1)
      );
    default:
      return false;
  }
};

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
  const walk = (root: unknown, skipIdent: boolean, depth = 0): void => {
    checkDepth(depth);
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
            walk(left["object"], false, depth + 1);
            walk(node["right"], false, depth + 1);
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
          walk(node["object"], false, depth + 1);
          if (node["computed"] === true) {
            s.fcComputed = true;
            walk(node["property"], false, depth + 1);
          } else walk(node["property"], true, depth + 1);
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
            walk(node["key"], false, depth + 1);
          }
          walk(node["value"], false, depth + 1);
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
  const index = collectMutations(program, { isDetached, staticKey, rootName });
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
