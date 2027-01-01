import * as A from "effect/Array";
import * as Str from "effect/String";

import {
  classifyWithPreset,
  jsKind,
  type JsNode,
  TS_JS_WALKER_PRESET,
} from "./ast-walker.ts";

export type PolicyFieldReadCode =
  | "analysis-budget-exceeded"
  | "dead-policy-field"
  | "dynamic-policy-key"
  | "evaluator-not-found"
  | "invalid-declared-fields"
  | "parse-error"
  | "policy-escape"
  | "policy-mutation"
  | "undeclared-policy-field"
  | "unhandled-syntax"
  | "unread-policy-field";

export interface PolicyFieldReadDiagnostic {
  readonly code: PolicyFieldReadCode;
  readonly line: number;
  readonly subject: string;
}

export interface PolicyFieldReadInput {
  readonly declaredFields: ReadonlyArray<string>;
  readonly evaluator: string;
  readonly filename: string;
  readonly parameter: number;
  readonly policyPath: ReadonlyArray<string>;
  readonly source: string;
}

export interface PolicyFieldReadReport {
  readonly accepted: boolean;
  readonly deadFields: ReadonlyArray<string>;
  readonly diagnostics: ReadonlyArray<PolicyFieldReadDiagnostic>;
}

export type Deps = ReadonlySet<string>;
export type Fn = {
  readonly _tag: "Fn";
  readonly node: JsNode;
  readonly scope: Scope;
};
export interface Obj {
  readonly _tag: "Obj";
  readonly props: Map<string, Val>;
  readonly rest: Array<Val>;
  readonly scope: Scope;
}
export type Ref =
  | { readonly _tag: "Policy"; readonly depth: number }
  | Fn
  | Obj;
export interface Val {
  readonly deps: Deps;
  readonly key?: string | undefined;
  readonly refs: ReadonlyArray<Ref>;
}
export interface Scope {
  readonly cells: Map<string, Val>;
  readonly parent?: Scope | undefined;
}
export type Write = (name: string, val: Val) => void;

export const MAX_STEPS = 1_000_000;
export const MAX_DEPTH = 1_000;
export const NONE: Deps = new Set();
export const EMPTY: Val = { deps: NONE, refs: [] };
export const UNDEFINED: Val = { ...EMPTY, key: "undefined" };
const words = (raw: string): ReadonlySet<string> =>
  new Set(Str.split(" ")(raw));
const FALSY = words(
  "undefined object:null boolean:false number:0 string: bigint:0"
);
const MUTATORS = words(
  "push unshift add clear delete pop set shift splice"
);
const TRANSPARENT = words(
  "ChainExpression ParenthesizedExpression TSAsExpression TSNonNullExpression TSSatisfiesExpression"
);
export const INERT = words(
  "<none> ClassDeclaration EmptyStatement FunctionDeclaration ImportDeclaration TSInterfaceDeclaration TSTypeAliasDeclaration"
);
export const CLASSIFICATION = classifyWithPreset({
  extraProvenInert: ["Import"],
  preset: TS_JS_WALKER_PRESET,
});

const strip = (value: unknown): JsNode => {
  if (typeof value !== "object" || value === null) return { type: "<none>" };
  const node: JsNode = { ...value };
  return TRANSPARENT.has(jsKind(node)) ? strip(node["expression"]) : node;
};
const at = (node: JsNode, key: string): JsNode => strip(node[key]);
const list = (node: JsNode, key: string): ReadonlyArray<JsNode> => {
  const value = node[key];
  return A.isArray(value) ? A.map(value, strip) : [];
};
const partsOf = (node: JsNode) =>
  [...list(node, "elements"), ...list(node, "properties")].entries();
const lineOf = (node: JsNode): number =>
  TS_JS_WALKER_PRESET.adapter.locationOf(node).line ?? 1;
const union = (...sets: ReadonlyArray<Deps>): Deps =>
  new Set(A.flatMap(sets, (set) => [...set]));
const opaque = (deps: Deps): Val => ({ deps, refs: [] });
const refer = (ref: Ref): Val => ({ deps: NONE, refs: [ref] });
const taint = (val: Val, deps: Deps): Val => ({
  ...val,
  deps: union(val.deps, deps),
});
const joinAll = (vals: ReadonlyArray<Val>): Val => ({
  deps: union(...A.map(vals, (val) => val.deps)),
  key: A.every(vals, (val) => val.key === vals[0]?.key)
    ? vals[0]?.key
    : undefined,
  refs: [...new Set(A.flatMap(vals, (val) => val.refs))],
});
const literal = (value: unknown): Val => ({
  ...EMPTY,
  key: `${typeof value}:${String(value)}`,
});
const truthOf = (val: Val): boolean | undefined =>
  val.key === undefined ? undefined : !FALSY.has(val.key);

export interface EvalHelpersCtx {
  readonly evaluate: (node: JsNode) => Val;
  readonly evaluateMember: (node: JsNode) => {
    readonly key: string | undefined;
    readonly receiver: Val;
    readonly val: Val;
  };
  readonly flatten: (root: Val, node: JsNode, fns?: Array<Fn>) => Deps;
  readonly branch: <T>(deps: Deps, run: () => T) => T;
  readonly invoke: (fn: Fn, args: (index: number) => Val) => Val;
  readonly makeObj: () => Obj;
  readonly pcOf: () => Deps;
  readonly bind: (pattern: JsNode, val: Val, write: Write) => void;
  readonly assign: Write;
  readonly partKey: (part: JsNode, index: number) => string | undefined;
  readonly setProp: (obj: Obj, key: string | undefined, val: Val) => void;
  readonly report: (
    code: PolicyFieldReadCode,
    node: JsNode,
    subject: string
  ) => void;
}

const external = (ctx: EvalHelpersCtx, node: JsNode, given: Val): Val => {
  const fns: Array<Fn> = [];
  const deps = ctx.flatten(given, node, fns);
  const pick = () => opaque(deps);
  const results = ctx.branch(deps, () =>
    A.map(fns, (fn) => ctx.flatten(ctx.invoke(fn, pick), node))
  );
  return { deps: union(deps, ...results), refs: [ctx.makeObj()] };
};

const evaluateCall = (ctx: EvalHelpersCtx, node: JsNode): Val => {
  const callee = at(node, "callee");
  const isMember = jsKind(callee) === "MemberExpression";
  const plain = isMember ? EMPTY : ctx.evaluate(callee);
  const {
    key,
    receiver,
    val: target,
  } = isMember
    ? ctx.evaluateMember(callee)
    : { key: undefined, receiver: plain, val: plain };
  const nodes = list(node, "arguments");
  const args = A.map(nodes, ctx.evaluate);
  const fns = A.filter(target.refs, (ref) => ref._tag === "Fn");
  if (fns.length > 0 && jsKind(node) === "CallExpression") {
    const isSpread = A.some(nodes, (arg) => jsKind(arg) === "SpreadElement");
    if (isSpread) ctx.report("unhandled-syntax", node, "SpreadElement");
    const pick = (index: number): Val => args[index] ?? UNDEFINED;
    return ctx.branch(target.deps, () =>
      taint(joinAll(A.map(fns, (fn) => ctx.invoke(fn, pick))), target.deps)
    );
  }
  const targets = MUTATORS.has(key ?? "") ? receiver.refs : [];
  for (const ref of targets)
    if (ref._tag === "Obj") ref.rest.push(taint(joinAll(args), ctx.pcOf()));
  return external(ctx, node, joinAll([receiver, ...args]));
};

const evaluateBinary = (ctx: EvalHelpersCtx, node: JsNode): Val => {
  const sides = A.map(["left", "right"], (side) =>
    ctx.evaluate(at(node, side))
  );
  const [left, right] = A.map(sides, (side) => side.key);
  const operator = node["operator"];
  const isEquality = operator === "===" || operator === "!==";
  if (isEquality && left !== undefined && right !== undefined)
    return literal((left === right) === (operator === "==="));
  return opaque(
    operator === "+"
      ? ctx.flatten(joinAll(sides), node)
      : union(...A.map(sides, (side) => side.deps))
  );
};

const evaluateAssignment = (ctx: EvalHelpersCtx, node: JsNode): Val => {
  const right = ctx.evaluate(at(node, "right"));
  const next =
    node["operator"] === "="
      ? right
      : opaque(
          ctx.flatten(joinAll([ctx.evaluate(at(node, "left")), right]), node)
        );
  ctx.bind(at(node, "left"), next, ctx.assign);
  return next;
};

const evaluateObject = (ctx: EvalHelpersCtx, node: JsNode): Val => {
  const obj = ctx.makeObj();
  for (const [index, part] of partsOf(node)) {
    const isSpread = jsKind(part) === "SpreadElement";
    const value = jsKind(part) === "Property" ? at(part, "value") : part;
    const key = isSpread ? undefined : ctx.partKey(part, index);
    ctx.setProp(obj, key, ctx.evaluate(value));
  }
  return refer(obj);
};

export const policyFieldReadOps = {
  at,
  list,
  partsOf,
  lineOf,
  union,
  opaque,
  refer,
  taint,
  joinAll,
  literal,
  truthOf,
  evaluateCall,
  evaluateBinary,
  evaluateAssignment,
  evaluateObject,
};
