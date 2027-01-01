import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import {
  asJsNode,
  classifyWithPreset,
  jsKind,
  type JsNode,
  TS_JS_WALKER_PRESET,
  walkAst,
} from "./ast-walker.ts";
import { parseJsSync } from "./js-parse.ts";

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

type Deps = ReadonlySet<string>;
type Fn = { readonly _tag: "Fn"; readonly node: JsNode; readonly scope: Scope };
interface Obj {
  readonly _tag: "Obj";
  readonly props: Map<string, Val>;
  readonly rest: Array<Val>;
  readonly scope: Scope;
}
type Ref = { readonly _tag: "Policy"; readonly depth: number } | Fn | Obj;
interface Val {
  readonly deps: Deps;
  readonly key?: string | undefined;
  readonly refs: ReadonlyArray<Ref>;
}
interface Scope {
  readonly cells: Map<string, Val>;
  readonly parent?: Scope | undefined;
}
type Write = (name: string, val: Val) => void;

const MAX_STEPS = 1_000_000;
const MAX_DEPTH = 1_000;
const NONE: Deps = new Set();
const EMPTY: Val = { deps: NONE, refs: [] };
const UNDEFINED: Val = { ...EMPTY, key: "undefined" };
const words = (raw: string): ReadonlySet<string> =>
  new Set(Str.split(" ")(raw));
const FALSY = words(
  "undefined object:null boolean:false number:0 string: bigint:0"
);
const MUTATORS = words("push unshift add clear delete pop set shift splice");
const TRANSPARENT = words(
  "ChainExpression ParenthesizedExpression TSAsExpression TSNonNullExpression TSSatisfiesExpression"
);
const INERT = words(
  "<none> ClassDeclaration EmptyStatement FunctionDeclaration ImportDeclaration TSInterfaceDeclaration TSTypeAliasDeclaration"
);
const CLASSIFICATION = classifyWithPreset({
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
const settle = (vals: ReadonlyArray<Val>): Val => {
  const all = joinAll(vals);
  return all.key === undefined ? all : { ...EMPTY, key: all.key };
};

const interpret = (
  input: PolicyFieldReadInput,
  program: JsNode,
  report: (code: PolicyFieldReadCode, node: JsNode, subject: string) => void
): ReadonlyArray<string> => {
  const { declaredFields, evaluator, parameter, policyPath } = input;
  const fields = A.sort(A.dedupe(declaredFields), Order.String);
  const declared = new Set(fields);
  const reads = new Map<string, JsNode>();
  const live = new Set<string>();
  const active = new Set<unknown>();
  let steps = 0;
  let depth = 0;
  const makeFrame = (pc: Deps, parent?: Scope, exits: Array<Val> = []) => {
    const scope: Scope = { cells: new Map(), parent };
    return { ended: false, exits, jumps: NONE, pc, scope };
  };
  let frame = makeFrame(NONE);

  const pcOf = (): Deps => union(frame.pc, frame.jumps);
  const branch = <T>(deps: Deps, run: () => T): T => {
    const outer = frame;
    frame = makeFrame(union(pcOf(), deps), outer.scope, outer.exits);
    const out = run();
    outer.jumps = union(outer.jumps, frame.jumps);
    outer.ended = frame.ended;
    frame = outer;
    return out;
  };
  const member = (val: Val, key: string | undefined, node: JsNode): Val => {
    const read = (ref: Ref): Val => {
      if (ref._tag === "Fn") return EMPTY;
      if (ref._tag === "Obj") {
        const known = key === undefined ? undefined : ref.props.get(key);
        if (known !== undefined && ref.rest.length === 0) return known;
        const open = known ? [known] : [...ref.props.values()];
        const parts = key === undefined || known ? open : [];
        return { ...joinAll([...parts, ...ref.rest]), key: undefined };
      }
      if (key === undefined) report("dynamic-policy-key", node, evaluator);
      else if (ref.depth < policyPath.length)
        return key === policyPath[ref.depth]
          ? refer({ _tag: "Policy", depth: ref.depth + 1 })
          : EMPTY;
      else if (declared.has(key)) {
        const first = reads.get(key) ?? node;
        reads.set(key, lineOf(node) < lineOf(first) ? node : first);
        return opaque(new Set([key]));
      } else report("undeclared-policy-field", node, key);
      return EMPTY;
    };
    return taint(joinAll(A.map(val.refs, read)), val.deps);
  };
  const flatten = (root: Val, node: JsNode, fns: Array<Fn> = []): Deps => {
    const deps = new Set<string>();
    const seen = new Set<Ref>();
    const visit = (val: Val): void => {
      for (const dep of val.deps) deps.add(dep);
      for (const ref of val.refs) {
        if (seen.has(ref)) continue;
        seen.add(ref);
        if (ref._tag === "Fn") fns.push(ref);
        else if (ref._tag === "Policy")
          report("policy-escape", node, evaluator);
        else
          for (const part of [...ref.rest, ...ref.props.values()]) visit(part);
      }
    };
    visit(root);
    return deps;
  };

  const scopeOf = (name: string): Scope | undefined => {
    let scope: Scope | undefined = frame.scope;
    while (scope !== undefined && !scope.cells.has(name)) scope = scope.parent;
    return scope;
  };
  const lookup = (name: string): Val => scopeOf(name)?.cells.get(name) ?? EMPTY;
  const declare: Write = (name, val) => {
    frame.scope.cells.set(name, val);
  };
  const assign: Write = (name, val) => {
    const next = taint(val, pcOf());
    const scope = scopeOf(name);
    const parts = scope === frame.scope ? [next] : [lookup(name), next];
    scope?.cells.set(name, joinAll(parts));
  };
  const makeObj = (): Obj => ({
    _tag: "Obj",
    props: new Map(),
    rest: [],
    scope: frame.scope,
  });
  const nameOf = (node: JsNode): string =>
    typeof node["name"] === "string" ? node["name"] : "";
  const keyOf = (node: JsNode, slot: string): string | undefined => {
    const key = at(node, slot);
    if (node["computed"] !== true && jsKind(key) === "Identifier")
      return nameOf(key);
    const known = evaluate(key).key;
    return known === undefined ? undefined : Str.replace(/^\w+:/u, "")(known);
  };
  const setProp = (obj: Obj, key: string | undefined, val: Val): void => {
    const old = key === undefined ? undefined : obj.props.get(key);
    if (key === undefined) obj.rest.push(val);
    else obj.props.set(key, old === undefined ? val : joinAll([old, val]));
  };
  const partKey = (part: JsNode, index: number): string | undefined =>
    jsKind(part) === "Property" ? keyOf(part, "key") : String(index);
  const bind = (pattern: JsNode, val: Val, write: Write): void => {
    switch (jsKind(pattern)) {
      case "Identifier":
        write(nameOf(pattern), val);
        return;
      case "MemberExpression": {
        const { refs } = evaluate(at(pattern, "object"));
        const key = keyOf(pattern, "property");
        for (const ref of refs) {
          if (ref._tag === "Policy")
            report("policy-mutation", pattern, evaluator);
          if (ref._tag !== "Obj") continue;
          const isStrong = refs.length === 1 && ref.scope === frame.scope;
          if (isStrong) ref.props.delete(key ?? "");
          setProp(ref, key, taint(val, pcOf()));
        }
        return;
      }
      case "AssignmentPattern": {
        const parts = [val, evaluate(at(pattern, "right"))];
        bind(at(pattern, "left"), joinAll(parts), write);
        return;
      }
      case "Property":
        bind(at(pattern, "value"), val, write);
        return;
      case "RestElement":
        bind(at(pattern, "argument"), opaque(flatten(val, pattern)), write);
        return;
      case "ArrayPattern":
      case "ObjectPattern":
        for (const [index, part] of partsOf(pattern))
          if (jsKind(part) === "RestElement") bind(part, val, write);
          else bind(part, member(val, partKey(part, index), part), write);
        return;
      case "<none>":
        return;
      default:
        report("unhandled-syntax", pattern, jsKind(pattern));
    }
  };

  const invoke = (fn: Fn, args: (index: number) => Val): Val => {
    const id = fn.node["start"];
    if (active.has(id)) return EMPTY;
    active.add(id);
    const outer = frame;
    frame = makeFrame(pcOf(), fn.scope);
    for (const [index, param] of list(fn.node, "params").entries())
      bind(param, args(index), declare);
    const body = at(fn.node, "body");
    const isBlock = jsKind(body) === "BlockStatement";
    if (isBlock) runBlock(list(body, "body"));
    const last = isBlock ? UNDEFINED : evaluate(body);
    if (!frame.ended) frame.exits.push(taint(last, pcOf()));
    const { exits } = frame;
    frame = outer;
    active.delete(id);
    return settle(exits);
  };
  const external = (node: JsNode, given: Val): Val => {
    const fns: Array<Fn> = [];
    const deps = flatten(given, node, fns);
    const pick = () => opaque(deps);
    const results = branch(deps, () =>
      A.map(fns, (fn) => flatten(invoke(fn, pick), node))
    );
    return { deps: union(deps, ...results), refs: [makeObj()] };
  };
  const evaluateMember = (node: JsNode) => {
    const receiver = evaluate(at(node, "object"));
    const key = keyOf(node, "property");
    const isIndexed = node["computed"] === true;
    const index = isIndexed ? evaluate(at(node, "property")).deps : NONE;
    return { key, receiver, val: taint(member(receiver, key, node), index) };
  };
  const evaluateCall = (node: JsNode): Val => {
    const callee = at(node, "callee");
    const isMember = jsKind(callee) === "MemberExpression";
    const plain = isMember ? EMPTY : evaluate(callee);
    const {
      key,
      receiver,
      val: target,
    } = isMember
      ? evaluateMember(callee)
      : { key: undefined, receiver: plain, val: plain };
    const nodes = list(node, "arguments");
    const args = A.map(nodes, evaluate);
    const fns = A.filter(target.refs, (ref) => ref._tag === "Fn");
    if (fns.length > 0 && jsKind(node) === "CallExpression") {
      const isSpread = A.some(nodes, (arg) => jsKind(arg) === "SpreadElement");
      if (isSpread) report("unhandled-syntax", node, "SpreadElement");
      const pick = (index: number): Val => args[index] ?? UNDEFINED;
      return branch(target.deps, () =>
        taint(joinAll(A.map(fns, (fn) => invoke(fn, pick))), target.deps)
      );
    }
    const targets = MUTATORS.has(key ?? "") ? receiver.refs : [];
    for (const ref of targets)
      if (ref._tag === "Obj") ref.rest.push(taint(joinAll(args), pcOf()));
    return external(node, joinAll([receiver, ...args]));
  };
  const evaluateLogical = (node: JsNode): Val => {
    const left = evaluate(at(node, "left"));
    const right = () => evaluate(at(node, "right"));
    const isOr = node["operator"] === "||";
    if (node["operator"] === "??")
      return joinAll([left, branch(left.deps, right)]);
    if (left.key !== undefined) return truthOf(left) === isOr ? left : right();
    const other = branch(left.deps, right);
    const isFixed = other.key === `boolean:${String(isOr)}`;
    return isFixed ? other : joinAll([left, other]);
  };
  const evaluateBinary = (node: JsNode): Val => {
    const sides = A.map(["left", "right"], (side) => evaluate(at(node, side)));
    const [left, right] = A.map(sides, (side) => side.key);
    const operator = node["operator"];
    const isEquality = operator === "===" || operator === "!==";
    if (isEquality && left !== undefined && right !== undefined)
      return literal((left === right) === (operator === "==="));
    return opaque(
      operator === "+"
        ? flatten(joinAll(sides), node)
        : union(...A.map(sides, (side) => side.deps))
    );
  };
  const evaluateAssignment = (node: JsNode): Val => {
    const right = evaluate(at(node, "right"));
    const next =
      node["operator"] === "="
        ? right
        : opaque(flatten(joinAll([evaluate(at(node, "left")), right]), node));
    bind(at(node, "left"), next, assign);
    return next;
  };
  const evaluateObject = (node: JsNode): Val => {
    const obj = makeObj();
    for (const [index, part] of partsOf(node)) {
      const isSpread = jsKind(part) === "SpreadElement";
      const value = jsKind(part) === "Property" ? at(part, "value") : part;
      const key = isSpread ? undefined : partKey(part, index);
      setProp(obj, key, evaluate(value));
    }
    return refer(obj);
  };
  const evaluateChoice = (node: JsNode): Val => {
    const test = evaluate(at(node, "test"));
    const truth = truthOf(test);
    const [yes, no] = [at(node, "consequent"), at(node, "alternate")];
    if (truth !== undefined) return evaluate(truth ? yes : no);
    const run = (part: JsNode) => () => taint(evaluate(part), pcOf());
    const left = branch(test.deps, run(yes));
    const { ended } = frame;
    const right = branch(test.deps, run(no));
    frame.ended &&= ended;
    return settle([left, right]);
  };
  const functionOf = (node: JsNode): Val =>
    refer({ _tag: "Fn", node, scope: frame.scope });
  const evaluateKind = (node: JsNode): Val => {
    const operand = at(node, "argument");
    if (INERT.has(jsKind(node))) return UNDEFINED;
    switch (jsKind(node)) {
      case "BlockStatement":
        return branch(NONE, () => runBlock(list(node, "body")));
      case "ExpressionStatement":
        return evaluate(at(node, "expression"));
      case "VariableDeclaration":
        if (node["kind"] === "var") report("unhandled-syntax", node, "var");
        for (const part of list(node, "declarations"))
          bind(at(part, "id"), evaluate(at(part, "init")), declare);
        return UNDEFINED;
      case "ForOfStatement":
      case "ForStatement":
      case "WhileStatement":
        return runLoop(node);
      case "BreakStatement":
      case "ContinueStatement":
      case "ReturnStatement":
      case "ThrowStatement": {
        const val = taint(evaluate(operand), pcOf());
        if (jsKind(node) === "ReturnStatement") frame.exits.push(val);
        if (jsKind(node) === "ThrowStatement")
          for (const dep of flatten(val, node)) live.add(dep);
        frame.jumps = pcOf();
        frame.ended = true;
        return UNDEFINED;
      }
      case "Literal":
        return literal(node["value"]);
      case "Identifier":
        return lookup(nameOf(node));
      case "ArrowFunctionExpression":
      case "FunctionExpression":
        return functionOf(node);
      case "TemplateLiteral":
        for (const part of list(node, "expressions"))
          flatten(evaluate(part), part);
        return EMPTY;
      case "ArrayExpression":
      case "ObjectExpression":
        return evaluateObject(node);
      case "MemberExpression":
        return evaluateMember(node).val;
      case "CallExpression":
      case "NewExpression":
        return evaluateCall(node);
      case "SpreadElement":
        return opaque(flatten(evaluate(operand), node));
      case "UnaryExpression": {
        const val = evaluate(operand);
        if (node["operator"] === "void") return UNDEFINED;
        if (node["operator"] === "!" && val.key !== undefined)
          return literal(truthOf(val) === false);
        if (node["operator"] === "delete") bind(operand, EMPTY, assign);
        return opaque(val.deps);
      }
      case "BinaryExpression":
        return evaluateBinary(node);
      case "LogicalExpression":
        return evaluateLogical(node);
      case "ConditionalExpression":
      case "IfStatement":
        return evaluateChoice(node);
      case "AssignmentExpression":
        return evaluateAssignment(node);
      default:
        report("unhandled-syntax", node, jsKind(node));
        return EMPTY;
    }
  };
  const evaluate = (node: JsNode): Val => {
    steps += 1;
    if (steps > MAX_STEPS || depth > MAX_DEPTH) {
      steps = MAX_STEPS;
      report("analysis-budget-exceeded", program, evaluator);
      return EMPTY;
    }
    depth += 1;
    const val = evaluateKind(node);
    depth -= 1;
    return val;
  };

  const runBlock = (statements: ReadonlyArray<JsNode>): Val => {
    for (const node of statements)
      if (jsKind(node) === "FunctionDeclaration")
        declare(nameOf(at(node, "id")), functionOf(node));
    for (const node of statements) if (!frame.ended) evaluate(node);
    return UNDEFINED;
  };
  const runLoop = (node: JsNode): Val => {
    const { jumps } = frame;
    const left = at(node, "left");
    const isEach = jsKind(left) !== "<none>";
    const [first] = list(left, "declarations");
    const pass = (): void => {
      const source = evaluate(at(node, isEach ? "right" : "test"));
      const item = isEach ? member(source, undefined, node) : source;
      const next = { ...item, key: undefined };
      if (truthOf(item) === false) return;
      branch(item.deps, () => {
        if (first !== undefined) bind(at(first, "id"), next, declare);
        else if (isEach) bind(left, next, assign);
        evaluate(at(node, "body"));
        evaluate(at(node, "update"));
      });
      frame.ended = false;
    };
    branch(NONE, () => {
      evaluate(at(node, "init"));
      for (const run of [pass, pass, pass]) run();
    });
    frame.jumps = jumps;
    return UNDEFINED;
  };

  declare("undefined", UNDEFINED);
  runBlock(
    A.map(list(program, "body"), (node) =>
      Str.startsWith("Export")(jsKind(node)) ? at(node, "declaration") : node
    )
  );
  const [entry, ...others] = lookup(evaluator).refs;
  const node = entry?._tag === "Fn" ? entry.node : program;
  const isKnown = list(node, "params")[parameter] !== undefined;
  if (entry?._tag === "Fn" && others.length === 0 && isKnown) {
    const policy = refer({ _tag: "Policy", depth: 0 });
    const args = (index: number) => (index === parameter ? policy : EMPTY);
    for (const dep of flatten(invoke(entry, args), node)) live.add(dep);
  } else report("evaluator-not-found", node, evaluator);
  const deadFields = A.filter(fields, (field) => !live.has(field));
  for (const field of deadFields) {
    const isRead = reads.has(field);
    const code = isRead ? "dead-policy-field" : "unread-policy-field";
    report(code, reads.get(field) ?? node, field);
  }
  return deadFields;
};

export const analyzePolicyFieldReads = (
  input: PolicyFieldReadInput
): PolicyFieldReadReport => {
  const { declaredFields, filename, source } = input;
  const found = new Map<string, PolicyFieldReadDiagnostic>();
  const push = (code: PolicyFieldReadCode, line: number, subject: string) => {
    const rank = Str.padStart(9, "0")(String(line));
    found.set(A.join([rank, code, subject], "\0"), { code, line, subject });
  };
  const count = A.dedupe(declaredFields).length;
  if (count === 0 || count !== declaredFields.length)
    push("invalid-declared-fields", 1, A.join(declaredFields, ","));
  const parsed = parseJsSync({ filename, source });
  for (const { message, pos = 0 } of parsed.errors) {
    const before = Str.slice(0, pos)(source);
    push("parse-error", Str.split("\n")(before).length, message);
  }
  const program: JsNode = asJsNode({ ...parsed.program });
  const { unhandled } = walkAst({
    adapter: TS_JS_WALKER_PRESET.adapter,
    classification: CLASSIFICATION,
    root: program,
  });
  for (const node of unhandled)
    push("unhandled-syntax", node.line ?? 1, node.kind);
  const deadFields =
    found.size > 0
      ? A.sort(A.dedupe(declaredFields), Order.String)
      : interpret(input, program, (code, node, subject) => {
          push(code, lineOf(node), subject);
        });
  return {
    accepted: found.size === 0,
    deadFields,
    diagnostics: A.map(
      A.sortWith([...found], ([rank]) => rank, Order.String),
      ([, diagnostic]) => diagnostic
    ),
  };
};
