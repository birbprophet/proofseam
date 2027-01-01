import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import {
  asJsNode,
  jsKind,
  type JsNode,
  TS_JS_WALKER_PRESET,
  walkAst,
} from "./ast-walker.ts";
import { parseJsSync } from "./js-parse.ts";
import {
  CLASSIFICATION,
  EMPTY,
  INERT,
  MAX_DEPTH,
  MAX_STEPS,
  NONE,
  policyFieldReadOps,
  UNDEFINED,
} from "./policy-field-read-domain.ts";
import type {
  Deps,
  EvalHelpersCtx,
  Fn,
  Obj,
  PolicyFieldReadCode,
  PolicyFieldReadDiagnostic,
  PolicyFieldReadInput,
  PolicyFieldReadReport,
  Ref,
  Scope,
  Val,
  Write,
} from "./policy-field-read-domain.ts";

export type {
  PolicyFieldReadCode,
  PolicyFieldReadDiagnostic,
  PolicyFieldReadInput,
  PolicyFieldReadReport,
};

const {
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
} = policyFieldReadOps;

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
  const evaluateMember = (node: JsNode) => {
    const receiver = evaluate(at(node, "object"));
    const key = keyOf(node, "property");
    const isIndexed = node["computed"] === true;
    const index = isIndexed ? evaluate(at(node, "property")).deps : NONE;
    return { key, receiver, val: taint(member(receiver, key, node), index) };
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
        return evaluateObject(evalCtx, node);
      case "MemberExpression":
        return evaluateMember(node).val;
      case "CallExpression":
      case "NewExpression":
        return evaluateCall(evalCtx, node);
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
        return evaluateBinary(evalCtx, node);
      case "LogicalExpression":
        return evaluateLogical(node);
      case "ConditionalExpression":
      case "IfStatement":
        return evaluateChoice(node);
      case "AssignmentExpression":
        return evaluateAssignment(evalCtx, node);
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
  const evalCtx: EvalHelpersCtx = {
    evaluate,
    evaluateMember,
    flatten,
    branch,
    invoke,
    makeObj,
    pcOf,
    bind,
    assign,
    partKey,
    setProp,
    report,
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
