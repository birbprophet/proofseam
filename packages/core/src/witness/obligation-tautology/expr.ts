import * as A from "effect/Array";
import * as Str from "effect/String";

import { evalYieldValue } from "../obligation-helpers.ts";
import * as X from "../obligation-syntax.ts";
import {
  type AstNode,
  isComparison,
  type State,
  type Val,
} from "../obligation-values.ts";
import { type Env, type Runtime, sharedConst, sharedOps } from "./shared.ts";

const { MAX_EVAL_DEPTH } = sharedConst;
const { adopt, lookup } = sharedOps;

const create = (rt: Runtime) => {
  const {
    cellOf,
    charge,
    cloneState,
    closure,
    fresh,
    globals,
    lit,
    markShaped,
    operands,
    outcomes,
    quietly,
    scoped,
    undef,
    unresolved,
    values,
  } = rt;
  const block: Runtime["block"] = (...args) => rt.block(...args);
  const branch: Runtime["branch"] = (...args) => rt.branch(...args);
  const comparedBy: Runtime["comparedBy"] = (...args) => rt.comparedBy(...args);
  const convert: Runtime["convert"] = (...args) => rt.convert(...args);
  const deadBranch: Runtime["deadBranch"] = (...args) => rt.deadBranch(...args);
  const declare: Runtime["declare"] = (...args) => rt.declare(...args);
  const dependsOnErased: Runtime["dependsOnErased"] = (...args) =>
    rt.dependsOnErased(...args);
  const escape: Runtime["escape"] = (...args) => rt.escape(...args);
  const evalArray: Runtime["evalArray"] = (...args) => rt.evalArray(...args);
  const evalCall: Runtime["evalCall"] = (...args) => rt.evalCall(...args);
  const evalItems: Runtime["evalItems"] = (...args) => rt.evalItems(...args);
  const evalObject: Runtime["evalObject"] = (...args) => rt.evalObject(...args);
  const evalTagged: Runtime["evalTagged"] = (...args) => rt.evalTagged(...args);
  const forget: Runtime["forget"] = (...args) => rt.forget(...args);
  const globalVal: Runtime["globalVal"] = (...args) => rt.globalVal(...args);
  const guardLoss: Runtime["guardLoss"] = (...args) => rt.guardLoss(...args);
  const havoc: Runtime["havoc"] = (...args) => rt.havoc(...args);
  const invalidate: Runtime["invalidate"] = (...args) => rt.invalidate(...args);
  const joinStates: Runtime["joinStates"] = (...args) => rt.joinStates(...args);
  const makeScope: Runtime["makeScope"] = (...args) => rt.makeScope(...args);
  const memberKey: Runtime["memberKey"] = (...args) => rt.memberKey(...args);
  const newObject: Runtime["newObject"] = (...args) => rt.newObject(...args);
  const placeOf: Runtime["placeOf"] = (...args) => rt.placeOf(...args);
  const read: Runtime["read"] = (...args) => rt.read(...args);
  const readVar: Runtime["readVar"] = (...args) => rt.readVar(...args);
  const tentatively: Runtime["tentatively"] = (...args) =>
    rt.tentatively(...args);
  const unknownCall: Runtime["unknownCall"] = (...args) =>
    rt.unknownCall(...args);
  const write: Runtime["write"] = (...args) => rt.write(...args);

  const evalPlace = (
    st: State,
    env: Env,
    pattern: unknown
  ): readonly [Val, (s: State, v: Val) => void] => {
    const p = X.unwrap(pattern);
    if (!X.isNode(p) || X.typeOf(p) !== "MemberExpression")
      return [evaluate(st, env, p), placeOf(st, env, p)];
    const base = evaluate(st, env, p["object"]);
    const key = memberKey(st, env, p);
    return [read(st, base, key), (s, v) => write(s, base, key, v)];
  };
  const evalAssign = (st: State, env: Env, node: AstNode): Val => {
    const op = X.textOf(node, "operator");
    const { left, right } = node;
    if (op === "=") {
      const place = placeOf(st, env, left);
      const v = evaluate(st, env, right);
      place(st, v);
      return v;
    }
    const [cur, place] = evalPlace(st, env, left);
    if (op === "&&=" || op === "||=" || op === "??=") {
      const v = shortCircuit(st, env, Str.slice(0, -1)(op), cur, node);
      if (v === undefined) return cur;
      place(st, v);
      return v;
    }
    const operand = evaluate(st, env, right);
    convert(st, cur, operand);
    const v = values.binary(Str.slice(0, -1)(op), cur, operand);
    place(st, v);
    return v;
  };
  const shortCircuit = (
    st: State,
    env: Env,
    op: string,
    left: Val,
    node: AstNode
  ): Val | undefined => {
    const known = op === "??" ? values.nullish(left) : values.truth(left);
    if (known !== undefined) {
      if (known === (op === "||")) return undefined;
      return values.credit(evaluate(st, env, node["right"]), left);
    }
    if (op === "&&") guardLoss(node["left"], left, node["right"], undefined);
    else if (op === "||")
      guardLoss(node["left"], left, undefined, node["right"]);
    const other = cloneState(st);
    const right = evaluate(other, env, node["right"]);
    const [joined] = joinStates(st, other);
    adopt(st, joined);
    if (values.isTracked(left) || values.isTracked(right))
      return values.either([left, right]);
    if (op === "??") return values.coalesce(left, right);
    return values.logical(op === "&&" ? "and" : "or", left, right);
  };
  const evalLogical = (st: State, env: Env, node: AstNode): Val => {
    const left = evaluate(st, env, node["left"]);
    const v = shortCircuit(st, env, X.textOf(node, "operator"), left, node);
    if (v !== undefined) return v;
    quietly(() => evaluate(cloneState(st), env, node["right"]));
    return left;
  };
  const evalConditional = (st: State, env: Env, node: AstNode): Val => {
    const test = evaluate(st, env, node["test"]);
    const known = values.truth(test);
    if (known === undefined)
      guardLoss(node["test"], test, node["consequent"], node["alternate"]);
    if (known !== undefined) {
      if (X.comparesValues(node["test"]) || values.isCompared(test))
        deadBranch(known ? node["alternate"] : node["consequent"]);
      return values.credit(
        evaluate(st, env, known ? node["consequent"] : node["alternate"]),
        test
      );
    }
    let [yes, no] = [undef, undef];
    const joined = branch(
      st,
      (s) => (yes = evaluate(s, env, node["consequent"])),
      (s) => (no = evaluate(s, env, node["alternate"]))
    );
    const direct = values.chosenBy(test, yes, no);
    if (direct !== undefined) return direct;
    if (joined.tag !== "opaque" || !dependsOnErased(test)) return joined;
    const erased = values.restored(test);
    const picked = values.truth(erased) === true ? yes : no;
    return fresh(values.credit(picked, erased), values.isRoaming(joined));
  };
  const evalUpdate = (st: State, env: Env, node: AstNode): Val => {
    const [cur, place] = evalPlace(st, env, node["argument"]);
    convert(st, cur);
    const old = values.numeric(cur);
    const op = X.textOf(node, "operator") === "++" ? "+" : "-";
    const one =
      old.tag === "lit" && typeof old.value === "bigint" ? lit(1n) : lit(1);
    const next =
      old.tag === "lit" ? values.binary(op, old, one) : values.term(op, [old]);
    place(st, next);
    return node["prefix"] === true ? next : old;
  };
  const evalClass = (st: State, env: Env, node: AstNode): void => {
    const scope = makeScope(env.scope, node);
    const inner: Env = { scope, frame: env.frame };
    if (X.isNode(node["superClass"]))
      escape(st, evaluate(st, env, node["superClass"]));
    const body = cloneState(st);
    body.vars.set(declare(scope, "this"), fresh());
    for (const name of X.patternNames(node["id"]))
      body.vars.set(declare(scope, name), fresh());
    const [, mine] = scoped(() => {
      for (const m of X.nodesOf(node["body"], "body")) {
        if (!X.isNode(m)) continue;
        if (m["computed"] === true) evaluate(body, inner, m["key"]);
        if (X.typeOf(m) === "StaticBlock")
          block(body, { scope: makeScope(scope, m), frame: env.frame }, [
            ...X.nodesOf(m, "body"),
          ]);
        else if (X.isNode(m["value"]))
          escape(body, evaluate(body, inner, m["value"]));
        body.dead = false;
      }
    });
    havoc(st, node, mine);
    invalidate(st);
  };
  const evaluate = (st: State, env: Env, expression: unknown): Val => {
    const n = X.unwrap(expression);
    if (!X.isNode(n)) return undef;
    if (rt.evalDepth >= MAX_EVAL_DEPTH)
      throw new Error("Maximum AST depth exceeded");
    rt.evalDepth += 1;
    try {
      return evaluateAndRecord(st, env, n);
    } finally {
      rt.evalDepth -= 1;
    }
  };
  const evaluateAndRecord = (st: State, env: Env, n: AstNode): Val => {
    const raw = evaluateNode(st, env, n);
    const folded =
      operands.has(n) && raw.tag === "lit" && typeof raw.value === "boolean";
    const v = folded ? values.comparison(raw.value, comparedBy(n)) : raw;
    outcomes.set(n, v);
    return v;
  };
  const evaluateNode = (st: State, env: Env, n: AstNode): Val => {
    charge(1);
    switch (X.typeOf(n)) {
      case "Literal": {
        if (typeof n["bigint"] === "string") return lit(BigInt(n["bigint"]));
        const { value } = n;
        if (value === null && n["raw"] === "null") return lit(null);
        if (
          typeof value === "string" ||
          typeof value === "number" ||
          typeof value === "boolean"
        )
          return lit(value);
        return newObject(st, [], false);
      }
      case "Identifier": {
        const name = X.textOf(n, "name");
        const b = lookup(env.scope, name);
        return b === undefined ? globalVal(name) : readVar(st, b);
      }
      case "ThisExpression": {
        const b = lookup(env.scope, "this");
        return b === undefined ? globalVal("this") : readVar(st, b);
      }
      case "TemplateLiteral": {
        const parts = A.map(X.nodesOf(n, "expressions"), (e) => {
          const part = evaluate(st, env, e);
          convert(st, part);
          return part;
        });
        return values.template(
          A.map(X.nodesOf(n, "quasis"), (q) =>
            X.isNode(q) ? X.textOf(q["value"], "cooked") : ""
          ),
          parts
        );
      }
      case "TaggedTemplateExpression":
        return evalTagged(st, env, n);
      case "FunctionExpression":
      case "ArrowFunctionExpression":
        return closure(env, n);
      case "ObjectExpression":
        return evalObject(st, env, n);
      case "ArrayExpression":
        return evalArray(st, env, n);
      case "MemberExpression": {
        const base = evaluate(st, env, n["object"]);
        return read(st, base, memberKey(st, env, n));
      }
      case "CallExpression":
        return tentatively(st, n, () => evalCall(st, env, n));
      case "NewExpression": {
        const target = evaluate(st, env, n["callee"]);
        const vals = A.map(
          evalItems(st, env, X.nodesOf(n, "arguments")),
          (item) => item.value
        );
        const made = unknownCall(st, [target, ...vals]);
        if (target === globals.get("Proxy")) markShaped(st, made);
        return made;
      }
      case "BinaryExpression": {
        const a = evaluate(st, env, n["left"]);
        const b = evaluate(st, env, n["right"]);
        const op = X.textOf(n, "operator");
        if (isComparison(op)) operands.set(n, [a, b]);
        if (op !== "===" && op !== "!==") convert(st, a, b);
        return values.binary(op, a, b);
      }
      case "LogicalExpression":
        return evalLogical(st, env, n);
      case "ConditionalExpression":
        return evalConditional(st, env, n);
      case "UnaryExpression": {
        const op = X.textOf(n, "operator");
        const arg = X.unwrap(n["argument"]);
        if (op === "delete" && X.isNode(arg)) {
          const base = evaluate(st, env, arg["object"]);
          const key = memberKey(st, env, arg);
          write(st, base, key, fresh());
          forget(cellOf(st, base), key);
          return fresh();
        }
        const operand = evaluate(st, env, arg);
        if (op === "+" || op === "-" || op === "~") convert(st, operand);
        return values.unary(op, operand);
      }
      case "UpdateExpression":
        return evalUpdate(st, env, n);
      case "AssignmentExpression":
        return evalAssign(st, env, n);
      case "SequenceExpression":
        return A.reduce(X.nodesOf(n, "expressions"), undef, (_, e) =>
          evaluate(st, env, e)
        );
      case "ClassExpression":
        evalClass(st, env, n);
        return fresh();
      case "YieldExpression":
        return evalYieldValue({
          delegate: n["delegate"] === true,
          arg: evaluate(st, env, n["argument"]),
          st,
          optionsOf: values.optionsOf,
          either: values.either,
          fresh,
          unknownCall,
          invalidate,
        });
      default: {
        if (!X.isClassifiedObligationNode(n)) {
          unresolved.set(n, { kind: "unresolved", offset: X.startOf(n) });
          return fresh();
        }
        const parts = A.map(X.childrenOf(n), (c) => {
          const type = X.typeOf(c);
          return Str.endsWith("Expression")(type) ||
            Str.startsWith("JSX")(type) ||
            type === "Literal" ||
            type === "TemplateLiteral" ||
            type === "Identifier"
            ? evaluate(st, env, c)
            : undef;
        });
        return unknownCall(st, parts);
      }
    }
  };

  return { evalClass, evaluate };
};

export const exprOps = { create };
