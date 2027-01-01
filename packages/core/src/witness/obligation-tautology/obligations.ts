import * as A from "effect/Array";
import * as Str from "effect/String";

import * as X from "../obligation-syntax.ts";
import type {
  AstNode,
  ComparisonKind,
  FnVal,
  State,
  Val,
} from "../obligation-values.ts";
import type { AssertKind, Runtime } from "./shared.ts";

const create = (rt: Runtime) => {
  const {
    charge,
    cloneState,
    fresh,
    operands,
    outcomes,
    quietly,
    record,
    runPredicate,
    source,
    undef,
    values,
  } = rt;
  const dependsOnErased: Runtime["dependsOnErased"] = (...args) =>
    rt.dependsOnErased(...args);
  const elementsOf: Runtime["elementsOf"] = (...args) => rt.elementsOf(...args);
  const isolated = <T>(run: () => T, fn?: FnVal): T => rt.isolated(run, fn);
  const merged: Runtime["merged"] = (...args) => rt.merged(...args);
  const newObject: Runtime["newObject"] = (...args) => rt.newObject(...args);
  const read: Runtime["read"] = (...args) => rt.read(...args);
  const runCallback: Runtime["runCallback"] = (...args) =>
    rt.runCallback(...args);
  const runFunction: Runtime["runFunction"] = (...args) =>
    rt.runFunction(...args);

  const textAt = (n: AstNode) =>
    Str.slice(X.startOf(n), Number(n["end"]))(source);
  const sameText = (a: unknown, b: unknown) =>
    X.isNode(a) && X.isNode(b) && textAt(a) === textAt(b);
  const pairKind = (a: unknown, b: unknown, va: Val, vb: Val): ComparisonKind =>
    va.tag === "lit" || vb.tag === "lit" || sameText(X.unwrap(a), X.unwrap(b))
      ? "constant-obligation"
      : "circular-alias";

  const viewOf = (st: State, v: Val, hopeful: boolean) => {
    const cell = st.heap.get(v);
    if (cell === undefined || !hopeful || cell.former.size === 0) return cell;
    const fields = new Map([...cell.former, ...cell.fields]);
    const isGrown = (cell.grown ?? 0) > 0;
    if (isGrown && !cell.fields.has("length")) fields.delete("length");
    return {
      fields,
      complete: (cell.complete || cell.wasComplete) && !isGrown,
      unsure: cell.unsure,
    };
  };
  const deepSame = (
    st: State,
    left: Val,
    right: Val,
    hopeful = false,
    proven = new Set<string>(),
    depth = 0
  ): boolean => {
    charge(1);
    const [a, b] = hopeful
      ? [values.restored(left), values.restored(right)]
      : [left, right];
    if (a === b) return true;
    if (values.truth(values.equal(a, b)) === true) return true;
    if (a.tag !== "obj" || b.tag !== "obj" || depth > 8) return false;
    if (a.isArray !== b.isArray) return false;
    const [ca, cb] = [viewOf(st, a, hopeful), viewOf(st, b, hopeful)];
    if (!ca?.complete || !cb?.complete) return false;
    if (ca.fields.size !== cb.fields.size) return false;
    if (
      A.some([...ca.fields.keys()], (k) => ca.unsure.has(k) || cb.unsure.has(k))
    )
      return false;
    const pair = `${String(a.id)}:${String(b.id)}`;
    if (proven.has(pair)) return true;
    const same = A.every([...ca.fields], ([k, v]) => {
      const w = cb.fields.get(k);
      return (
        w !== undefined &&
        v.tag !== "volatile" &&
        w.tag !== "volatile" &&
        deepSame(st, v, w, hopeful, proven, depth + 1)
      );
    });
    if (same) proven.add(pair);
    return same;
  };
  const kindOf = (condition: unknown): ComparisonKind => {
    const n = X.unwrap(condition);
    if (!X.isNode(n)) return "constant-obligation";
    const seen = outcomes.get(n);
    return seen?.tag === "lit" && seen.compared !== undefined
      ? seen.compared
      : comparedBy(n);
  };
  const comparedBy = (n: AstNode): ComparisonKind => {
    const pair = operands.get(n);
    if (pair === undefined) {
      const inner = X.typeOf(n) === "LogicalExpression" ? n["left"] : undefined;
      return inner === undefined ? "constant-obligation" : kindOf(inner);
    }
    const [a, b] =
      X.typeOf(n) === "BinaryExpression"
        ? [n["left"], n["right"]]
        : callPair(n);
    const differs = values.truth(values.equal(pair[0], pair[1])) === false;
    return differs ? "constant-obligation" : pairKind(a, b, pair[0], pair[1]);
  };
  const callPair = (call: AstNode): readonly [unknown, unknown] => {
    const args = X.nodesOf(call, "arguments");
    const callee = X.unwrap(call["callee"]);
    return args.length > 1
      ? [args[0], args[1]]
      : [X.isNode(callee) ? callee["object"] : undefined, args[0]];
  };
  const checkConjuncts = (
    condition: unknown,
    wanted: boolean,
    strict: boolean,
    bareLiteral: boolean,
    hopeful = false
  ): boolean => {
    const n = X.unwrap(condition);
    if (!X.isNode(n)) return false;
    const type = X.typeOf(n);
    if (
      type === "LogicalExpression" &&
      n["operator"] === (wanted ? "&&" : "||")
    )
      return A.some(
        A.map([n["left"], n["right"]], (side, i) =>
          checkConjuncts(side, wanted, strict && i === 1, false, hopeful)
        ),
        (hit) => hit
      );
    if (type === "UnaryExpression" && n["operator"] === "!")
      return checkConjuncts(
        n["argument"],
        !wanted,
        false,
        bareLiteral,
        hopeful
      );
    if (hopeful && type === "ConditionalExpression") {
      const test = X.unwrap(n["test"]);
      const picked = X.isNode(test) ? outcomes.get(test) : undefined;
      if (picked === undefined || !dependsOnErased(picked)) return false;
      record("unresolved", n);
      return true;
    }
    const seen = outcomes.get(n);
    if (seen === undefined || (hopeful && !values.isLost(seen))) return false;
    const v = hopeful ? values.restored(seen) : seen;
    if (values.truth(v) !== wanted) return false;
    if (strict && !values.isBoolean(v)) return false;
    if (!bareLiteral && !X.comparesValues(n) && !values.isCompared(seen))
      return false;
    record(hopeful ? "unresolved" : kindOf(n), n);
    return true;
  };
  const judge = (
    st: State,
    kind: AssertKind,
    call: AstNode,
    nodes: ReadonlyArray<unknown>,
    vals: ReadonlyArray<Val>,
    negated: boolean
  ) => {
    const [na, nb] = nodes;
    const [a = undef, b = undef] = vals;
    const asCondition = (wanted: boolean, strict: boolean) => {
      if (checkConjuncts(na, wanted, strict, true)) return;
      rt.live += 1;
      checkConjuncts(na, wanted, strict, true, true);
    };
    const holds = (hopeful: boolean): boolean => {
      const [x, y] = hopeful
        ? [values.restored(a), values.restored(b)]
        : [a, b];
      const equal = values.truth(values.equal(x, y));
      switch (kind) {
        case "undefined":
          return negated ? x.tag === "lit" && x !== undef : x === undef;
        case "differ":
          return equal === false;
        case "equal":
        case "unlike":
          return values.truth(values.equal(x, y, false)) === (kind === "equal");
        case "same":
          return equal === !negated;
        case "deep":
          return negated
            ? x.tag === "lit" && y.tag === "lit" && equal === false
            : deepSame(st, a, b, hopeful);
        case "truthy":
        case "falsy":
        case "true":
        case "false":
          return false;
      }
    };
    const paired =
      kind === "same" ||
      kind === "deep" ||
      (kind === "equal" && values.isBoolean(a));
    if (kind === "truthy") return asCondition(!negated, false);
    if (kind === "falsy") return asCondition(negated, false);
    if (kind === "true" || kind === "false")
      return asCondition(kind === "true", true);
    if (paired && b.tag === "lit" && typeof b.value === "boolean" && !negated)
      if (X.comparesValues(na) || values.isCompared(a))
        return asCondition(b.value, true);
    if (holds(false)) {
      record(pairKind(na, nb, a, b), call);
      return;
    }
    rt.live += 1;
    if (holds(true)) record("unresolved", call);
  };

  const field = (
    st: State,
    base: Val,
    keys: ReadonlyArray<string>
  ): Val | undefined => {
    for (const key of keys) {
      const v = read(st, base, key);
      if (v !== undef) return v;
    }
    return undefined;
  };
  const cellFields = (st: State, v: Val): ReadonlyMap<string, Val> =>
    st.heap.get(v)?.fields ?? new Map<string, Val>();

  const runTape = (st: State, spec: Val, call: AstNode): void => {
    if (spec.tag === "choice") {
      for (const o of spec.options) runTape(st, o, call);
      return;
    }
    if (spec.tag !== "obj") {
      record("unresolved", call);
      return;
    }
    const [gen, run] = [read(st, spec, "gen"), read(st, spec, "prop")];
    let from = st;
    let arg = fresh();
    if (gen.tag === "fn") {
      const paused = rt.active;
      rt.active = 0;
      const out = merged(runCallback(st, gen, null, false), true);
      rt.active = paused;
      if (out !== undefined) {
        from = out.state;
        arg = out.value;
      }
    }
    runPredicate(from, run, [arg, fresh(), fresh()], false, call);
  };
  type Partition = ReadonlyMap<string, Val>;
  const refine = (
    parts: Partition,
    next: ReadonlyMap<string, Val>,
    stable: (v: Val) => boolean
  ): Partition => {
    const memo = new Map<string, Val>();
    return new Map(
      A.map([...parts], ([name, v]) => {
        const w = next.get(name);
        if (w === undefined || w.tag === "volatile")
          return [name, fresh()] as const;
        if (values.isSame(v, w) && stable(v)) return [name, v] as const;
        const key = `${String(values.keyOf(v))}:${String(values.keyOf(w))}`;
        const hit =
          memo.get(key) ??
          fresh(values.isLost(w) ? values.restored(w) : undefined);
        memo.set(key, hit);
        return [name, hit] as const;
      })
    );
  };
  const shape = (parts: Partition, stable: (v: Val) => boolean): string => {
    const seen = new Map<Val, number>();
    return A.join(
      A.map([...parts.values()], (v) => {
        const at = seen.get(v) ?? seen.size;
        seen.set(v, at);
        return `${String(at)}${stable(v) ? "s" : ""}`;
      }),
      ","
    );
  };
  const inferState = (st: State, spec: Val): Partition | undefined => {
    const init = field(st, spec, X.INIT_KEYS);
    if (init === undefined) return undefined;
    const known = new Set<Val>();
    st.vars.each((_, v) => known.add(v));
    const mark = values.watermark();
    const stable = (v: Val) =>
      v.tag === "lit" ||
      v.tag === "fn" ||
      known.has(v) ||
      (v.id <= mark && v.tag !== "obj");
    const out =
      init.tag === "fn"
        ? merged(runCallback(st, init, [], false), true)
        : { state: st, value: init };
    if (out === undefined || out.value.tag !== "obj") return undefined;
    let parts = refine(
      cellFields(out.state, out.value),
      cellFields(out.state, out.value),
      stable
    );
    const [step, clone, actions] = [
      read(st, spec, "step"),
      read(st, spec, "clone"),
      read(st, spec, "actions"),
    ];
    if (step === undef) return parts;
    if (step.tag !== "fn") return undefined;
    for (let round = 0; round <= parts.size * 2 + 2; round += 1) {
      const before = shape(parts, stable);
      const from = cloneState(st);
      const cur = newObject(from, [...parts], false);
      if (actions.tag === "fn") {
        const seen = runCallback(from, actions, [cur, fresh()], false);
        for (const e of seen)
          parts = refine(parts, cellFields(e.state, cur), stable);
      } else if (actions !== undef) return undefined;
      const start = cloneState(st);
      const src = newObject(start, [...parts], false);
      const dst = newObject(start, [], false);
      const cloned =
        clone.tag === "fn"
          ? merged(runFunction(start, clone, [dst, src], false), false)
          : { state: start, value: undef };
      if (cloned === undefined) return undefined;
      const exits = runFunction(
        cloneState(cloned.state),
        step,
        [src, fresh(), dst],
        false
      );
      for (const e of exits)
        if (values.truth(e.value) !== false)
          parts = refine(parts, cellFields(e.state, dst), stable);
      if (shape(parts, stable) === before) return parts;
    }
    return undefined;
  };
  const runModel = (
    st: State,
    arg: Val,
    call: AstNode,
    stated: boolean
  ): void => {
    if (arg.tag === "choice") {
      for (const o of arg.options) runModel(st, o, call, stated);
      return;
    }
    if (arg.tag === "fn") {
      runPredicate(st, arg, null, true, call);
      return;
    }
    if (arg.tag !== "obj") {
      record("unresolved", call);
      return;
    }
    const nested = read(st, arg, "spec");
    if (nested !== undef) {
      runModel(st, nested, call, stated);
      return;
    }
    const parts = quietly(() => isolated(() => inferState(st, arg)));
    const check = (v: Val) => {
      const from = cloneState(st);
      const state =
        parts === undefined ? fresh() : newObject(from, [...parts], false);
      runPredicate(from, v, [state], true, call);
    };
    const checkProperty = (p: Val): void => {
      if (p.tag === "choice") for (const o of p.options) checkProperty(o);
      else check(p.tag === "obj" ? (field(st, p, X.CHECK_KEYS) ?? undef) : p);
    };
    const checkAll = (properties: Val): void => {
      if (properties.tag === "choice") {
        for (const o of properties.options) checkAll(o);
        return;
      }
      const known = elementsOf(st, properties);
      if (known === undefined) record("unresolved", call);
      else for (const p of known) checkProperty(p);
    };
    const properties = read(st, arg, "properties");
    if (properties !== undef) checkAll(properties);
    for (const key of X.CHECK_KEYS) {
      const v = cellFields(st, arg).get(key) ?? undef;
      const falsifiable = stated || values.truth(v) !== true;
      if (v !== undef && !(values.isBoolean(v) && falsifiable)) check(v);
    }
  };
  const literalChecks = (call: AstNode): boolean => {
    let hit = false;
    const visit = (n: unknown): void => {
      const x = X.unwrap(n);
      if (!X.isNode(x) || X.typeOf(x) !== "ObjectExpression") return;
      for (const p of X.nodesOf(x, "properties")) {
        if (!X.isNode(p) || X.typeOf(p) !== "Property") continue;
        const key = X.staticKey(p);
        if (
          A.some(X.CHECK_KEYS, (k) => k === key) &&
          checkConjuncts(p["value"], true, true, false)
        )
          hit = true;
        visit(p["value"]);
      }
    };
    for (const a of X.nodesOf(call, "arguments")) visit(a);
    return hit;
  };
  return {
    cellFields,
    checkConjuncts,
    comparedBy,
    deepSame,
    judge,
    literalChecks,
    runModel,
    runTape,
  };
};

export const obligationOps = { create };
