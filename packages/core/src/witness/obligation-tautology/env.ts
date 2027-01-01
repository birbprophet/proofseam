import * as A from "effect/Array";
import * as Str from "effect/String";

import * as X from "../obligation-syntax.ts";
import type {
  AstNode,
  Binding,
  Cell,
  Scope,
  State,
  Val,
} from "../obligation-values.ts";
import { type Env, type Runtime, sharedConst, sharedOps } from "./shared.ts";

const { PURE_GLOBALS } = sharedConst;
const { adopt, hasSameKeys, inherits, inOrder, lookup, union } = sharedOps;

const create = (rt: Runtime) => {
  const {
    cellOf,
    charge,
    cloneState,
    fresh,
    globals,
    index,
    lit,
    record,
    undef,
    unresolved,
    values,
  } = rt;
  const arrayOf: Runtime["arrayOf"] = (...args) => rt.arrayOf(...args);
  const elementsOf: Runtime["elementsOf"] = (...args) => rt.elementsOf(...args);
  const escape: Runtime["escape"] = (...args) => rt.escape(...args);
  const evaluate: Runtime["evaluate"] = (...args) => rt.evaluate(...args);
  const isLocal: Runtime["isLocal"] = (...args) => rt.isLocal(...args);
  const mayAct: Runtime["mayAct"] = (...args) => rt.mayAct(...args);
  const memberKey: Runtime["memberKey"] = (...args) => rt.memberKey(...args);
  const newObject: Runtime["newObject"] = (...args) => rt.newObject(...args);
  const observe: Runtime["observe"] = (...args) => rt.observe(...args);
  const read: Runtime["read"] = (...args) => rt.read(...args);
  const unknownCall: Runtime["unknownCall"] = (...args) =>
    rt.unknownCall(...args);
  const write: Runtime["write"] = (...args) => rt.write(...args);

  const joinStates = (
    a: State,
    b: State,
    va?: Val,
    vb?: Val,
    deep = false
  ): readonly [State, Val] => {
    if (a.dead) return [b, vb ?? undef];
    if (b.dead) return [a, va ?? undef];
    const memo = new Map<string, Val>();
    a.vars.indexKeys(index.isWritten, charge);
    const out: State = {
      vars: a.vars.fork(),
      heap: a.heap.fork(),
      dead: false,
      roaming: a.roaming || b.roaming,
      wandered: a.wandered === true || b.wandered === true,
    };
    const phi = (x: Val, y: Val): Val => {
      if (values.isSame(x, y)) return x;
      const key = `${String(values.keyOf(x))}:${String(values.keyOf(y))}`;
      const hit = memo.get(key);
      if (hit !== undefined) return hit;
      const made = values.either([x, y]);
      memo.set(key, made);
      return made;
    };
    const mergeCells = (
      x: Cell,
      y: Cell,
      isArray: boolean,
      local = true
    ): Cell => {
      const fields = new Map<string, Val>();
      const unsure = new Set([...x.unsure, ...y.unsure]);
      let dropped = false;
      let hides = x.hides || y.hides;
      const keys = hasSameKeys(x.fields, y.fields)
        ? x.fields.keys()
        : new Set([...x.fields.keys(), ...y.fields.keys()]);
      for (const k of keys) {
        const lacking = inherits(k, isArray) ? fresh() : undef;
        const v = x.fields.get(k) ?? (x.complete ? lacking : undefined);
        const w = y.fields.get(k) ?? (y.complete ? lacking : undefined);
        if (v === undefined || w === undefined) {
          dropped = true;
          hides ||= mayAct(v) || mayAct(w);
        } else fields.set(k, mergeFields(v, w));
        if (!x.fields.has(k) || !y.fields.has(k)) unsure.add(k);
      }
      const grown = Math.max(x.grown ?? 0, y.grown ?? 0);
      const patched = x.patched === true || y.patched === true;
      return {
        fields,
        complete: x.complete && y.complete,
        escaped: x.escaped || y.escaped,
        former: union(
          x.former,
          y.former,
          () => new Map([...x.former, ...y.former])
        ),
        wasComplete: x.wasComplete || y.wasComplete,
        grown,
        patched,
        roams: x.roams || y.roams || (dropped && local),
        hides,
        traps: union(x.traps, y.traps, () => new Set([...x.traps, ...y.traps])),
        unsure,
        jumbled: x.jumbled || y.jumbled || !inOrder(fields, y.fields),
        memos: new Map(
          A.filter([...x.memos], ([k, v]) => y.memos.get(k) === v)
        ),
      };
    };
    const mergeFields = (v: Val, w: Val): Val =>
      v !== w && (v.tag === "volatile" || w.tag === "volatile")
        ? values.volatile([
            ...(v.tag === "volatile" ? v.bodies : [v]),
            ...(w.tag === "volatile" ? w.bodies : [w]),
          ])
        : phi(v, w);
    a.vars.eachUnlike(b.vars, (k, v, w) => {
      if (w === undefined) out.vars.delete(k);
      else out.vars.set(k, phi(v, w));
    });
    a.heap.eachUnlike(b.heap, (k, c, d) => {
      if (d !== undefined)
        out.heap.keep(
          k,
          mergeCells(c, d, k.tag === "obj" && k.isArray, isLocal(k))
        );
      else if (k.tag !== "obj") out.heap.delete(k);
    });
    b.heap.eachUnlike(a.heap, (k, c, d) => {
      if (k.tag === "obj" && d === undefined) out.heap.set(k, c);
    });
    if (va === undefined || vb === undefined) return [out, undef];
    const [ca, cb] = [out.heap.get(va), out.heap.get(vb)];
    if (deep && va !== vb && va.tag === "obj" && vb.tag === "obj" && ca && cb) {
      const v = values.object(va.isArray && vb.isArray);
      out.heap.keep(v, mergeCells(ca, cb, va.isArray || vb.isArray));
      return [out, v];
    }
    return [out, phi(va, vb)];
  };

  const makeScope = (parent: Scope | null, node: AstNode): Scope => ({
    parent,
    names: new Map(),
    node,
    fnNode: X.isFunction(node) ? node : (parent?.fnNode ?? null),
  });
  const declare = (scope: Scope, name: string): Binding => {
    const hit = scope.names.get(name);
    if (hit !== undefined) return hit;
    rt.slots += 1;
    const b = {
      id: rt.slots,
      name,
      scopeNode: scope.node,
      fnNode: scope.fnNode,
    };
    scope.names.set(name, b);
    return b;
  };
  const readVar = (st: State, b: Binding): Val => {
    const hit = st.vars.get(b);
    if (hit !== undefined) return hit;
    const made = fresh(undefined, index.mayAlias(b));
    st.vars.set(b, made);
    return made;
  };
  const globalVal = (name: string): Val => {
    if (name === "undefined") return undef;
    if (name === "NaN") return lit(Number.NaN);
    if (name === "Infinity") return lit(Number.POSITIVE_INFINITY);
    if (
      X.NAMED_APIS.has(name) ||
      X.API_ROOTS.has(name) ||
      PURE_GLOBALS.has(name)
    )
      return values.api(name);
    if (name === "FastCheck") return values.api("fc");
    const hit = globals.get(name);
    if (hit !== undefined) return hit;
    const made = fresh();
    globals.set(name, made);
    return made;
  };

  const branch = (
    st: State,
    left: (s: State) => Val,
    right: (s: State) => Val
  ): Val => {
    const other = cloneState(st);
    const va = left(st);
    const vb = right(other);
    const [joined, v] = joinStates(st, other, va, vb);
    adopt(st, joined);
    return v;
  };
  const deadBranch = (node: unknown) => {
    if (!X.isNode(node) || rt.site !== null || rt.special) return;
    const hidden =
      rt.active > 0 ? X.hasObligation(node) : X.hasContextCall(node);
    if (!hidden) return;
    rt.active += 1;
    record("vacuous-guard", node);
    rt.active -= 1;
  };

  const dependsOnErased = (v: Val): boolean =>
    values.isLost(v) && values.truth(values.restored(v)) !== undefined;
  const guardLoss = (
    test: unknown,
    v: Val,
    consequent: unknown,
    alternate: unknown
  ) => {
    const n = X.unwrap(test);
    if (!X.isNode(n) || !dependsOnErased(v)) return;
    if (!X.comparesValues(n) && !values.isCompared(v)) return;
    const decides = A.some(
      [consequent, alternate],
      (x) => X.leaves(x) || (X.isNode(x) && X.hasObligation(x))
    );
    if (decides) record("unresolved", n);
  };

  const placeOf = (
    st: State,
    env: Env,
    pattern: unknown
  ): ((s: State, v: Val) => void) => {
    const p = X.unwrap(pattern);
    if (!X.isNode(p) || X.typeOf(p) !== "MemberExpression")
      return (s, v) => bindPattern(s, env, p, v, "assign");
    const base = evaluate(st, env, p["object"]);
    const key = memberKey(st, env, p);
    return (s, v) => write(s, base, key, v);
  };
  const withDefault = (st: State, env: Env, v: Val, fallback: unknown): Val => {
    if (v === undef) return evaluate(st, env, fallback);
    if (v.tag === "lit" || v.tag === "obj" || v.tag === "fn") return v;
    const other = cloneState(st);
    const [joined, out] = joinStates(
      st,
      other,
      v,
      evaluate(other, env, fallback)
    );
    adopt(st, joined);
    return out;
  };
  const bindElement = (
    st: State,
    env: Env,
    element: unknown,
    how: "declare" | "assign",
    get: () => Val
  ) => {
    const p = X.unwrap(element);
    const hasDefault = X.isNode(p) && X.typeOf(p) === "AssignmentPattern";
    const inner = hasDefault ? p["left"] : p;
    if (how === "declare") {
      const v = get();
      bindPattern(
        st,
        env,
        inner,
        hasDefault ? withDefault(st, env, v, p["right"]) : v,
        how
      );
      return;
    }
    const place = placeOf(st, env, inner);
    const v = get();
    place(st, hasDefault ? withDefault(st, env, v, p["right"]) : v);
  };
  const restOf = (st: State, v: Val, taken: ReadonlySet<string>): Val => {
    observe(st, v, false);
    let cell = st.heap.get(v);
    if (v.tag !== "obj" || cell === undefined || cell.escaped || cell.hides) {
      escape(st, v);
      return fresh();
    }
    const kept = A.filter(
      [...cell.fields],
      ([k]) => !taken.has(k) && !(v.isArray && k === "length")
    );
    const fields = A.map(kept, ([k]) => [k, read(st, v, k)] as const);
    cell = cellOf(st, v);
    const rest = newObject(
      st,
      fields,
      cell.complete && !A.some([...taken], (k) => Str.startsWith("@")(k))
    );
    const made = cellOf(st, rest);
    made.jumbled = cell.jumbled;
    for (const [k] of kept) if (cell.unsure.has(k)) made.unsure.add(k);
    return rest;
  };
  const bindPattern = (
    st: State,
    env: Env,
    pattern: unknown,
    v: Val,
    how: "declare" | "assign"
  ): void => {
    const p = X.unwrap(pattern);
    if (!X.isNode(p)) return;
    switch (X.typeOf(p)) {
      case "Identifier": {
        const name = X.textOf(p, "name");
        const b =
          how === "declare"
            ? (env.scope.names.get(name) ??
              lookup(env.scope, name) ??
              declare(env.scope, name))
            : lookup(env.scope, name);
        if (b !== undefined) st.vars.set(b, v);
        else globals.delete(name);
        return;
      }
      case "MemberExpression":
        placeOf(st, env, p)(st, v);
        return;
      case "ObjectPattern": {
        const taken = new Set<string>();
        for (const x of X.nodesOf(p, "properties")) {
          if (!X.isNode(x)) continue;
          if (X.typeOf(x) !== "Property") {
            bindElement(st, env, x["argument"], how, () =>
              restOf(st, v, taken)
            );
            continue;
          }
          const key = memberKey(st, env, x);
          taken.add(key);
          bindElement(st, env, x["value"], how, () => read(st, v, key));
        }
        return;
      }
      case "ArrayPattern":
        if (values.isTracked(v) && elementsOf(st, v) === undefined)
          unknownCall(st, [v]);
        for (const [i, x] of X.nodesOf(p, "elements").entries()) {
          if (X.typeOf(x) !== "RestElement" || !X.isNode(x)) {
            bindElement(st, env, x, how, () => read(st, v, String(i)));
            continue;
          }
          bindElement(st, env, x["argument"], how, () => {
            const known = elementsOf(st, v);
            if (known !== undefined) return arrayOf(st, known.slice(i));
            escape(st, v);
            return fresh();
          });
        }
        return;
      case "AssignmentPattern":
        bindPattern(
          st,
          env,
          p["left"],
          withDefault(st, env, v, p["right"]),
          how
        );
        return;
      case "TSParameterProperty":
        bindPattern(st, env, p["parameter"], v, how);
        return;
      default:
        if (!X.isClassifiedObligationNode(p))
          unresolved.set(p, { kind: "unresolved", offset: X.startOf(p) });
    }
  };
  return {
    bindPattern,
    branch,
    deadBranch,
    declare,
    dependsOnErased,
    globalVal,
    guardLoss,
    joinStates,
    makeScope,
    placeOf,
    readVar,
  };
};

export const envOps = { create };
