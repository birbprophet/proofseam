import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { type parseJsSync, parseSourceSync } from "./js-parse.ts";
import * as X from "./obligation-syntax.ts";
import {
  type AstNode,
  type Binding,
  type FnVal,
  isComparison,
  makeValues,
  type Scope,
  type Val,
} from "./obligation-values.ts";

export type ObligationFindingKind =
  | "circular-alias"
  | "constant-obligation"
  | "vacuous-guard"
  | "vacuous-property"
  | "unresolved";
export interface ObligationFinding {
  readonly kind: ObligationFindingKind;
  readonly offset: number;
}

interface Cell {
  readonly fields: Map<string, Val>;
  complete: boolean;
  escaped: boolean;
}
interface State {
  vars: Map<Binding, Val>;
  heap: Map<Val, Cell>;
  dead: boolean;
}
interface Exit {
  readonly value: Val;
  readonly state: State;
}
interface Frame {
  readonly exits: Array<Exit>;
  readonly created: Array<FnVal>;
  readonly predicate: boolean;
}
interface Item {
  readonly node: unknown;
  readonly value: Val;
  readonly open: boolean;
}
interface Env {
  readonly scope: Scope;
  readonly frame: Frame;
}
type Args = ReadonlyArray<Val> | null;

const TRIGGERS = new Set([
  "Verify",
  "exploreModel",
  "checkTape",
  "checkTapeProof",
  "FastCheck",
  "fast-check",
  "fc",
]);
const EXPLORERS = new Set(["Verify.model", "exploreModel"]);
const TAPES = new Set(["checkTape", "checkTapeProof"]);
const PROPERTIES = new Set(["fc.property", "fc.asyncProperty"]);
const OBLIGATIONS = new Set([...EXPLORERS, ...TAPES, ...PROPERTIES]);
const NAMED_APIS = new Set([
  "Verify",
  "exploreModel",
  "checkTape",
  "checkTapeProof",
  "assert",
  "expect",
]);
const PURE_GLOBALS = new Set(["Boolean", "Number", "String", "BigInt"]);
const API_ROOTS = new Set(["Verify", "fc", "assert", "Object", "Math"]);
const MODULE_ROOTS = new Set([...API_ROOTS, "Effect"]);
const EFFECT_FUNCTIONS = new Set([
  "Effect.fn",
  "Effect.fnUntraced",
  "Effect.fnUntracedEager",
]);
const GUARDS = new Set(["expect", "fc.pre"]);
const RUNNERS = new Set(["fc.assert", "fc.check"]);
const CHECK_KEYS = [
  "check",
  "assert",
  "invariant",
  "property",
  "prove",
  "holds",
  "predicate",
] as const;
const INIT_KEYS = ["init", "initial", "state", "vars"] as const;
const PROTOTYPE_KEYS = new Set([
  "__proto__",
  "constructor",
  "hasOwnProperty",
  "isPrototypeOf",
  "propertyIsEnumerable",
  "toLocaleString",
  "toString",
  "valueOf",
]);
type AssertKind = "truthy" | "falsy" | "same" | "deep" | "differ" | "undefined";
const ASSERTIONS: ReadonlyMap<string, AssertKind> = new Map([
  ["assert", "truthy"],
  ["assert.ok", "truthy"],
  ["assert.isOk", "truthy"],
  ["assert.isTrue", "truthy"],
  ["assert.isFalse", "falsy"],
  ["assert.isNotOk", "falsy"],
  ["assert.notOk", "falsy"],
  ["assert.equal", "same"],
  ["assert.strictEqual", "same"],
  ["assert.deepEqual", "deep"],
  ["assert.deepStrictEqual", "deep"],
  ["assert.notEqual", "differ"],
  ["assert.notStrictEqual", "differ"],
  ["assert.isUndefined", "undefined"],
]);
const ARITY: Readonly<Record<AssertKind, number>> = {
  truthy: 1,
  falsy: 1,
  undefined: 1,
  same: 2,
  deep: 2,
  differ: 2,
};
const MATCHERS: ReadonlyMap<string, AssertKind> = new Map([
  ["toBe", "same"],
  ["toEqual", "deep"],
  ["toStrictEqual", "deep"],
  ["toBeTruthy", "truthy"],
  ["toBeFalsy", "falsy"],
  ["toBeUndefined", "undefined"],
]);
const MAX_INLINE = 6;
const MAX_SETUP_INLINE = 1;
const MAX_VARIANTS = 64;
const MAX_ELEMENTS = 4096;
const DEFAULT_WORK_LIMIT = 20_000_000;

class ObligationBudgetError extends S.TaggedError<
  ObligationBudgetError,
  { readonly brand: unique symbol }
>()("ObligationBudgetError", { steps: S.Number }) {}

const lookup = (scope: Scope, name: string): Binding | undefined => {
  let cur: Scope | null = scope;
  while (cur !== null) {
    const hit = cur.names.get(name);
    if (hit !== undefined) return hit;
    cur = cur.parent;
  }
  return undefined;
};

const copyState = (st: State): State => ({
  vars: new Map(st.vars),
  heap: new Map(
    A.map(
      [...st.heap],
      ([k, c]) =>
        [
          k,
          {
            fields: new Map(c.fields),
            complete: c.complete,
            escaped: c.escaped,
          },
        ] as const
    )
  ),
  dead: st.dead,
});
const adopt = (st: State, from: State): void => {
  st.vars = from.vars;
  st.heap = from.heap;
  st.dead = from.dead;
};
const isIndex = (key: string | null): key is string =>
  key !== null && /^\d+$/u.test(key);
const makeFrame = (predicate: boolean): Frame => ({
  exits: [],
  created: [],
  predicate,
});
const importedApi = (source: string, name: string): string | null => {
  if (Str.includes("fast-check")(Str.toLowerCase(source)))
    return name === "*" || name === "default" ? "fc" : `fc.${name}`;
  if (Str.endsWith("/FastCheck")(source) && name === "*") return "fc";
  if (name === "FastCheck" || name === "fc") return "fc";
  if (source === "effect/Effect" && name !== "default")
    return name === "*" ? "Effect" : `Effect.${name}`;
  if (source === "effect" && name === "Effect") return "Effect";
  if (/^(?:node:)?assert(?:\/strict)?$/u.test(source))
    return name === "*" || name === "default" || name === "strict"
      ? "assert"
      : `assert.${name}`;
  if (name === "*") return "ns";
  return NAMED_APIS.has(name) ? name : null;
};

const evaluateProgram = (
  program: AstNode,
  source: string,
  workLimit: number
): ReadonlyArray<ObligationFinding> => {
  const values = makeValues();
  const { fresh, lit } = values;
  const undef = lit(undefined);
  const index = X.indexMutations(program);
  const findings = new Map<AstNode, ObligationFinding>();
  const unresolved = new Map<AstNode, ObligationFinding>();
  const globals = new Map<string, Val>();
  const chosen = new Map<string, Val>();
  const operands = new Map<AstNode, readonly [Val, Val]>();
  const nestedWrites = new Map<Binding, boolean>();
  const laterMembers = new Map<AstNode, ReadonlySet<string | null>>();
  const ran = new Map<string, ReadonlySet<Val>>();
  const generic = new Set<string>();
  const executed = new Set<Val>();
  const specialized = new Set<Val>();
  const stack: Array<AstNode> = [];
  let touched = new Set<Val>();
  let active = 0;
  let quiet = 0;
  let inlined = 0;
  let special = false;
  let live = 0;
  let flagged = 0;
  let steps = 0;
  let site: AstNode | null = null;

  const charge = (work: number) => {
    steps += work;
    if (steps > workLimit) throw ObligationBudgetError.make({ steps });
  };
  const cloneState = (st: State): State => {
    charge(1 + st.vars.size + st.heap.size);
    return copyState(st);
  };
  const record = (kind: ObligationFindingKind, node: AstNode) => {
    if (active === 0 || quiet > 0) return;
    flagged += 1;
    const into = kind === "unresolved" ? unresolved : findings;
    if (into.has(node)) return;
    into.set(node, { kind, offset: X.startOf(site ?? node) });
  };
  const textAt = (n: AstNode) =>
    Str.slice(X.startOf(n), Number(n["end"]))(source);
  const sameText = (a: unknown, b: unknown) =>
    X.isNode(a) && X.isNode(b) && textAt(a) === textAt(b);
  const pairKind = (
    a: unknown,
    b: unknown,
    va: Val,
    vb: Val
  ): ObligationFindingKind =>
    va.tag === "lit" || vb.tag === "lit" || sameText(X.unwrap(a), X.unwrap(b))
      ? "constant-obligation"
      : "circular-alias";

  const scoped = <T>(run: () => T): readonly [T, ReadonlySet<Val>] => {
    const outer = touched;
    const mine = new Set<Val>();
    touched = mine;
    const out = run();
    touched = outer;
    for (const v of mine) outer.add(v);
    return [out, mine];
  };
  const quietly = <T>(run: () => T): T => {
    quiet += 1;
    const out = run();
    quiet -= 1;
    return out;
  };

  const cellOf = (st: State, base: Val): Cell => {
    const hit = st.heap.get(base);
    if (hit !== undefined) return hit;
    const made: Cell = { fields: new Map(), complete: false, escaped: true };
    st.heap.set(base, made);
    return made;
  };
  const newObject = (
    st: State,
    fields: ReadonlyArray<readonly [string, Val]>,
    complete: boolean,
    isArray = false
  ): Val => {
    const v = values.object(isArray);
    st.heap.set(v, { fields: new Map(fields), complete, escaped: false });
    return v;
  };
  const read = (st: State, base: Val, key: string): Val => {
    if (base.tag === "choice") {
      const parts = A.map(base.options, (o) => read(st, o, key));
      const at = `${String(base.id)}:${key}:${A.join(
        A.map(parts, (p) => String(p.id)),
        ","
      )}`;
      const known = chosen.get(at) ?? values.either(parts);
      chosen.set(at, known);
      return known;
    }
    if (base.tag === "api") {
      if (base.path === "ns") {
        if (NAMED_APIS.has(key)) return values.api(key);
      } else if (MODULE_ROOTS.has(base.path))
        return key === "default" ? base : values.api(`${base.path}.${key}`);
    }
    if (base.tag === "expect" && key === "not")
      return values.expectation(base.subject, base.node, !base.negated);
    if (key === "length") {
      const known = values.lengthOf(base);
      if (known !== undefined) return known;
    }
    const cell = cellOf(st, base);
    const hit = cell.fields.get(key);
    if (hit !== undefined) return hit.tag === "volatile" ? fresh() : hit;
    if (cell.complete && !Str.startsWith("@")(key) && !PROTOTYPE_KEYS.has(key))
      return undef;
    const made = fresh();
    cell.fields.set(key, made);
    return made;
  };
  const dropFields = (cell: Cell, test: (key: string) => boolean): boolean => {
    let dropped = false;
    for (const k of cell.fields.keys())
      if (test(k)) dropped = cell.fields.delete(k);
    return dropped;
  };
  const dropComputed = (cell: Cell) =>
    dropFields(cell, (k) => Str.startsWith("@")(k));
  const forget = (cell: Cell, key: string | null) => {
    if (key === null || Str.startsWith("@")(key)) {
      cell.fields.clear();
      cell.complete = false;
      return;
    }
    if (cell.fields.delete(key)) cell.complete = false;
    if (key === "length" && dropFields(cell, isIndex)) cell.complete = false;
    dropComputed(cell);
  };
  const resize = (cell: Cell, length: Val) => {
    const size =
      length.tag === "lit" && typeof length.value === "number"
        ? length.value
        : undefined;
    dropFields(cell, (k) => isIndex(k) && Number(k) >= (size ?? 0));
    dropComputed(cell);
    cell.fields.set("length", length);
    cell.complete &&= size !== undefined;
  };
  const expose = (cell: Cell) => {
    cell.fields.clear();
    cell.complete = false;
    cell.escaped = true;
  };
  const write = (st: State, base: Val, key: string | null, v: Val): void => {
    if (base.tag === "choice") {
      escape(st, v);
      for (const o of base.options) write(st, o, key, fresh());
      return;
    }
    const cell = cellOf(st, base);
    touched.add(base);
    if (cell.escaped) {
      escape(st, v);
      for (const [other, c] of st.heap)
        if (other !== base && c.escaped) forget(c, key);
    }
    if (key === "length") {
      if (base.tag === "obj" && !base.isArray) {
        dropComputed(cell);
        cell.fields.set(key, v);
      } else resize(cell, v);
      return;
    }
    const complete = cell.complete && !(isIndex(key) && !cell.fields.has(key));
    forget(cell, key);
    if (key === null) return;
    if (!complete && isIndex(key)) cell.fields.delete("length");
    cell.fields.set(key, v);
    if (!Str.startsWith("@")(key)) cell.complete = complete;
  };
  const invalidate = (st: State) => {
    for (const c of st.heap.values())
      if (c.escaped) {
        c.fields.clear();
        c.complete = false;
      }
    for (const b of st.vars.keys()) {
      let nested = nestedWrites.get(b);
      if (nested === undefined) {
        nested = index.writtenInClosure(b);
        nestedWrites.set(b, nested);
      }
      if (nested) st.vars.delete(b);
    }
  };
  const exposeAll = (st: State, vals: ReadonlySet<Val>) => {
    for (const v of vals) {
      touched.add(v);
      const cell = st.heap.get(v);
      if (cell !== undefined) expose(cell);
    }
  };
  const escape = (st: State, v: Val): void => {
    if (v.tag === "fn") {
      exposeAll(st, runDeferred(st, v));
      return;
    }
    if (v.tag === "wrapped") {
      escape(st, v.body);
      return;
    }
    if (v.tag === "expect") {
      escape(st, v.subject);
      return;
    }
    if (v.tag === "choice") {
      for (const o of v.options) escape(st, o);
      return;
    }
    if (v.tag === "term") return;
    const cell = st.heap.get(v);
    if (cell === undefined) return;
    touched.add(v);
    if (cell.escaped && v.tag === "obj") return;
    const inner = [...cell.fields.values()];
    expose(cell);
    for (const x of inner) escape(st, x);
  };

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
    const out: State = { vars: new Map(), heap: new Map(), dead: false };
    const phi = (x: Val, y: Val): Val => {
      if (x === y) return x;
      const key = `${String(x.id)}:${String(y.id)}`;
      const hit = memo.get(key);
      if (hit !== undefined) return hit;
      const made = values.either([x, y]);
      memo.set(key, made);
      return made;
    };
    const mergeCells = (x: Cell, y: Cell): Cell => {
      const fields = new Map<string, Val>();
      for (const [k, v] of x.fields) {
        const w = y.fields.get(k);
        if (w !== undefined) fields.set(k, phi(v, w));
      }
      return {
        fields,
        complete:
          x.complete &&
          y.complete &&
          fields.size === x.fields.size &&
          fields.size === y.fields.size,
        escaped: x.escaped || y.escaped,
      };
    };
    for (const [k, v] of a.vars) {
      const w = b.vars.get(k);
      if (w !== undefined) out.vars.set(k, phi(v, w));
    }
    for (const [k, c] of a.heap) {
      const d = b.heap.get(k);
      if (d !== undefined) out.heap.set(k, mergeCells(c, d));
      else if (k.tag === "obj") out.heap.set(k, c);
    }
    for (const [k, c] of b.heap)
      if (k.tag === "obj" && !a.heap.has(k)) out.heap.set(k, c);
    if (va === undefined || vb === undefined) return [out, undef];
    const [ca, cb] = [out.heap.get(va), out.heap.get(vb)];
    if (deep && va !== vb && va.tag === "obj" && vb.tag === "obj" && ca && cb) {
      const v = values.object(va.isArray && vb.isArray);
      out.heap.set(v, mergeCells(ca, cb));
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
    const b = { name, scopeNode: scope.node, fnNode: scope.fnNode };
    scope.names.set(name, b);
    return b;
  };
  const closure = (env: Env, node: AstNode): FnVal => {
    const v = values.closure(node, env.scope);
    env.frame.created.push(v);
    if (special) specialized.add(v);
    return v;
  };
  const readVar = (st: State, b: Binding): Val => {
    const hit = st.vars.get(b);
    if (hit !== undefined) return hit;
    const made = fresh();
    st.vars.set(b, made);
    return made;
  };
  const globalVal = (name: string): Val => {
    if (name === "undefined") return undef;
    if (name === "NaN") return lit(Number.NaN);
    if (name === "Infinity") return lit(Number.POSITIVE_INFINITY);
    if (NAMED_APIS.has(name) || API_ROOTS.has(name) || PURE_GLOBALS.has(name))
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
    if (!X.isNode(node) || site !== null || special) return;
    const hidden = active > 0 ? X.hasObligation(node) : X.hasContextCall(node);
    if (!hidden) return;
    active += 1;
    record("vacuous-guard", node);
    active -= 1;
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
      case "MemberExpression": {
        const base = evaluate(st, env, p["object"]);
        write(st, base, memberKey(st, env, p), v);
        return;
      }
      case "ObjectPattern":
        for (const x of X.nodesOf(p, "properties")) {
          if (!X.isNode(x)) continue;
          if (X.typeOf(x) !== "Property") {
            bindPattern(st, env, x["argument"], fresh(), how);
            continue;
          }
          bindPattern(
            st,
            env,
            x["value"],
            read(st, v, memberKey(st, env, x)),
            how
          );
        }
        return;
      case "ArrayPattern":
        for (const [i, x] of X.nodesOf(p, "elements").entries()) {
          if (X.typeOf(x) === "RestElement" && X.isNode(x))
            bindPattern(st, env, x["argument"], fresh(), how);
          else bindPattern(st, env, x, read(st, v, String(i)), how);
        }
        return;
      case "AssignmentPattern": {
        let next = v;
        if (v === undef) next = evaluate(st, env, p["right"]);
        else if (v.tag !== "lit" && v.tag !== "obj" && v.tag !== "fn") {
          const other = cloneState(st);
          const fallback = evaluate(other, env, p["right"]);
          const [joined, out] = joinStates(st, other, v, fallback);
          adopt(st, joined);
          next = out;
        }
        bindPattern(st, env, p["left"], next, how);
        return;
      }
      case "TSParameterProperty":
        bindPattern(st, env, p["parameter"], v, how);
        return;
      default:
    }
  };
  const memberKey = (st: State, env: Env, member: AstNode): string => {
    const known = X.staticKey(member);
    if (known !== null) return known;
    const key = evaluate(st, env, member["property"] ?? member["key"]);
    return key.tag === "lit" ? String(key.value) : `@${String(key.id)}`;
  };

  const runFunction = (
    st: State,
    fn: FnVal,
    args: Args,
    predicate: boolean
  ): ReadonlyArray<Exit> => {
    const { node } = fn;
    const frame = makeFrame(predicate);
    const scope = makeScope(fn.scope, node);
    const env: Env = { scope, frame };
    executed.add(fn);
    stack.push(node);
    if (X.typeOf(node) !== "ArrowFunctionExpression") {
      st.vars.set(declare(scope, "this"), fresh());
      st.vars.set(declare(scope, "arguments"), fresh());
      if (X.typeOf(node) === "FunctionExpression")
        for (const name of X.patternNames(node["id"]))
          st.vars.set(declare(scope, name), fresh());
    }
    const params = X.nodesOf(node, "params");
    for (const p of params)
      for (const name of X.patternNames(p)) declare(scope, name);
    for (const name of X.hoistedVars(node)) {
      if (scope.names.has(name)) continue;
      st.vars.set(declare(scope, name), undef);
    }
    for (const [i, p] of params.entries()) {
      if (X.typeOf(p) === "RestElement" && X.isNode(p))
        bindPattern(st, env, p["argument"], fresh(), "declare");
      else
        bindPattern(
          st,
          env,
          p,
          args === null ? fresh() : (args[i] ?? undef),
          "declare"
        );
    }
    const { body } = node;
    if (X.typeOf(body) === "BlockStatement") {
      block(st, env, X.nodesOf(body, "body"));
      if (!st.dead) frame.exits.push({ value: undef, state: st });
    } else {
      const value = evaluate(st, env, body);
      if (!st.dead) {
        if (predicate) checkReturn(body);
        frame.exits.push({ value, state: st });
      }
    }
    const last = frame.exits.at(-1)?.state ?? st;
    for (const made of frame.created)
      if (!executed.has(made)) runDeferred(last, made);
    stack.pop();
    if (frame.created.length === 0)
      for (const e of frame.exits)
        for (const b of e.state.vars.keys())
          if (b.fnNode === node) e.state.vars.delete(b);
    return frame.exits;
  };
  const merged = (
    exits: ReadonlyArray<Exit>,
    deep: boolean
  ): Exit | undefined => {
    const [first, ...rest] = exits;
    if (first === undefined) return undefined;
    return A.reduce(rest, first, (acc, e) => {
      const [state, value] = joinStates(
        acc.state,
        e.state,
        acc.value,
        e.value,
        deep
      );
      return { state, value };
    });
  };
  const deferredState = (
    st: State,
    fnNode: AstNode,
    args: Args = null
  ): State => {
    const out = cloneState(st);
    out.dead = false;
    let later = laterMembers.get(fnNode);
    if (later === undefined) {
      later = index.membersWrittenLater(fnNode);
      laterMembers.set(fnNode, later);
    }
    for (const [b, v] of out.vars) {
      if (index.writtenLater(b, fnNode)) out.vars.delete(b);
      if (index.sharedLater(b, fnNode))
        for (const o of values.optionsOf(v)) {
          const cell = out.heap.get(o);
          if (cell !== undefined) expose(cell);
        }
    }
    for (const [v, cell] of out.heap) {
      if (args?.includes(v) === true) continue;
      if (cell.escaped) expose(cell);
      else for (const key of later) forget(cell, key);
    }
    return out;
  };
  const isolated = <T>(run: () => T, fn?: FnVal): T => {
    const outer = [site, inlined, special] as const;
    site = null;
    inlined = 0;
    special = fn === undefined ? special : specialized.has(fn);
    const out = run();
    [site, inlined, special] = outer;
    return out;
  };
  const runDeferred = (st: State, fn: FnVal): ReadonlySet<Val> => {
    const key = `${String(fn.id)}:${String(active > 0)}:${String(quiet > 0)}`;
    const hit = ran.get(key);
    if (hit !== undefined) return hit;
    if (stack.includes(fn.node)) return new Set(st.heap.keys());
    const [, mine] = scoped(() =>
      isolated(
        () => runFunction(deferredState(st, fn.node), fn, null, false),
        fn
      )
    );
    ran.set(key, mine);
    return mine;
  };
  const runCallback = (
    st: State,
    fn: FnVal,
    args: Args,
    predicate: boolean
  ): ReadonlyArray<Exit> =>
    isolated(
      () => runFunction(deferredState(st, fn.node, args), fn, args, predicate),
      fn
    );

  const unknownCall = (st: State, parts: ReadonlyArray<Val>): Val => {
    live += 1;
    for (const v of parts) escape(st, v);
    invalidate(st);
    return fresh();
  };
  const inline = (
    st: State,
    env: Env,
    fn: FnVal,
    args: Args,
    call: AstNode
  ): Val => {
    const { node } = fn;
    if (stack.includes(node)) {
      exposeAll(st, new Set(st.heap.keys()));
      return unknownCall(st, args ?? []);
    }
    if (inlined >= (active > 0 ? MAX_INLINE : MAX_SETUP_INLINE))
      return unknownCall(st, [fn, ...(args ?? [])]);
    if (active > 0 && quiet === 0) {
      const key = String(fn.id);
      if (!generic.has(key)) {
        generic.add(key);
        runCallback(st, fn, null, false);
      }
    }
    const outer = site;
    site ??= call;
    const direct = node["generator"] !== true && node["async"] !== true;
    const start = direct ? cloneState(st) : deferredState(st, node);
    const general = special;
    special ||= args === null || args.length > 0 || specialized.has(fn);
    inlined += 1;
    const [exits, mine] = scoped(() => runFunction(start, fn, args, false));
    inlined -= 1;
    special = general;
    site = outer;
    if (!direct) {
      exposeAll(st, mine);
      return unknownCall(st, args ?? []);
    }
    const out = merged(exits, false);
    if (out === undefined) {
      st.dead = true;
      return undef;
    }
    adopt(st, out.state);
    return out.value;
  };

  const deepSame = (st: State, a: Val, b: Val, depth = 0): boolean => {
    if (a === b) return true;
    if (values.truth(values.equal(a, b)) === true) return true;
    if (a.tag !== "obj" || b.tag !== "obj" || depth > 8) return false;
    if (a.isArray !== b.isArray) return false;
    const [ca, cb] = [st.heap.get(a), st.heap.get(b)];
    if (!ca?.complete || !cb?.complete) return false;
    if (ca.fields.size !== cb.fields.size) return false;
    return A.every([...ca.fields], ([k, v]) => {
      const w = cb.fields.get(k);
      return (
        w !== undefined &&
        v.tag !== "volatile" &&
        w.tag !== "volatile" &&
        deepSame(st, v, w, depth + 1)
      );
    });
  };
  const kindOf = (condition: unknown): ObligationFindingKind => {
    const n = X.unwrap(condition);
    if (!X.isNode(n)) return "constant-obligation";
    const pair = operands.get(n);
    if (pair === undefined) {
      const inner = X.typeOf(n) === "LogicalExpression" ? n["left"] : undefined;
      return inner === undefined ? "constant-obligation" : kindOf(inner);
    }
    const [a, b] =
      X.typeOf(n) === "BinaryExpression"
        ? [n["left"], n["right"]]
        : callPair(n);
    return pairKind(a, b, pair[0], pair[1]);
  };
  const callPair = (call: AstNode): readonly [unknown, unknown] => {
    const args = X.nodesOf(call, "arguments");
    const callee = X.unwrap(call["callee"]);
    return args.length > 1
      ? [args[0], args[1]]
      : [X.isNode(callee) ? callee["object"] : undefined, args[0]];
  };
  const outcomes = new Map<AstNode, Val>();
  const checkConjuncts = (
    condition: unknown,
    wanted: boolean,
    bareLiteral: boolean
  ): boolean => {
    const n = X.unwrap(condition);
    if (!X.isNode(n)) return false;
    const type = X.typeOf(n);
    if (
      type === "LogicalExpression" &&
      n["operator"] === (wanted ? "&&" : "||")
    )
      return A.some(
        A.map([n["left"], n["right"]], (side) =>
          checkConjuncts(side, wanted, false)
        ),
        (hit) => hit
      );
    if (type === "UnaryExpression" && n["operator"] === "!")
      return checkConjuncts(n["argument"], !wanted, bareLiteral);
    const v = outcomes.get(n);
    if (v === undefined || values.truth(v) !== wanted) return false;
    if (!bareLiteral && !X.comparesValues(n)) return false;
    record(kindOf(n), n);
    return true;
  };
  const checkReturn = (argument: unknown) => {
    checkConjuncts(argument, true, false);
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
    const asCondition = (wanted: boolean) => {
      if (!checkConjuncts(na, wanted, true)) live += 1;
    };
    const asPair = (same: boolean) => {
      if (same) record(pairKind(na, nb, a, b), call);
      else live += 1;
    };
    const differs = values.truth(values.equal(a, b)) === false;
    switch (kind) {
      case "truthy":
        return asCondition(!negated);
      case "falsy":
        return asCondition(negated);
      case "undefined":
        return asPair(negated ? a.tag === "lit" && a !== undef : a === undef);
      case "differ":
        return asPair(differs);
      case "same":
        if (b.tag === "lit" && typeof b.value === "boolean" && !negated)
          if (X.comparesValues(na)) return asCondition(b.value);
        return asPair(
          negated ? differs : values.truth(values.equal(a, b)) === true
        );
      case "deep":
        if (b.tag === "lit" && typeof b.value === "boolean" && !negated)
          if (X.comparesValues(na)) return asCondition(b.value);
        return asPair(
          negated
            ? a.tag === "lit" && b.tag === "lit" && differs
            : deepSame(st, a, b)
        );
    }
  };

  const runPredicate = (
    st: State,
    v: Val,
    args: Args,
    predicate: boolean,
    call: AstNode
  ): void => {
    if (v.tag === "choice") {
      for (const o of v.options) runPredicate(st, o, args, predicate, call);
      return;
    }
    if (v.tag === "wrapped") {
      runPredicate(st, v.body, args, false, call);
      return;
    }
    if (v.tag !== "fn") {
      record("unresolved", call);
      return;
    }
    if (stack.includes(v.node)) return;
    const before = live;
    const found = flagged;
    const exits = runCallback(st, v, args, predicate);
    const { node } = v;
    if (
      live === before &&
      flagged === found &&
      node["generator"] !== true &&
      node["async"] !== true &&
      A.every(
        exits,
        ({ value }) => value === undef || values.truth(value) === true
      )
    )
      record("vacuous-property", node);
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
      const paused = active;
      active = 0;
      const out = merged(runCallback(st, gen, null, false), true);
      active = paused;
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
        if (v === w && stable(v)) return [name, v] as const;
        const key = `${String(v.id)}:${String(w.id)}`;
        const hit = memo.get(key) ?? fresh();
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
    const init = field(st, spec, INIT_KEYS);
    if (init === undefined) return undefined;
    const known = new Set(st.vars.values());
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
      else check(p.tag === "obj" ? (field(st, p, CHECK_KEYS) ?? undef) : p);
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
    for (const key of CHECK_KEYS) {
      const v = cellFields(st, arg).get(key) ?? undef;
      const falsifiable = stated || values.truth(v) !== true;
      if (v !== undef && !(values.isCondition(v) && falsifiable)) check(v);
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
          A.some(CHECK_KEYS, (k) => k === key) &&
          checkConjuncts(p["value"], true, false)
        )
          hit = true;
        visit(p["value"]);
      }
    };
    for (const a of X.nodesOf(call, "arguments")) visit(a);
    return hit;
  };
  const within = (run: () => void) => {
    active += 1;
    run();
    active -= 1;
  };

  const elementsOf = (st: State, v: Val): ReadonlyArray<Val> | undefined => {
    if (v.tag !== "obj" || !v.isArray) return undefined;
    const cell = st.heap.get(v);
    const size =
      cell?.complete === true ? cell.fields.get("length") : undefined;
    if (size?.tag !== "lit" || typeof size.value !== "number") return undefined;
    if (size.value > MAX_ELEMENTS) return undefined;
    return A.makeBy(size.value, (i) => read(st, v, String(i))).slice(
      0,
      size.value
    );
  };
  const spreadItems = (
    st: State,
    raw: AstNode,
    value: Val
  ): ReadonlyArray<Item> => {
    const known = elementsOf(st, value);
    return known === undefined
      ? [{ node: raw, value, open: true }]
      : A.map(known, (v) => {
          const node: AstNode = { ...raw };
          outcomes.set(node, v);
          return { node, value: v, open: false };
        });
  };
  const evalItems = (
    st: State,
    env: Env,
    items: ReadonlyArray<unknown>
  ): ReadonlyArray<Item> =>
    A.flatMap(items, (raw): ReadonlyArray<Item> => {
      if (X.typeOf(raw) !== "SpreadElement" || !X.isNode(raw))
        return [{ node: raw, value: evaluate(st, env, raw), open: false }];
      const inner = X.unwrap(raw["argument"]);
      if (X.typeOf(inner) === "ArrayExpression")
        return evalItems(st, env, X.nodesOf(inner, "elements"));
      const value = evaluate(st, env, inner);
      return spreadItems(st, raw, value);
    });
  const variantsOf = (
    st: State,
    items: ReadonlyArray<Item>
  ): ReadonlyArray<ReadonlyArray<Item>> => {
    let out: ReadonlyArray<ReadonlyArray<Item>> = [[]];
    for (const item of items) {
      const { node } = item;
      const options = values.optionsOf(item.value);
      const splits =
        item.open &&
        X.isNode(node) &&
        out.length * options.length <= MAX_VARIANTS;
      const ways = splits
        ? A.map(options, (o) => spreadItems(st, node, o))
        : [[item]];
      out = A.flatMap(out, (head) => A.map(ways, (way) => [...head, ...way]));
    }
    return out;
  };
  const isStated = (items: ReadonlyArray<Item>, count: number): boolean =>
    items.length === 0 || A.every(items.slice(0, count), (item) => !item.open);
  const isCallable = (v: Val): boolean =>
    A.some(values.optionsOf(v), (o) => o.tag === "fn" || o.tag === "wrapped");
  const explicitIn = (
    st: State,
    path: string,
    items: ReadonlyArray<Item>
  ): ReadonlyArray<Item> =>
    A.filter(items, ({ open, value }) => {
      if (open) return false;
      if (TAPES.has(path)) return isTapeSpec(st, value);
      return (
        isCallable(value) ||
        (EXPLORERS.has(path) &&
          A.some(values.optionsOf(value), (o) => o.tag === "obj"))
      );
    });
  const runObligation = (
    st: State,
    path: string,
    call: AstNode,
    items: ReadonlyArray<Item>
  ): void => {
    const stated = EXPLORERS.has(path) && literalChecks(call);
    for (const variant of variantsOf(st, items)) {
      if (A.some(variant, (item) => item.open)) record("unresolved", call);
      const item = PROPERTIES.has(path) ? variant.at(-1) : variant[0];
      const slots =
        item?.open === true ? explicitIn(st, path, variant) : [item];
      for (const slot of slots) {
        const value = slot?.value ?? undef;
        if (TAPES.has(path)) runTape(st, value, call);
        else if (EXPLORERS.has(path)) runModel(st, value, call, stated);
        else runPredicate(st, value, null, true, call);
      }
    }
  };
  const runWrapper = (
    st: State,
    call: AstNode,
    items: ReadonlyArray<Item>
  ): void => {
    const anywhere = A.some(items, (item) => item.open);
    const found = A.map(variantsOf(st, items), (variant) => ({
      open: A.some(variant, (item) => item.open),
      specs: A.filter(anywhere ? variant : variant.slice(0, 1), (item) =>
        isTapeSpec(st, item.value)
      ),
    }));
    if (!A.some(found, ({ specs }) => specs.length > 0)) return;
    for (const { open, specs } of found) {
      if (open) record("unresolved", call);
      for (const spec of specs) runTape(st, spec.value, call);
    }
  };
  const applyApi = (
    st: State,
    env: Env,
    path: string,
    call: AstNode,
    items: ReadonlyArray<Item>
  ): Val | undefined => {
    const nodes = A.map(items, (item) => item.node);
    const vals = A.map(items, (item) => item.value);
    const [first = undef, second = undef] = vals;
    const open = A.some(items, (item) => item.open);
    const assertion = ASSERTIONS.get(path);
    if (open && (assertion !== undefined || GUARDS.has(path)))
      record("unresolved", call);
    if (open && RUNNERS.has(path)) within(() => record("unresolved", call));
    if (assertion !== undefined) {
      if (!isStated(items, ARITY[assertion])) return unknownCall(st, vals);
      judge(st, assertion, call, nodes, vals, false);
      return undef;
    }
    if (GUARDS.has(path) && !isStated(items, 1)) return unknownCall(st, vals);
    if (path === "expect")
      return values.expectation(
        first,
        X.isNode(nodes[0]) ? nodes[0] : undefined,
        false
      );
    if (OBLIGATIONS.has(path)) {
      within(() => runObligation(st, path, call, items));
      return unknownCall(st, vals);
    }
    if (path === "fc.pre") {
      if (values.truth(first) === false) record("vacuous-guard", call);
      return undef;
    }
    if (EFFECT_FUNCTIONS.has(path)) {
      const body = A.findFirst(vals, isCallable);
      unknownCall(st, vals);
      return body._tag === "Some"
        ? values.wrapped(body.value)
        : values.api(path);
    }
    if (open) return undefined;
    if (PURE_GLOBALS.has(path) && vals.length === 1)
      return values.coerce(path, first);
    if (Str.startsWith("Math.")(path) && path !== "Math.random")
      return A.some(vals, (v) => v.tag === "obj" || v.tag === "fn")
        ? fresh()
        : values.term(`call:${path}`, vals);
    if (path === "Object.is" && vals.length === 2) {
      operands.set(call, [first, second]);
      return first === second ? lit(true) : fresh();
    }
    if (path === "Object.freeze") return first;
    if (path === "Object.assign" && first.tag === "obj") {
      for (const from of vals.slice(1)) copyFields(st, env, first, from);
      return first;
    }
    return undefined;
  };
  const copyFields = (st: State, env: Env, into: Val, from: Val) => {
    const cell = st.heap.get(from);
    if (from.tag !== "obj" || cell === undefined) {
      if (from.tag !== "lit") write(st, into, null, fresh());
      return;
    }
    const entries = [...cell.fields];
    const target = cellOf(st, into);
    if (!cell.complete) {
      const known = new Set(A.map(entries, ([k]) => k));
      for (const k of target.fields.keys())
        if (!known.has(k)) target.fields.delete(k);
      target.complete = false;
      touched.add(into);
    }
    for (const [k, v] of entries)
      write(st, into, k, v.tag === "volatile" ? fresh() : v);
  };
  const applyNamed = (
    st: State,
    name: string,
    base: Val | undefined,
    call: AstNode,
    vals: ReadonlyArray<Val>
  ): Val | undefined => {
    const pair: readonly [Val | undefined, Val | undefined] =
      vals.length === 2 ? [vals[0], vals[1]] : [base, vals[0]];
    if (name === "eq" || name === "Eq" || name === "equals") {
      const [a, b] = pair;
      if (a === undefined || b === undefined || vals.length > 2)
        return undefined;
      operands.set(call, [a, b]);
      return deepSame(st, a, b) ? lit(true) : undefined;
    }
    if ((name === "Implies" || name === "implies") && pair[0] && pair[1]) {
      const v = values.logical("or", values.not(pair[0]), pair[1]);
      return values.truth(v) === true ? lit(true) : undefined;
    }
    return undefined;
  };
  const isTapeSpec = (st: State, spec: Val): boolean => {
    if (spec.tag === "choice")
      return A.some(spec.options, (o) => isTapeSpec(st, o));
    if (spec.tag !== "obj") return false;
    const fields = cellFields(st, spec);
    const [gen, run] = [fields.get("gen"), fields.get("prop")];
    return (
      gen !== undefined &&
      run !== undefined &&
      (values.isTracked(gen) || values.isTracked(run)) &&
      run.tag !== "lit" &&
      run.tag !== "obj"
    );
  };
  const mayObligate = (v: Val): boolean =>
    v.tag === "api" && OBLIGATIONS.has(v.path);
  const evalCall = (st: State, env: Env, call: AstNode): Val => {
    const callee = X.unwrap(call["callee"]);
    let base: Val | undefined;
    let key = "";
    let target: Val;
    if (X.isNode(callee) && X.typeOf(callee) === "MemberExpression") {
      base = evaluate(st, env, callee["object"]);
      key = memberKey(st, env, callee);
      target = read(st, base, key);
    } else {
      target = evaluate(st, env, callee);
      if (X.typeOf(callee) === "Identifier") key = X.textOf(callee, "name");
    }
    const items = evalItems(st, env, X.nodesOf(call, "arguments"));
    const vals = A.map(items, (item) => item.value);
    const spread = A.some(items, (item) => item.open);
    if (st.dead) return undef;
    if (base?.tag === "expect") {
      const matcher = MATCHERS.get(key);
      if (matcher === undefined) {
        live += 1;
        return unknownCall(st, vals);
      }
      if (spread) record("unresolved", call);
      if (ARITY[matcher] > 1 && !isStated(items, 1))
        return unknownCall(st, vals);
      judge(
        st,
        matcher,
        call,
        [base.node, ...A.map(items, (item) => item.node)],
        [base.subject, ...vals],
        base.negated
      );
      return undef;
    }
    if (target.tag === "api") {
      const out = applyApi(st, env, target.path, call, items);
      if (out !== undefined) return out;
    }
    if (target.tag === "fn")
      return inline(st, env, target, spread ? null : vals, call);
    const named = spread ? undefined : applyNamed(st, key, base, call, vals);
    if (named !== undefined) return named;
    within(() => runWrapper(st, call, items));
    if (target.tag === "choice" && A.some(target.options, mayObligate))
      within(() => record("unresolved", call));
    return unknownCall(st, [
      target,
      ...(base === undefined ? [] : [base]),
      ...vals,
    ]);
  };

  const evalObject = (st: State, env: Env, node: AstNode): Val => {
    const out = newObject(st, [], true);
    for (const p of X.nodesOf(node, "properties")) {
      if (!X.isNode(p)) continue;
      if (X.typeOf(p) === "SpreadElement") {
        copyFields(st, env, out, evaluate(st, env, p["argument"]));
        continue;
      }
      const key = memberKey(st, env, p);
      const v = evaluate(st, env, p["value"]);
      const accessor = p["kind"] === "get" || p["kind"] === "set";
      write(st, out, key, accessor ? values.volatile() : v);
      if (key === "__proto__") cellOf(st, out).complete = false;
    }
    return out;
  };
  const evalArray = (st: State, env: Env, node: AstNode): Val => {
    const items = evalItems(st, env, X.nodesOf(node, "elements"));
    return values.either(
      A.map(variantsOf(st, items), (variant) => {
        if (A.some(variant, (item) => item.open)) {
          for (const item of variant) escape(st, item.value);
          return newObject(st, [], false, true);
        }
        return newObject(
          st,
          [
            ...A.map(variant, (item, i) => [String(i), item.value] as const),
            ["length", lit(variant.length)],
          ],
          true,
          true
        );
      })
    );
  };
  const evalAssign = (st: State, env: Env, node: AstNode): Val => {
    const op = X.textOf(node, "operator");
    const { left, right } = node;
    if (op === "=") {
      const v = evaluate(st, env, right);
      bindPattern(st, env, left, v, "assign");
      return v;
    }
    const cur = evaluate(st, env, left);
    if (op === "&&=" || op === "||=" || op === "??=")
      return branch(
        st,
        () => cur,
        (s) => {
          const v = evaluate(s, env, right);
          bindPattern(s, env, left, v, "assign");
          return v;
        }
      );
    const v = values.binary(
      Str.slice(0, -1)(op),
      cur,
      evaluate(st, env, right)
    );
    bindPattern(st, env, left, v, "assign");
    return v;
  };
  const nullish = (v: Val): boolean | undefined => {
    if (v.tag === "lit") return v.value === null || v.value === undefined;
    return v.tag === "obj" || v.tag === "fn" ? false : undefined;
  };
  const evalLogical = (st: State, env: Env, node: AstNode): Val => {
    const op = X.textOf(node, "operator");
    const left = evaluate(st, env, node["left"]);
    const known = op === "??" ? nullish(left) : values.truth(left);
    const takesRight = op === "||" ? known === false : known === true;
    if (known !== undefined && !takesRight) {
      quietly(() => evaluate(cloneState(st), env, node["right"]));
      return left;
    }
    if (known !== undefined) return evaluate(st, env, node["right"]);
    const other = cloneState(st);
    const right = evaluate(other, env, node["right"]);
    const [joined] = joinStates(st, other);
    adopt(st, joined);
    if (values.isTracked(left) || values.isTracked(right))
      return values.either([left, right]);
    if (op === "??") return values.term("??", [left, right]);
    return values.logical(op === "&&" ? "and" : "or", left, right);
  };
  const evalConditional = (st: State, env: Env, node: AstNode): Val => {
    const known = values.truth(evaluate(st, env, node["test"]));
    if (known !== undefined) {
      if (X.comparesValues(node["test"]))
        deadBranch(known ? node["alternate"] : node["consequent"]);
      return evaluate(st, env, known ? node["consequent"] : node["alternate"]);
    }
    return branch(
      st,
      (s) => evaluate(s, env, node["consequent"]),
      (s) => evaluate(s, env, node["alternate"])
    );
  };
  const evalUpdate = (st: State, env: Env, node: AstNode): Val => {
    const cur = evaluate(st, env, node["argument"]);
    const op = X.textOf(node, "operator") === "++" ? "+" : "-";
    const one =
      cur.tag === "lit" && typeof cur.value === "bigint" ? lit(1n) : lit(1);
    const next =
      cur.tag === "lit" ? values.binary(op, cur, one) : values.term(op, [cur]);
    bindPattern(st, env, node["argument"], next, "assign");
    return node["prefix"] === true ? next : cur;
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
    for (const m of X.nodesOf(node["body"], "body")) {
      if (!X.isNode(m)) continue;
      if (X.typeOf(m) === "StaticBlock")
        block(body, { scope: makeScope(scope, m), frame: env.frame }, [
          ...X.nodesOf(m, "body"),
        ]);
      else if (X.isNode(m["value"]))
        escape(body, evaluate(body, inner, m["value"]));
      body.dead = false;
    }
    invalidate(st);
  };
  const evaluate = (st: State, env: Env, raw: unknown): Val => {
    const n = X.unwrap(raw);
    if (!X.isNode(n)) return undef;
    const v = evaluateNode(st, env, n);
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
      case "TemplateLiteral":
        return values.template(
          A.map(X.nodesOf(n, "quasis"), (q) =>
            X.isNode(q) ? X.textOf(q["value"], "cooked") : ""
          ),
          A.map(X.nodesOf(n, "expressions"), (e) => evaluate(st, env, e))
        );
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
        return evalCall(st, env, n);
      case "NewExpression": {
        const target = evaluate(st, env, n["callee"]);
        const vals = A.map(
          evalItems(st, env, X.nodesOf(n, "arguments")),
          (item) => item.value
        );
        return unknownCall(st, [target, ...vals]);
      }
      case "BinaryExpression": {
        const a = evaluate(st, env, n["left"]);
        const b = evaluate(st, env, n["right"]);
        const op = X.textOf(n, "operator");
        if (isComparison(op)) operands.set(n, [a, b]);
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
        return values.unary(op, evaluate(st, env, arg));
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
      default: {
        const parts = A.map(X.childrenOf(n), (c) => {
          const type = X.typeOf(c);
          return Str.endsWith("Expression")(type) ||
            Str.startsWith("JSX")(type) ||
            type === "Literal" ||
            type === "Identifier"
            ? evaluate(st, env, c)
            : undef;
        });
        return unknownCall(st, parts);
      }
    }
  };

  const havoc = (st: State, node: AstNode, mine: ReadonlySet<Val>): void => {
    const { names, keys } = index.mutatedWithin(node);
    for (const b of st.vars.keys()) if (names.has(b.name)) st.vars.delete(b);
    for (const cell of st.heap.values())
      for (const key of keys) if (cell.escaped) forget(cell, key);
    exposeAll(st, mine);
    if (X.suspends(node)) invalidate(st);
    st.dead = false;
  };
  const speculate = (st: State, run: (s: State) => void) => {
    const [, mine] = scoped(() => quietly(() => run(cloneState(st))));
    return mine;
  };
  const execLoop = (st: State, outer: Env, n: AstNode): void => {
    const env: Env = { scope: makeScope(outer.scope, n), frame: outer.frame };
    const type = X.typeOf(n);
    const { body, init, left, right, test, update } = n;
    if (type === "ForStatement" && X.isNode(init)) {
      if (X.typeOf(init) === "VariableDeclaration") {
        for (const name of X.declaredNames([init])) declare(env.scope, name);
        exec(st, env, init);
      } else evaluate(st, env, init);
    }
    const isEach = type === "ForInStatement" || type === "ForOfStatement";
    if (isEach) {
      const over = evaluate(st, env, right);
      const cell = st.heap.get(over);
      const empty =
        over.tag === "obj" &&
        over.isArray &&
        cell?.complete === true &&
        cell.fields.get("length") === lit(0);
      if (empty) {
        deadBranch(body);
        return;
      }
      escape(st, over);
    } else if (type !== "DoWhileStatement" && X.isNode(test)) {
      const entry = quietly(() => evaluate(cloneState(st), env, test));
      if (values.truth(entry) === false) {
        evaluate(st, env, test);
        deadBranch(body);
        return;
      }
    }
    const once = (s: State) => {
      if (isEach && X.typeOf(left) === "VariableDeclaration") {
        for (const name of X.declaredNames([left])) declare(env.scope, name);
        for (const d of X.nodesOf(left, "declarations"))
          if (X.isNode(d)) bindPattern(s, env, d["id"], fresh(), "declare");
      } else if (isEach) bindPattern(s, env, left, fresh(), "assign");
      if (X.isNode(test) && type !== "DoWhileStatement") evaluate(s, env, test);
      exec(s, env, body);
      if (s.dead) return;
      if (X.isNode(update)) evaluate(s, env, update);
      if (X.isNode(test) && type === "DoWhileStatement") evaluate(s, env, test);
    };
    const guess = cloneState(st);
    havoc(guess, n, new Set());
    const exits = env.frame.exits.length;
    const mine = speculate(guess, once);
    env.frame.exits.length = exits;
    havoc(st, n, mine);
    once(cloneState(st));
    const endless =
      !isEach &&
      (type === "ForStatement" && !X.isNode(test)
        ? true
        : test !== null &&
          test !== undefined &&
          values.truth(quietly(() => evaluate(cloneState(st), env, test))) ===
            true);
    st.dead = endless && X.isNode(body) && !X.breaksOut(body);
  };
  const execIf = (st: State, env: Env, n: AstNode): void => {
    const { alternate, consequent, test } = n;
    const known = values.truth(evaluate(st, env, test));
    if (known !== undefined) {
      deadBranch(known ? alternate : consequent);
      const taken = known ? consequent : alternate;
      if (X.isNode(taken)) exec(st, env, taken);
      return;
    }
    branch(
      st,
      (s) => {
        exec(s, env, consequent);
        return undef;
      },
      (s) => {
        if (X.isNode(alternate)) exec(s, env, alternate);
        return undef;
      }
    );
  };
  const execTry = (st: State, env: Env, n: AstNode): void => {
    const { block: body, finalizer, handler } = n;
    const before = cloneState(st);
    const [, mine] = scoped(() => exec(st, env, body));
    if (X.isNode(body)) havoc(before, body, mine);
    if (X.isNode(handler)) {
      const caught = cloneState(before);
      const scope = makeScope(env.scope, handler);
      const inner: Env = { scope, frame: env.frame };
      for (const name of X.patternNames(handler["param"])) declare(scope, name);
      bindPattern(caught, inner, handler["param"], fresh(), "declare");
      exec(caught, inner, handler["body"]);
      const [joined] = joinStates(st, caught);
      adopt(st, joined);
    }
    if (X.isNode(finalizer)) {
      if (st.dead) exec(before, env, finalizer);
      else exec(st, env, finalizer);
    }
  };
  const execSwitch = (st: State, env: Env, n: AstNode): void => {
    evaluate(st, env, n["discriminant"]);
    const scope = makeScope(env.scope, n);
    const inner: Env = { scope, frame: env.frame };
    const cases = A.filter(X.nodesOf(n, "cases"), X.isNode);
    const statements = A.flatMap(cases, (c) => X.nodesOf(c, "consequent"));
    hoist(st, inner, statements);
    const entry = cloneState(st);
    let through: State = { ...cloneState(st), dead: true };
    let open = !A.some(cases, (c) => !X.isNode(c["test"]));
    const [, mine] = scoped(() => {
      for (const c of cases) {
        const from = cloneState(entry);
        if (X.isNode(c["test"])) evaluate(from, inner, c["test"]);
        const [start] = joinStates(from, through);
        through = cloneState(start);
        for (const s of X.nodesOf(c, "consequent"))
          if (!through.dead) exec(through, inner, s);
        open ||= X.breaksOut(c);
      }
    });
    havoc(st, n, mine);
    st.dead = !open && through.dead;
  };
  const hoist = (
    st: State,
    env: Env,
    statements: ReadonlyArray<unknown>
  ): void => {
    for (const name of X.declaredNames(statements)) {
      const b = declare(env.scope, name);
      st.vars.delete(b);
    }
    for (const raw of statements) {
      const s =
        X.isNode(raw) && X.isNode(raw["declaration"])
          ? raw["declaration"]
          : raw;
      if (!X.isNode(s) || X.typeOf(s) !== "FunctionDeclaration") continue;
      for (const name of X.patternNames(s["id"]))
        st.vars.set(declare(env.scope, name), closure(env, s));
    }
  };
  const block = (
    st: State,
    env: Env,
    statements: ReadonlyArray<unknown>
  ): void => {
    hoist(st, env, statements);
    for (const s of statements) {
      if (st.dead) {
        if (X.typeOf(s) !== "FunctionDeclaration") deadBranch(s);
        continue;
      }
      exec(st, env, s);
    }
  };
  const execImport = (st: State, env: Env, n: AstNode): void => {
    const from = X.textOf(n["source"], "value");
    for (const s of X.nodesOf(n, "specifiers")) {
      if (!X.isNode(s)) continue;
      const type = X.typeOf(s);
      let name = X.textOf(s["imported"], "name");
      if (type === "ImportNamespaceSpecifier") name = "*";
      else if (type === "ImportDefaultSpecifier") name = "default";
      else if (name === "") name = X.textOf(s["imported"], "value");
      const path = importedApi(from, name);
      for (const local of X.patternNames(s["local"]))
        st.vars.set(
          declare(env.scope, local),
          path === null ? fresh() : values.api(path)
        );
    }
  };
  const exec = (st: State, env: Env, raw: unknown): void => {
    if (!X.isNode(raw)) return;
    const n = raw;
    switch (X.typeOf(n)) {
      case "ExpressionStatement":
        evaluate(st, env, n["expression"]);
        return;
      case "VariableDeclaration":
        for (const d of X.nodesOf(n, "declarations")) {
          if (!X.isNode(d)) continue;
          if (!X.isNode(d["init"]) && n["kind"] === "var") continue;
          const v = evaluate(st, env, d["init"]);
          if (!st.dead) bindPattern(st, env, d["id"], v, "declare");
        }
        return;
      case "ReturnStatement": {
        const value = X.isNode(n["argument"])
          ? evaluate(st, env, n["argument"])
          : undef;
        if (st.dead) return;
        if (env.frame.predicate) checkReturn(n["argument"]);
        env.frame.exits.push({ value, state: cloneState(st) });
        st.dead = true;
        return;
      }
      case "ThrowStatement":
        evaluate(st, env, n["argument"]);
        live += 1;
        st.dead = true;
        return;
      case "BreakStatement":
      case "ContinueStatement":
        st.dead = true;
        return;
      case "BlockStatement":
      case "TSModuleBlock":
        block(
          st,
          { scope: makeScope(env.scope, n), frame: env.frame },
          X.nodesOf(n, "body")
        );
        return;
      case "IfStatement":
        execIf(st, env, n);
        return;
      case "ForStatement":
      case "ForInStatement":
      case "ForOfStatement":
      case "WhileStatement":
      case "DoWhileStatement":
        execLoop(st, env, n);
        return;
      case "LabeledStatement": {
        const before = cloneState(st);
        const [, mine] = scoped(() => exec(st, env, n["body"]));
        if (X.isNode(n["body"])) havoc(before, n["body"], mine);
        adopt(st, before);
        return;
      }
      case "TryStatement":
        execTry(st, env, n);
        return;
      case "SwitchStatement":
        execSwitch(st, env, n);
        return;
      case "ClassDeclaration":
        evalClass(st, env, n);
        return;
      case "ImportDeclaration":
        execImport(st, env, n);
        return;
      case "ExportNamedDeclaration":
        exec(st, env, n["declaration"]);
        return;
      case "ExportDefaultDeclaration": {
        const { declaration } = n;
        if (X.typeOf(declaration) === "ClassDeclaration")
          exec(st, env, declaration);
        else if (X.isFunction(declaration)) closure(env, declaration);
        else evaluate(st, env, declaration);
        return;
      }
      case "TSExportAssignment":
        evaluate(st, env, n["expression"]);
        return;
      case "TSModuleDeclaration":
        exec(st, env, n["body"]);
        return;
      default:
    }
  };

  const scope = makeScope(null, program);
  const frame = makeFrame(false);
  const env: Env = { scope, frame };
  const st: State = { vars: new Map(), heap: new Map(), dead: false };
  for (const name of X.hoistedVars(program))
    st.vars.set(declare(scope, name), undef);
  try {
    block(st, env, X.nodesOf(program, "body"));
    for (const fn of frame.created) if (!executed.has(fn)) runDeferred(st, fn);
  } catch {
    return [{ kind: "unresolved", offset: 0 }];
  }
  return A.sort(
    [...findings.values(), ...unresolved.values()],
    Order.mapInput(Order.Number, (f: ObligationFinding) => f.offset)
  );
};

export const analyzeObligations = (input: {
  readonly parsed: ReturnType<typeof parseJsSync>;
  readonly source: string;
  readonly workLimit?: number | undefined;
}): ReadonlyArray<ObligationFinding> => {
  const { parsed, source, workLimit = DEFAULT_WORK_LIMIT } = input;
  if (parsed.errors.length > 0) return [{ kind: "unresolved", offset: 0 }];
  const program: AstNode = { ...parsed.program };
  return X.mentions({ program, names: TRIGGERS }) || X.statesTape(program)
    ? evaluateProgram(program, source, workLimit)
    : [];
};
export const detectTautologicalObligations = (input: {
  readonly filename: string;
  readonly source: string;
  readonly workLimit?: number | undefined;
}): ReadonlyArray<ObligationFinding> =>
  analyzeObligations({ ...input, parsed: parseSourceSync(input) });
