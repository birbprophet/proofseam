import * as A from "effect/Array";
import * as Str from "effect/String";

import { convertAction, hasTapeArgIn } from "../obligation-helpers.ts";
import * as X from "../obligation-syntax.ts";
import type {
  AstNode,
  Effects,
  FnVal,
  Marks,
  State,
  Val,
} from "../obligation-values.ts";
import * as V from "../obligation-values.ts";
import {
  type Args,
  type Env,
  type Exit,
  type Runtime,
  sharedConst,
  sharedOps,
} from "./shared.ts";

const {
  ASSERTIONS,
  GUARDS,
  MATCHERS,
  MAX_INLINE,
  MAX_SETUP_INLINE,
  MAX_SETUP_TAPE_INLINE,
  PURE_GLOBALS,
} = sharedConst;
const { adopt, lookup, makeFrame } = sharedOps;

const create = (rt: Runtime) => {
  const {
    cellOf,
    charge,
    checkReturn,
    cloneState,
    executed,
    exportedFns,
    forwardedParams,
    fresh,
    generic,
    index,
    lit,
    mayCoerce,
    mayHook,
    ran,
    scoped,
    shaped,
    specialized,
    stack,
    undef,
    values,
  } = rt;
  const applyEffects: Runtime["applyEffects"] = (...args) =>
    rt.applyEffects(...args);
  const arrayOf: Runtime["arrayOf"] = (...args) => rt.arrayOf(...args);
  const bindPattern: Runtime["bindPattern"] = (...args) =>
    rt.bindPattern(...args);
  const block: Runtime["block"] = (...args) => rt.block(...args);
  const declare: Runtime["declare"] = (...args) => rt.declare(...args);
  const deferredState: Runtime["deferredState"] = (...args) =>
    rt.deferredState(...args);
  const escape: Runtime["escape"] = (...args) => rt.escape(...args);
  const evaluate: Runtime["evaluate"] = (...args) => rt.evaluate(...args);
  const expose: Runtime["expose"] = (...args) => rt.expose(...args);
  const exposeEverything: Runtime["exposeEverything"] = (...args) =>
    rt.exposeEverything(...args);
  const globalVal: Runtime["globalVal"] = (...args) => rt.globalVal(...args);
  const invalidate: Runtime["invalidate"] = (...args) => rt.invalidate(...args);
  const isInertValue: Runtime["isInertValue"] = (...args) =>
    rt.isInertValue(...args);
  const isTapeSpec: Runtime["isTapeSpec"] = (...args) => rt.isTapeSpec(...args);
  const joinStates: Runtime["joinStates"] = (...args) => rt.joinStates(...args);
  const makeScope: Runtime["makeScope"] = (...args) => rt.makeScope(...args);

  const convert = (st: State, ...vals: ReadonlyArray<Val>) => {
    const active = A.filter(vals, (v) => !isInertValue(st, v));
    const savedLive = rt.live;
    const action = convertAction({
      st,
      vals: active,
      shaped,
      mayCoerce,
      mayHook,
      sourcesOf: values.sourcesOf,
      isRoaming: values.isRoaming,
      charge,
    });
    if (action === "skip") return;
    const prev = st.coercing;
    if ((action === "hook" || action === "coerce-state") && st.roaming)
      st.coercing = true;
    if (active.length > 0) unknownCall(st, active);
    st.coercing = prev;
    if (action !== "hook") rt.live = savedLive;
  };
  const memberKey = (st: State, env: Env, member: AstNode): string => {
    const known = X.staticKey(member);
    if (known !== null) return known;
    const key = evaluate(st, env, member["property"] ?? member["key"]);
    convert(st, key);
    return key.tag === "lit"
      ? X.propertyName(String(key.value))
      : `@${String(key.id)}`;
  };

  const runFunction = (
    st: State,
    fn: FnVal,
    args: Args,
    predicate: boolean,
    self?: Val
  ): ReadonlyArray<Exit> => {
    const { node } = fn;
    const frame = makeFrame(predicate);
    const scope = makeScope(fn.scope, node);
    const env: Env = { scope, frame };
    executed.add(fn);
    stack.push(node);
    if (X.typeOf(node) !== "ArrowFunctionExpression") {
      const supplied = args !== null && X.usesReceiver(node);
      st.vars.set(declare(scope, "this"), self ?? fresh());
      st.vars.set(
        declare(scope, "arguments"),
        supplied ? arrayOf(st, args) : fresh()
      );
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
        bindPattern(
          st,
          env,
          p["argument"],
          args === null ? fresh() : arrayOf(st, args.slice(i)),
          "declare"
        );
      else {
        const argVal = args === null ? fresh() : (args[i] ?? undef);
        if (
          args === null &&
          rt.activeExportedFn === node &&
          X.typeOf(X.unwrap(p)) === "Identifier"
        )
          forwardedParams.set(argVal, node);
        bindPattern(st, env, p, argVal, "declare");
      }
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
        e.state.vars.each((b) => {
          if (b.fnNode === node) e.state.vars.delete(b);
        });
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
  const exposeDeep = (st: State, v: Val, above?: Set<Val>): void => {
    const known = st.heap.get(v);
    if (v.tag !== "choice" && (known === undefined || V.isBare(known))) return;
    const seen = above ?? new Set<Val>();
    if (seen.has(v)) return;
    seen.add(v);
    if (v.tag === "choice") {
      for (const o of v.options) exposeDeep(st, o, seen);
      return;
    }
    const cell = cellOf(st, v);
    const inner = [...cell.fields.values()];
    expose(cell);
    for (const x of inner) exposeDeep(st, x, seen);
  };
  const isolated = <T>(run: () => T, fn?: FnVal): T => {
    const outer = [rt.site, rt.inlined, rt.special] as const;
    rt.site = null;
    rt.inlined = 0;
    rt.special = fn === undefined ? special : specialized.has(fn);
    const out = run();
    [rt.site, rt.inlined, rt.special] = outer;
    return out;
  };
  const calleeOf = (
    st: State,
    fn: FnVal,
    callee: unknown,
    locals: ReadonlySet<string>
  ): Val | undefined => {
    const c = X.unwrap(callee);
    if (!X.isNode(c)) return undefined;
    if (X.typeOf(c) === "Identifier") {
      const name = X.textOf(c, "name");
      if (locals.has(name)) return undefined;
      const b = lookup(fn.scope, name);
      return b === undefined ? globalVal(name) : st.vars.get(b);
    }
    if (X.typeOf(c) !== "MemberExpression") return undefined;
    const object = X.unwrap(c["object"]);
    const key = X.staticKey(c);
    if (key === null || !X.isNode(object)) return undefined;
    if (X.typeOf(object) === "CallExpression") {
      const maker = calleeOf(st, fn, object["callee"], locals);
      return maker?.tag === "api" &&
        maker.path === "expect" &&
        MATCHERS.has(key)
        ? maker
        : undefined;
    }
    const base = calleeOf(st, fn, object, locals);
    return base?.tag === "api" && X.API_ROOTS.has(base.path)
      ? values.api(`${base.path}.${key}`)
      : undefined;
  };
  const isInert = (path: string): boolean =>
    ASSERTIONS.has(path) ||
    GUARDS.has(path) ||
    PURE_GLOBALS.has(path) ||
    path === "Object.is" ||
    Str.startsWith("Math.")(path);
  const cannotMutate = (
    st: State,
    fn: FnVal,
    seen = new Set<AstNode>()
  ): boolean => {
    const { node } = fn;
    if (seen.has(node)) return true;
    seen.add(node);
    const locals = X.localNames(node);
    const isOwn = (pattern: unknown) =>
      X.patternMembers(pattern).length === 0 &&
      A.every(X.patternNames(pattern), (name) => locals.has(name));
    const inert = (n: AstNode): boolean => {
      charge(1);
      const type = X.typeOf(n);
      if (X.IMPURE.has(type) || n["generator"] === true || n["async"] === true)
        return false;
      if (type === "AssignmentExpression" && !isOwn(n["left"])) return false;
      if (type === "UpdateExpression" && !isOwn(n["argument"])) return false;
      if (type === "UnaryExpression" && n["operator"] === "delete")
        return false;
      if (type === "MemberExpression" && index.hasAccessor(X.staticKey(n)))
        return false;
      if (type === "CallExpression") {
        const target = calleeOf(st, fn, n["callee"], locals);
        const safe =
          target?.tag === "fn"
            ? cannotMutate(st, target, seen)
            : target?.tag === "api" && isInert(target.path);
        if (!safe) return false;
      }
      return A.every(X.childrenOf(n), inert);
    };
    return inert(node);
  };
  const marksOf = (st: State): Marks => {
    const marks = new V.Marks();
    st.heap.markLost(marks);
    return marks;
  };
  const NOTHING: Effects = { cells: new V.Marks(), roams: false };
  const runDeferred = (st: State, fn: FnVal): Effects => {
    const key = `${String(fn.id)}:${String(rt.active > 0)}:${String(
      rt.quiet > 0
    )}`;
    const hit = ran.get(key);
    if (hit !== undefined) return hit;
    if (stack.includes(fn.node))
      return cannotMutate(st, fn)
        ? NOTHING
        : { cells: marksOf(st), roams: true };
    const [, mine] = scoped(() =>
      isolated(() => {
        const savedFn = rt.activeExportedFn;
        rt.activeExportedFn = exportedFns.has(fn.node) ? fn.node : null;
        const exits = runFunction(deferredState(st, fn.node), fn, null, false);
        rt.activeExportedFn = savedFn;
        stack.push(fn.node);
        for (const e of exits) escape(e.state, e.value);
        stack.pop();
      }, fn)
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

  const unknownCall = (
    st: State,
    parts: ReadonlyArray<Val>,
    lost = false
  ): Val => {
    rt.live += 1;
    const entry = lost ? cloneState(st) : undefined;
    const [, mine] = scoped(() => {
      for (const v of parts) escape(st, v);
      invalidate(st, lost);
    });
    if (entry === undefined) return fresh();
    mine.cells.loseAll();
    rt.touched.addAll(mine.cells);
    recallEntry(entry, st, mine);
    return fresh();
  };
  const recallEntry = (entry: State, after: State, mine: Effects) => {
    const erased = (now: Val | undefined, then: Val) =>
      now === undefined || (now.tag === "opaque" && now !== then);
    entry.vars.eachUnlike(after.vars, (b, then, now) => {
      if (erased(now, then) && index.isWritten(b))
        after.vars.set(b, fresh(then, index.mayAlias(b)));
    });
    entry.heap.eachMarked(mine.cells, (v, then, gone) => {
      const seen = after.heap.get(v);
      if (!gone || seen === undefined) return;
      const lost =
        seen.fields === then.fields
          ? []
          : A.filter([...then.fields], ([k, value]) =>
              erased(seen.fields.get(k), value)
            );
      if (lost.length === 0 && (seen.wasComplete || !then.complete)) return;
      const now = cellOf(after, v);
      now.wasComplete ||= then.complete;
      if (lost.length === 0) return;
      for (const [k] of lost) now.fields.delete(k);
      now.former = new Map([...now.former, ...lost]);
    });
  };
  const inline = (
    st: State,
    env: Env,
    fn: FnVal,
    args: Args,
    call: AstNode,
    self?: Val
  ): Val => {
    const { node } = fn;
    const recursive = stack.includes(node);
    const setupLimit = hasTapeArgIn({
      active: rt.active,
      args,
      isTapeSpec: (arg) => isTapeSpec(st, arg),
    })
      ? MAX_SETUP_TAPE_INLINE
      : MAX_SETUP_INLINE;
    const limit = rt.active > 0 ? MAX_INLINE : setupLimit;
    if (recursive || rt.inlined >= limit) {
      if (cannotMutate(st, fn)) return fresh(undefined, true);
      if (recursive) exposeEverything(st);
      const given = [...(args ?? []), ...(self === undefined ? [] : [self])];
      return unknownCall(st, recursive ? given : [fn, ...given], true);
    }
    if (rt.active > 0 && rt.quiet === 0) {
      const key = String(fn.id);
      if (!generic.has(key)) {
        generic.add(key);
        const savedLive = rt.live;
        runCallback(st, fn, null, false);
        rt.live = savedLive;
      }
    }
    const outer = rt.site;
    rt.site ??= call;
    const direct = node["generator"] !== true && node["async"] !== true;
    const start = direct ? cloneState(st) : deferredState(st, node);
    const general = rt.special;
    rt.special ||= args === null || args.length > 0 || specialized.has(fn);
    rt.inlined += 1;
    const [exits, mine] = scoped(() =>
      runFunction(start, fn, args, false, self)
    );
    rt.inlined -= 1;
    rt.special = general;
    rt.site = outer;
    if (!direct) {
      applyEffects(st, mine);
      return unknownCall(st, [
        ...(args ?? []),
        ...(self === undefined ? [] : [self]),
      ]);
    }
    const out = merged(exits, false);
    if (out === undefined) {
      st.dead = true;
      return undef;
    }
    const lossy = mine.roams || mine.cells.hasLost();
    if (lossy) recallEntry(st, out.state, mine);
    adopt(st, out.state);
    return out.value;
  };

  return {
    convert,
    exposeDeep,
    inline,
    isolated,
    memberKey,
    merged,
    runCallback,
    runDeferred,
    runFunction,
    unknownCall,
  };
};

export const functionOps = { create };
