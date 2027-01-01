import * as A from "effect/Array";
import * as Str from "effect/String";

import { isPlainRoam } from "../obligation-helpers.ts";
import * as X from "../obligation-syntax.ts";
import {
  type AstNode,
  type Binding,
  type Cell,
  type Effects,
  NO_FIELDS,
  NO_TRAPS,
  recall,
  type State,
  type Val,
} from "../obligation-values.ts";
import * as V from "../obligation-values.ts";
import { type Args, type Runtime, sharedConst, sharedOps } from "./shared.ts";

const { DEFINERS, PROTOTYPE_KEYS } = sharedConst;
const { inherits, isComputed, isIndex } = sharedOps;

const create = (rt: Runtime) => {
  const {
    cellOf,
    charge,
    cloneState,
    forwardedParams,
    fresh,
    index,
    isShaped,
    laden,
    laterMembers,
    lit,
    markShaped,
    nestedWrites,
    shaped,
    touch,
    undef,
    values,
  } = rt;
  const convert: Runtime["convert"] = (...args) => rt.convert(...args);
  const exposeDeep: Runtime["exposeDeep"] = (...args) => rt.exposeDeep(...args);
  const runDeferred: Runtime["runDeferred"] = (...args) =>
    rt.runDeferred(...args);

  const chosen = new Map<string, Val>();
  const newObject = (
    st: State,
    fields: ReadonlyArray<readonly [string, Val]>,
    complete: boolean,
    isArray = false
  ): Val => {
    const v = values.object(isArray);
    st.heap.keep(v, {
      fields: new Map(fields),
      complete,
      escaped: false,
      former: NO_FIELDS,
      wasComplete: false,
      roams: !complete,
      hides: false,
      traps: NO_TRAPS,
      memos: new Map(),
      unsure: new Set(),
      jumbled: false,
    });
    return v;
  };
  const arrayOf = (st: State, items: ReadonlyArray<Val>): Val =>
    newObject(
      st,
      [
        ...A.map(items, (v, i) => [String(i), v] as const),
        ["length", lit(items.length)],
      ],
      true,
      true
    );
  const pick = (
    base: Val,
    kind: "seen" | "lost",
    key: string,
    parts: ReadonlyArray<Val>,
    make: () => Val
  ): Val => {
    const at = `${String(base.id)}:${kind}:${key}:${A.join(
      A.map(parts, (p) => String(values.keyOf(p))),
      ","
    )}`;
    const known = chosen.get(at) ?? make();
    chosen.set(at, known);
    return known;
  };
  const read = (st: State, base: Val, key: string): Val => {
    if (base.tag === "choice") {
      const parts = A.map(base.options, (o) => read(st, o, key));
      const seen = pick(base, "seen", key, parts, () => values.either(parts));
      if (values.isTracked(seen) || !A.some(parts, values.isLost)) return seen;
      const former = A.map(parts, values.restored);
      const was = pick(base, "seen", key, former, () => values.either(former));
      return pick(base, "lost", key, parts, () =>
        fresh(was, A.some(parts, values.isRoaming))
      );
    }
    if (base.tag === "api") {
      if (base.path === "ns") {
        if (X.NAMED_APIS.has(key)) return values.api(key);
      } else if (X.MODULE_ROOTS.has(base.path))
        return key === "default" ? base : values.api(`${base.path}.${key}`);
    }
    if (base.tag === "expect" && key === "not")
      return values.expectation(base.subject, base.node, !base.negated);
    if (key === "length") {
      const known = values.lengthOf(base);
      if (known !== undefined) return known;
    }
    let cell = st.heap.get(base) ?? cellOf(st, base);
    if (DEFINERS.has(key)) markShaped(st, base);
    const hit = cell.fields.get(key) ?? cell.memos.get(key);
    if (hit?.tag === "volatile") {
      const cell = () => cellOf(st, base);
      access(st, base, reachable(cell, hit.bodies));
      return fresh();
    }
    if (hit !== undefined) return hit;
    if (cell.complete && !isComputed(key) && !PROTOTYPE_KEYS.has(key))
      return base.tag === "obj" && inherits(key, base.isArray)
        ? fresh()
        : undef;
    const erased = base.tag === "opaque" ? base.was : undefined;
    let inherited: Val | undefined;
    if (key === "length" && (cell.grown ?? 0) > 0) inherited = undefined;
    else if (erased === undefined || cell.former.has(key))
      inherited = cell.former.get(key);
    else inherited = read(st, values.restored(erased), key);
    cell = cellOf(st, base);
    const remade = isShaped(base, cell, key);
    const was = inherited ?? (remade ? fresh() : undefined);
    if (remade) {
      if (was !== undefined)
        cell.former = new Map([...cell.former, [key, was]]);
      disturb(st, base);
    }
    const kept = !remade && cell.traps.size === 0;
    cell = cellOf(st, base);
    access(st, base, cell.traps);
    const made = fresh(
      was,
      cellOf(st, base).roams &&
        (isIndex(key) || Str.startsWith("@")(key) || index.mayHold(key))
    );
    cell = cellOf(st, base);
    const rivals = A.flatMap([...cell.fields], ([k, v]) =>
      mayAct(v) && v.tag !== "volatile" && (isComputed(key) || isComputed(k))
        ? [v]
        : []
    );
    charge(rivals.length);
    const either =
      rivals.length === 0 ? made : values.either([...rivals, made]);
    if (kept) (rivals.length === 0 ? cell.fields : cell.memos).set(key, either);
    cell.unsure.add(key);
    return either;
  };
  const reachable = (
    current: () => Cell,
    bodies: ReadonlyArray<Val>
  ): ReadonlySet<Val> => {
    const cell = current();
    return new Set([...bodies, ...(cell.complete ? [] : cell.traps)]);
  };
  const disturb = (st: State, base: Val) => {
    if (values.isRoaming(base)) exposeEverything(st);
    invalidate(st, true);
  };
  const observe = (
    st: State,
    v: Val,
    deep: boolean,
    seen = new Set<Val>()
  ): void => {
    if (seen.has(v) || (shaped.size === 0 && !index.hasAccessor(null))) return;
    seen.add(v);
    charge(1);
    if (v.tag === "choice")
      for (const o of v.options) observe(st, o, deep, seen);
    if (v.tag === "choice" || v.tag === "lit") return;
    let cell = cellOf(st, v);
    if (isShaped(v, cell, null)) disturb(st, v);
    cell = cellOf(st, v);
    const inner = [...cell.fields.values()];
    if (cell.hides) exposeEverything(st);
    access(st, v, cell.traps);
    if (deep) for (const x of inner) observe(st, x, deep, seen);
  };
  const access = (st: State, base: Val, bodies: ReadonlySet<Val>) => {
    if (bodies.size === 0) return;
    for (const body of bodies) {
      escape(st, body);
      if (body.tag === "fn" && X.usesReceiver(body.node)) escape(st, base);
    }
    invalidate(st);
  };
  const mayAct = (v: Val | undefined): boolean =>
    v !== undefined &&
    (values.isTracked(v) || v.tag === "volatile" || values.isRoaming(v));
  const hide = (cell: Cell, v: Val | undefined) => {
    if (!mayAct(v)) return;
    cell.hides = true;
    cell.roams = true;
  };
  const dropFields = (cell: Cell, test: (key: string) => boolean): boolean => {
    let dropped = false;
    for (const [k, v] of cell.fields) {
      if (!test(k)) continue;
      hide(cell, v);
      dropped = cell.fields.delete(k);
    }
    return dropped;
  };
  const dropComputed = (cell: Cell) => {
    cell.memos.clear();
    dropFields(cell, isComputed);
  };
  const settle = (cell: Cell, key: string) => {
    if (cell.unsure.delete(key)) cell.jumbled = true;
  };
  const forget = (cell: Cell, key: string | null) => {
    if (key === null || isComputed(key)) {
      dropFields(cell, () => true);
      cell.memos.clear();
      cell.complete = false;
      return;
    }
    if (cell.fields.delete(key)) cell.complete = false;
    if (key === "length" && dropFields(cell, isIndex)) cell.complete = false;
    dropComputed(cell);
  };
  const lose = (cell: Cell, key: string | null) => {
    if (key !== null) hide(cell, cell.fields.get(key));
    forget(cell, key);
    cell.complete = false;
  };
  const resize = (cell: Cell, length: Val, isArray: boolean) => {
    const stored = (v: Val): number | undefined => {
      const size = values.asLength(v);
      const exact = v.tag === "lit" && Object.is(v.value, size);
      return isArray || exact ? size : undefined;
    };
    const size = stored(length);
    const former = values.isLost(length)
      ? stored(values.restored(length))
      : undefined;
    if (isArray) cell.grown = 0;
    if (size === undefined) dropFields(cell, isIndex);
    else
      for (const k of cell.fields.keys())
        if (isIndex(k) && Number(k) >= size) cell.fields.delete(k);
    dropComputed(cell);
    const lost = former === undefined ? undefined : lit(former);
    cell.fields.set("length", size === undefined ? fresh(lost) : lit(size));
    cell.complete &&= size !== undefined;
  };
  const isLocal = (v: Val): boolean =>
    v.tag === "opaque" ? v.roams : v.tag !== "api";
  const expose = (cell: Cell, lost = false, roams = false) => {
    if (lost) recall(cell);
    else if (cell.fields.size > 0) cell.former = NO_FIELDS;
    if (cell.fields.size > 0 || cell.memos.size > 0) {
      if (!cell.escaped) dropFields(cell, () => true);
      cell.memos.clear();
      cell.fields.clear();
    }
    cell.complete = false;
    cell.escaped = true;
    cell.roams ||= roams;
  };
  const exposeIn = (
    st: State,
    v: Val,
    cell: Cell,
    lost: boolean,
    roams: boolean
  ) => {
    if (!V.isBare(cell) || (roams && !cell.roams))
      expose(cellOf(st, v), lost, roams);
  };
  const wander = (st: State, key: string | null) => {
    rt.roamed = true;
    rt.wandered = true;
    st.wandered = true;
    st.heap.markLost(rt.touched);
    st.heap.each((v, seen) => {
      if (!V.holds(seen) && (seen.roams || !isLocal(v))) return;
      const cell = cellOf(st, v);
      recall(cell);
      lose(cell, key);
      cell.roams ||= isLocal(v);
    });
  };
  const exposeEverything = (st: State, lost = true) => {
    rt.roamed = true;
    st.roaming = true;
    if (lost) st.heap.markLost(rt.touched);
    st.heap.each((v, cell) => exposeIn(st, v, cell, lost, isLocal(v)));
  };
  const write = (st: State, base: Val, key: string | null, v: Val): void => {
    if (forwardedParams.size > 0) forwardedParams.delete(base);
    if (base.tag === "choice") {
      escape(st, v);
      for (const o of base.options) {
        const old = key === null ? undefined : st.heap.get(o)?.fields.get(key);
        write(st, o, key, fresh(undefined, mayAct(old)));
        if (key !== null) cellOf(st, o).unsure.add(key);
      }
      return;
    }
    if (mayAct(v)) laden.add(base);
    if (values.isRoaming(base)) wander(st, key);
    let cell = cellOf(st, base);
    touch(base);
    const held = key === null ? undefined : cell.fields.get(key);
    if (held?.tag === "volatile") {
      const cell = () => cellOf(st, base);
      escape(st, v);
      access(st, base, reachable(cell, held.bodies));
      return;
    }
    const known = cell.complete && key !== null && !isComputed(key);
    if (held === undefined && !known && cell.traps.size > 0) {
      escape(st, v);
      access(st, base, cell.traps);
      cell = cellOf(st, base);
      forget(cell, null);
      return;
    }
    if (key === "__proto__") {
      escape(st, v);
      cell = cellOf(st, base);
      recall(cell);
      markShaped(st, base);
      cell.complete = false;
    }
    if (isShaped(base, cell, key)) {
      escape(st, v);
      disturb(st, base);
      cell = cellOf(st, base);
    }
    if (cell.escaped) escape(st, v);
    cell = cellOf(st, base);
    st.heap.each((other, seen) => {
      if (!seen.escaped || !V.holds(seen)) return;
      const c = cellOf(st, other);
      if (other !== base && c.escaped && (cell.escaped || c.roams))
        forget(c, key);
    });
    if (key === "length") {
      if (base.tag === "obj" && !base.isArray) {
        dropComputed(cell);
        cell.fields.set(key, v);
        settle(cell, key);
      } else {
        convert(st, v);
        resize(cellOf(st, base), v, base.tag === "obj");
      }
      cell = cellOf(st, base);
      if (isShaped(base, cell, key)) cell.fields.delete(key);
      return;
    }
    const grows = isIndex(key) && !(base.tag === "obj" && !base.isArray);
    const complete = cell.complete && !(grows && !cell.fields.has(key));
    if (key === null || isComputed(key)) {
      if (base.tag === "obj" && base.isArray && mayAct(v)) convert(st, v);
      cell = cellOf(st, base);
      forget(cell, key);
    } else dropComputed(cell);
    if (key === null) return;
    if (!complete && grows) dropFields(cell, (k) => k === "length");
    cell.fields.set(key, v);
    settle(cell, key);
    if (!Str.startsWith("@")(key)) cell.complete = complete;
    if (!isShaped(base, cell, key)) return;
    recall(cell);
    cell.fields.delete(key);
  };
  const invalidate = (st: State, lost = false) => {
    if (st.roaming && (lost || st.wandered === true || st.coercing === true))
      exposeEverything(st, true);
    st.heap.each((v, c) => {
      if (!c.escaped) return;
      exposeIn(st, v, c, lost, false);
      if (lost) touch(v, true);
    });
    const invalidateBinding = (b: Binding, v: Val) => {
      let nested = nestedWrites.get(b);
      if (nested === undefined) {
        nested = index.writtenInClosure(b);
        nestedWrites.set(b, nested);
      }
      if (!nested) return;
      if (lost) st.vars.set(b, fresh(v, index.mayAlias(b)));
      else st.vars.delete(b);
    };
    st.vars.each(invalidateBinding, index.isWritten);
  };
  const applyEffects = (st: State, effects: Effects) => {
    rt.touched.addAll(effects.cells);
    st.heap.eachMarked(effects.cells, (v, seen, gone) => {
      exposeIn(st, v, seen, gone, isLocal(v));
      if (seen.hides || !laden.has(v)) return;
      const cell = cellOf(st, v);
      cell.hides ||= laden.has(v);
    });
    if (isPlainRoam({ effects, st })) return;
    if (effects.roams) exposeEverything(st);
  };
  const escape = (st: State, v: Val): void => {
    if (forwardedParams.size > 0) forwardedParams.delete(v);
    if (v.tag === "fn") {
      applyEffects(st, runDeferred(st, v));
      return;
    }
    if (v.tag === "wrapped") {
      escape(st, v.body);
      return;
    }
    if (v.tag === "eff") {
      escape(st, v.value);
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
    if (v.tag === "volatile") {
      for (const body of v.bodies) escape(st, body);
      return;
    }
    if (values.isRoaming(v)) exposeEverything(st);
    if (v.tag === "term" || st.heap.get(v) === undefined) return;
    const cell = cellOf(st, v);
    touch(v);
    if (cell.hides && v.tag === "obj") {
      exposeEverything(st);
      return;
    }
    if (cell.escaped && v.tag === "obj") return;
    const inner = [...cell.fields.values()];
    cell.escaped = true;
    expose(cell);
    for (const x of inner) escape(st, x);
  };

  const isInertValue = (
    st: State,
    v: Val,
    proven = new Set<Val>(),
    depth = 0
  ): boolean => {
    if (proven.has(v)) return true;
    charge(1);
    if (v.tag === "opaque" || v.tag === "fn") return false;
    const cell = st.heap.get(v);
    let parts = values.sourcesOf(v);
    if (v.tag === "obj") {
      if (cell === undefined || !cell.complete || shaped.has(v) || depth > 8)
        return false;
      if (cell.fields.has("toString") || cell.fields.has("valueOf"))
        return false;
      parts = v.isArray ? [...cell.fields.values()] : [];
    }
    const inert = A.every(parts, (x) => isInertValue(st, x, proven, depth + 1));
    if (inert) proven.add(v);
    return inert;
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
    out.vars.each((b, v) => {
      if (index.writtenLater(b, fnNode)) out.vars.delete(b);
      if (index.sharedLater(b, fnNode)) exposeDeep(out, v);
    });
    out.heap.each((v, seen) => {
      if (args?.includes(v) === true) return;
      if (seen.escaped) exposeIn(out, v, seen, false, false);
      else if (later.size > 0) {
        const cell = cellOf(out, v);
        for (const key of later) {
          lose(cell, key);
          cell.roams = true;
        }
      }
    });
    return out;
  };
  return {
    access,
    applyEffects,
    arrayOf,
    deferredState,
    escape,
    expose,
    exposeEverything,
    forget,
    hide,
    invalidate,
    isInertValue,
    isLocal,
    mayAct,
    newObject,
    observe,
    read,
    write,
  };
};

export const heapOps = { create };
