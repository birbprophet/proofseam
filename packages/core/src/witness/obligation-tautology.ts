import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { asJsNode } from "./ast-walker.ts";
import { type parseJsSync, parseSourceSync } from "./js-parse.ts";
import {
  applyEffectApi,
  applyImport,
  canTriggerObligation,
  collectExportedFunctions,
  consoleLogRoot,
  convertAction,
  evalYieldValue,
  hasAnyCoercionKey,
  hasCallableCoercionHook,
  hasTapeArgIn,
  isActiveForwardedTape,
  isPlainRoam,
  isRegexOverridePossible,
  joinEffects,
  runBlock,
  runHoist,
  runSwitch,
  spreadChoiceObject,
  tryRegexLiteralExec,
} from "./obligation-helpers.ts";
import * as X from "./obligation-syntax.ts";
import {
  type AstNode,
  type Binding,
  type Cell,
  type ComparisonKind,
  type Effects,
  type FnVal,
  isComparison,
  makeValues,
  type Marks,
  NO_FIELDS,
  NO_TRAPS,
  recall,
  type Scope,
  type State,
  type Val,
} from "./obligation-values.ts";
import * as V from "./obligation-values.ts";

export type ObligationFindingKind =
  | "circular-alias"
  | "constant-obligation"
  | "vacuous-guard"
  | "vacuous-property"
  | "unresolved";
export interface ObligationBudgetExhaustion {
  readonly steps: number;
  readonly workLimit: number;
}
export interface ObligationFinding {
  readonly refusal?: true;
  readonly kind: ObligationFindingKind;
  readonly offset: number;
  readonly budget?: ObligationBudgetExhaustion | undefined;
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
  readonly ways?: ReadonlyArray<ReadonlyArray<Item>>;
}
interface LoopTarget {
  readonly label: string | null;
  readonly continues: Array<State>;
  readonly outer: LoopTarget | null;
  breaks: boolean;
  continued: boolean;
}
interface Env {
  readonly scope: Scope;
  readonly frame: Frame;
  readonly loop?: LoopTarget | undefined;
  readonly label?: string | undefined;
  readonly inFinally?: boolean | undefined;
  readonly inSwitch?: boolean | undefined;
}
type Args = ReadonlyArray<Val> | null;

const TAPES = new Set(["checkTape", "checkTapeProof"]);
const PROPERTIES = new Set(["fc.property", "fc.asyncProperty"]);
const OBLIGATIONS = new Set([...X.EXPLORERS, ...TAPES, ...PROPERTIES]);
const PURE_GLOBALS = new Set(["Boolean", "Number", "String", "BigInt"]);
const GUARDS = new Set(["expect", "fc.pre"]);
const RUNNERS = new Set(["fc.assert", "fc.check"]);
const DEFINERS = new Set(["__defineGetter__", "__defineSetter__"]);
const PROTOTYPE_KEYS = new Set([
  ...DEFINERS,
  "__lookupGetter__",
  "__lookupSetter__",
  "__proto__",
  "constructor",
  "hasOwnProperty",
  "isPrototypeOf",
  "propertyIsEnumerable",
  "toLocaleString",
  "toString",
  "valueOf",
]);
type AssertKind =
  | "truthy"
  | "falsy"
  | "true"
  | "false"
  | "same"
  | "equal"
  | "deep"
  | "differ"
  | "unlike"
  | "undefined";
const ASSERTIONS: ReadonlyMap<string, AssertKind> = new Map([
  ["assert", "truthy"],
  ["assert.ok", "truthy"],
  ["assert.isOk", "truthy"],
  ["assert.isTrue", "true"],
  ["assert.isFalse", "false"],
  ["assert.isNotOk", "falsy"],
  ["assert.notOk", "falsy"],
  ["assert.equal", "equal"],
  ["assert.strictEqual", "same"],
  ["assert.deepEqual", "deep"],
  ["assert.deepStrictEqual", "deep"],
  ["assert.notEqual", "unlike"],
  ["assert.notStrictEqual", "differ"],
  ["assert.isUndefined", "undefined"],
]);
const ARITY: Readonly<Record<AssertKind, number>> = {
  truthy: 1,
  falsy: 1,
  true: 1,
  false: 1,
  undefined: 1,
  same: 2,
  equal: 2,
  deep: 2,
  differ: 2,
  unlike: 2,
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
const MAX_SETUP_TAPE_INLINE = 4;
const MAX_VARIANTS = 64;
const MAX_ELEMENTS = 4096;
const MAX_ROUNDS = 4;
const DEFAULT_WORK_LIMIT = 40_000_000;

class ObligationBudgetError extends S.TaggedError<
  ObligationBudgetError,
  { readonly brand: unique symbol }
>()("ObligationBudgetError", {
  steps: S.Number,
  workLimit: S.Number,
  offset: S.Number,
}) {}

const lookup = (scope: Scope, name: string): Binding | undefined => {
  let cur: Scope | null = scope;
  while (cur !== null) {
    const hit = cur.names.get(name);
    if (hit !== undefined) return hit;
    cur = cur.parent;
  }
  return undefined;
};

const copyCell = (c: Cell): Cell => ({
  ...c,
  fields: new Map(c.fields),
  memos: new Map(c.memos),
  unsure: new Set(c.unsure),
});
const adopt = (st: State, from: State): void => {
  st.vars = from.vars;
  st.heap = from.heap;
  st.dead = from.dead;
  st.roaming = from.roaming;
  st.wandered = from.wandered;
  st.coercing = from.coercing;
};
const isComputed = (key: string | null): boolean =>
  key !== null && Str.startsWith("@")(key);
const MAX_INDEX = 4_294_967_294;
const isIndex = (key: string | null): key is string =>
  key !== null && /^(?:0|[1-9]\d*)$/u.test(key) && Number(key) <= MAX_INDEX;
type Entry = readonly [string, Val];
const byIndex = Order.mapInput(Order.Number, ([k]: Entry) => Number(k));
const ownEntries = (fields: ReadonlyMap<string, Val>): ReadonlyArray<Entry> => {
  const entries: ReadonlyArray<Entry> = [...fields];
  return [
    ...A.sort(
      A.filter(entries, ([k]) => isIndex(k)),
      byIndex
    ),
    ...A.filter(entries, ([k]) => !isIndex(k)),
  ];
};
const inherits = (key: string, isArray: boolean): boolean =>
  PROTOTYPE_KEYS.has(key) || (isArray && !isIndex(key));
const hasSameKeys = (
  all: ReadonlyMap<string, Val>,
  some: ReadonlyMap<string, Val>
): boolean => {
  if (all.size !== some.size) return false;
  const others = some.keys();
  for (const k of all.keys()) if (others.next().value !== k) return false;
  return true;
};
const union = <T extends object>(x: T, y: T, merge: () => T): T =>
  x === y ? x : merge();
const inOrder = (
  all: ReadonlyMap<string, Val>,
  some: ReadonlyMap<string, Val>
): boolean => {
  if (hasSameKeys(all, some)) return true;
  const at = new Map(A.map([...all.keys()], (k, i) => [k, i] as const));
  const places = A.flatMap([...some.keys()], (k) => {
    const place = at.get(k);
    return place === undefined || isIndex(k) ? [] : [place];
  });
  return A.every(places, (x, i) => i === 0 || (places[i - 1] ?? 0) < x);
};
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
  return X.NAMED_APIS.has(name) ? name : null;
};

interface BudgetState {
  hit: ObligationBudgetExhaustion | undefined;
  offset: number;
}

const runProgram = (
  program: AstNode,
  source: string,
  workLimit: number,
  copiesEagerly: boolean,
  budgetState: BudgetState,
  findings: Map<AstNode, ObligationFinding>,
  unresolved: Map<AstNode, ObligationFinding>
): void => {
  const values = makeValues((work) => charge(work));
  const { fresh, lit } = values;
  const undef = lit(undefined);
  const index = X.indexMutations(program);
  const exportedFns = collectExportedFunctions(program);
  const mayCoerce = hasAnyCoercionKey(index);
  const mayHook = hasCallableCoercionHook(index);
  const forwardedParams = new Map<Val, AstNode>();
  let activeExportedFn: AstNode | null = null;
  const globals = new Map<string, Val>();
  const chosen = new Map<string, Val>();
  const operands = new Map<AstNode, readonly [Val, Val]>();
  const shaped = new Set<Val>();
  const laden = new Set<Val>();
  let strange = false;
  const nestedWrites = new Map<Binding, boolean>();
  const laterMembers = new Map<AstNode, ReadonlySet<string | null>>();
  const ran = new Map<string, Effects>();
  const effRan = new Map<string, readonly [Val, Effects]>();
  const generic = new Set<string>();
  const executed = new Set<Val>();
  const specialized = new Set<Val>();
  const stack: Array<AstNode> = [];
  let touched = new V.Marks();
  let roamed = false;
  let wandered = false;
  let active = 0;
  let quiet = 0;
  let inlined = 0;
  let special = false;
  let live = 0;
  let flagged = 0;
  let steps = 0;
  let slots = 0;
  let anyGrown = false;
  let site: AstNode | null = null;

  const charge = (work: number) => {
    steps += work;
    if (steps > workLimit) {
      budgetState.hit = { steps, workLimit };
      budgetState.offset = site === null ? 0 : X.startOf(site);
      throw ObligationBudgetError.make({
        steps,
        workLimit,
        offset: budgetState.offset,
      });
    }
  };
  const cloneState = (st: State): State => {
    charge(1 + st.heap.size);
    st.vars.indexKeys(index.isWritten, charge);
    return V.copyState(st);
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
  const pairKind = (a: unknown, b: unknown, va: Val, vb: Val): ComparisonKind =>
    va.tag === "lit" || vb.tag === "lit" || sameText(X.unwrap(a), X.unwrap(b))
      ? "constant-obligation"
      : "circular-alias";

  const touch = (v: Val, lost = false) => {
    touched.add(v, lost);
  };
  const scoped = <T>(run: () => T): readonly [T, Effects] => {
    const [outer, outerRoam, outerWander] = [touched, roamed, wandered];
    touched = new V.Marks();
    roamed = false;
    wandered = false;
    const out = run();
    const mine: Effects = { cells: touched, roams: roamed, wandered };
    touched = outer;
    touched.addAll(mine.cells);
    roamed ||= outerRoam;
    wandered ||= outerWander;
    return [out, mine];
  };
  const quietly = <T>(run: () => T): T => {
    quiet += 1;
    const out = run();
    quiet -= 1;
    return out;
  };

  const markShaped = (st: State, v: Val) => {
    shaped.add(v);
    strange ||= v.tag !== "obj" || cellOf(st, v).escaped;
  };
  const isShaped = (base: Val, cell: Cell, key: string | null): boolean => {
    if (shaped.has(base)) return true;
    if (base.tag !== "opaque" && base.tag !== "term")
      return strange && cell.escaped;
    if (strange || (base.roams && shaped.size > 0)) return true;
    return index.hasAccessor(isComputed(key) ? null : key);
  };
  const cellOf = (st: State, base: Val): Cell =>
    st.heap.own(base) ??
    st.heap.keep(base, V.emptyCell(values.isRoaming(base)));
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
    roamed = true;
    wandered = true;
    st.wandered = true;
    st.heap.markLost(touched);
    st.heap.each((v, seen) => {
      if (!V.holds(seen) && (seen.roams || !isLocal(v))) return;
      const cell = cellOf(st, v);
      recall(cell);
      lose(cell, key);
      cell.roams ||= isLocal(v);
    });
  };
  const exposeEverything = (st: State, lost = true) => {
    roamed = true;
    st.roaming = true;
    if (lost) st.heap.markLost(touched);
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
    touched.addAll(effects.cells);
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
    slots += 1;
    const b = {
      id: slots,
      name,
      scopeNode: scope.node,
      fnNode: scope.fnNode,
    };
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
    if (!X.isNode(node) || site !== null || special) return;
    const hidden = active > 0 ? X.hasObligation(node) : X.hasContextCall(node);
    if (!hidden) return;
    active += 1;
    record("vacuous-guard", node);
    active -= 1;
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
  const convert = (st: State, ...vals: ReadonlyArray<Val>) => {
    const active = A.filter(vals, (v) => !isInertValue(st, v));
    const savedLive = live;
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
    if (action !== "hook") live = savedLive;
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
          activeExportedFn === node &&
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
  const isolated = <T>(run: () => T, fn?: FnVal): T => {
    const outer = [site, inlined, special] as const;
    site = null;
    inlined = 0;
    special = fn === undefined ? special : specialized.has(fn);
    const out = run();
    [site, inlined, special] = outer;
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
    const key = `${String(fn.id)}:${String(active > 0)}:${String(quiet > 0)}`;
    const hit = ran.get(key);
    if (hit !== undefined) return hit;
    if (stack.includes(fn.node))
      return cannotMutate(st, fn)
        ? NOTHING
        : { cells: marksOf(st), roams: true };
    const [, mine] = scoped(() =>
      isolated(() => {
        const savedFn = activeExportedFn;
        activeExportedFn = exportedFns.has(fn.node) ? fn.node : null;
        const exits = runFunction(deferredState(st, fn.node), fn, null, false);
        activeExportedFn = savedFn;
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
    live += 1;
    const entry = lost ? cloneState(st) : undefined;
    const [, mine] = scoped(() => {
      for (const v of parts) escape(st, v);
      invalidate(st, lost);
    });
    if (entry === undefined) return fresh();
    mine.cells.loseAll();
    touched.addAll(mine.cells);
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
      active,
      args,
      isTapeSpec: (arg) => isTapeSpec(st, arg),
    })
      ? MAX_SETUP_TAPE_INLINE
      : MAX_SETUP_INLINE;
    const limit = active > 0 ? MAX_INLINE : setupLimit;
    if (recursive || inlined >= limit) {
      if (cannotMutate(st, fn)) return fresh(undefined, true);
      if (recursive) exposeEverything(st);
      const given = [...(args ?? []), ...(self === undefined ? [] : [self])];
      return unknownCall(st, recursive ? given : [fn, ...given], true);
    }
    if (active > 0 && quiet === 0) {
      const key = String(fn.id);
      if (!generic.has(key)) {
        generic.add(key);
        const savedLive = live;
        runCallback(st, fn, null, false);
        live = savedLive;
      }
    }
    const outer = site;
    site ??= call;
    const direct = node["generator"] !== true && node["async"] !== true;
    const start = direct ? cloneState(st) : deferredState(st, node);
    const general = special;
    special ||= args === null || args.length > 0 || specialized.has(fn);
    inlined += 1;
    const [exits, mine] = scoped(() =>
      runFunction(start, fn, args, false, self)
    );
    inlined -= 1;
    special = general;
    site = outer;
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
  const outcomes = new Map<AstNode, Val>();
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
  const checkReturn = (argument: unknown) => {
    if (!checkConjuncts(argument, true, true, false))
      checkConjuncts(argument, true, true, false, true);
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
      live += 1;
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
    live += 1;
    if (holds(true)) record("unresolved", call);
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
    if (stack.includes(v.node)) {
      record("unresolved", call);
      return;
    }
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
        ({ value }) =>
          value === undef ||
          (values.truth(value) === true &&
            (!predicate || values.isBoolean(value)))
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
      if (value.tag !== "choice") return spreadItems(st, raw, value);
      const ways = A.map(value.options, (o) => spreadItems(st, raw, o));
      return [{ node: raw, value, open: true, ways }];
    });
  const variantsOf = (
    items: ReadonlyArray<Item>
  ): ReadonlyArray<ReadonlyArray<Item>> => {
    let out: ReadonlyArray<ReadonlyArray<Item>> = [[]];
    for (const item of items) {
      const options = item.ways ?? [];
      const splits =
        options.length > 0 && out.length * options.length <= MAX_VARIANTS;
      const ways = splits ? options : [[item]];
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
        (X.EXPLORERS.has(path) &&
          A.some(values.optionsOf(value), (o) => o.tag === "obj"))
      );
    });
  const runObligation = (
    st: State,
    path: string,
    call: AstNode,
    items: ReadonlyArray<Item>
  ): void => {
    if (
      isActiveForwardedTape({
        isTape: TAPES.has(path),
        itemCount: items.length,
        arg: items[0]?.node,
        activeExportedFn,
        topFn: stack.at(-1),
        forwardedParams,
        outcomes,
      })
    )
      return;
    const stated = X.EXPLORERS.has(path) && literalChecks(call);
    for (const variant of variantsOf(items)) {
      if (A.some(variant, (item) => item.open)) record("unresolved", call);
      const item = PROPERTIES.has(path) ? variant.at(-1) : variant[0];
      const slots =
        item?.open === true ? explicitIn(st, path, variant) : [item];
      for (const slot of slots) {
        const value = slot?.value ?? undef;
        if (TAPES.has(path)) runTape(st, value, call);
        else if (X.EXPLORERS.has(path)) runModel(st, value, call, stated);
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
    const found = A.map(variantsOf(items), (variant) => ({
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
  const reshape = (st: State, before: State, target: Val) => {
    const [cell, old] = [cellOf(st, target), before.heap.get(target)];
    if (old !== undefined) {
      cell.former = new Map([...old.former, ...old.fields]);
      cell.wasComplete = old.complete || old.wasComplete;
    }
    cell.fields.clear();
    cell.complete = false;
    markShaped(st, target);
    cell.roams = isLocal(target);
    touch(target, true);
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
      if (assertion === "deep") for (const v of vals) observe(st, v, true);
      if (assertion === "equal" || assertion === "unlike")
        convert(st, first, second);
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
      else if (dependsOnErased(first)) record("unresolved", call);
      return undef;
    }
    if (X.EFFECT_FUNCTIONS.has(path)) {
      const body = A.findFirst(vals, isCallable);
      unknownCall(st, vals);
      return body._tag === "Some"
        ? values.wrapped(body.value)
        : values.api(path);
    }
    const effectOut = applyEffectApi({
      ctx: {
        active: () => active,
        quiet: () => quiet,
        live: () => live,
        setLive: (next) => {
          live = next;
        },
        inlined: () => inlined,
        setInlined: (next) => {
          inlined = next;
        },
        maxInline: MAX_INLINE,
        stack,
        undef,
        effRan,
        eff: values.eff,
        unknownCall,
        applyEffects,
        deferredState,
        runFunction,
        scoped,
        merged,
      },
      st,
      path,
      vals,
      first,
    });
    if (effectOut !== undefined) return effectOut;
    if (open) return undefined;
    if (PURE_GLOBALS.has(path) || Str.startsWith("Math.")(path))
      convert(st, ...vals);
    if (PURE_GLOBALS.has(path) && vals.length === 1)
      return values.coerce(path, first);
    if (Str.startsWith("Math.")(path) && path !== "Math.random")
      return A.some(vals, (v) => v.tag === "obj" || v.tag === "fn")
        ? fresh()
        : values.term(`call:${path}`, vals);
    if (path === "Object.is" && vals.length === 2) {
      operands.set(call, [first, second]);
      return values.sameValue(first, second);
    }
    if (X.RESHAPERS.has(path)) {
      const targets = values.optionsOf(first);
      const held = A.flatMap(targets, (o) => {
        const cell = cellOf(st, o);
        return o.tag === "obj" && !cell.escaped
          ? [...cell.fields.values()]
          : [o];
      });
      const before = cloneState(st);
      unknownCall(st, [...vals.slice(1), ...held], true);
      for (const o of targets) reshape(st, before, o);
      return Str.startsWith("Reflect.")(path) ? values.success() : first;
    }
    if (path === "Object.freeze") return first;
    if (path === "Object.assign" && first.tag === "obj") {
      for (const from of vals.slice(1)) copyFields(st, env, first, from);
      return first;
    }
    return undefined;
  };
  const copyFields = (st: State, env: Env, into: Val, from: Val) => {
    observe(st, from, false);
    if (from.tag === "lit") {
      const text = typeof from.value === "string" ? from.value : "";
      charge(text.length);
      for (let i = 0; i < text.length; i += 1)
        write(st, into, String(i), lit(Str.slice(i, i + 1)(text)));
      return;
    }
    const { heap } = st;
    const held = heap.get(from);
    if (from.tag !== "obj" || held === undefined) {
      write(st, into, null, fresh(undefined, mayAct(from)));
      hide(cellOf(st, into), from);
      if (into.tag === "obj" && into.isArray) cellOf(st, into).patched = true;
      return;
    }
    let cell = held;
    const refresh = () => {
      cell = heap.get(from) ?? held;
    };
    const entries = A.filter(
      ownEntries(cell.fields),
      ([k]) => !(from.isArray && k === "length")
    );
    const resizes =
      into.tag === "obj" &&
      into.isArray &&
      !from.isArray &&
      !cell.complete &&
      !cell.fields.has("length");
    const target = { roams: false, hides: false };
    if (!cell.complete) {
      write(st, into, null, fresh(undefined, cell.hides));
      target.roams = true;
      refresh();
      target.hides ||= cell.hides;
      const current = cellOf(st, into);
      current.roams = target.roams;
      current.hides ||= target.hides;
      if (into.tag === "obj" && into.isArray) current.patched = true;
    }
    const effects = () => {
      refresh();
      if (!cell.jumbled && cell.complete) return;
      access(st, into, cellOf(st, into).traps);
      access(st, from, cell.traps);
      refresh();
      if (into.tag === "obj" && into.isArray && cell.fields.has("length"))
        convert(st, read(st, from, "length"));
      refresh();
    };
    effects();
    for (const [k] of entries) {
      const v = read(st, from, k);
      if (!cellOf(st, from).unsure.has(k)) {
        write(st, into, k, v);
        continue;
      }
      const skipped = cloneState(st);
      write(st, into, k, v);
      adopt(st, joinStates(st, skipped)[0]);
    }
    effects();
    if (cell.jumbled) cellOf(st, into).jumbled = true;
    if (resizes) write(st, into, null, fresh());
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
      const same = deepSame(st, a, b);
      for (const v of [a, b]) observe(st, v, true);
      if (same) return lit(true);
      if (!deepSame(st, a, b, true)) return undefined;
      unknownCall(st, [a, b]);
      return fresh(lit(true));
    }
    if ((name === "Implies" || name === "implies") && pair[0] && pair[1]) {
      const v = values.logical("or", values.not(pair[0]), pair[1]);
      return values.truth(v) === true && values.isBoolean(v)
        ? lit(true)
        : undefined;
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
  const tentatively = (st: State, n: AstNode, run: () => Val): Val => {
    if (!X.isOptional(n)) return run();
    const skipped = cloneState(st);
    const v = run();
    const [joined, out] = joinStates(st, skipped, v, undef);
    adopt(st, joined);
    return out;
  };
  const evalCallee = (
    st: State,
    env: Env,
    raw: unknown
  ): { readonly base?: Val; readonly key: string; readonly target: Val } => {
    const callee = X.unwrap(raw);
    if (X.isNode(callee) && X.typeOf(callee) === "MemberExpression") {
      const base = evaluate(st, env, callee["object"]);
      const key = memberKey(st, env, callee);
      return { base, key, target: read(st, base, key) };
    }
    const target = evaluate(st, env, callee);
    const named = X.typeOf(callee) === "Identifier";
    return { key: named ? X.textOf(callee, "name") : "", target };
  };
  const isSafeArrayMethod = (st: State, base: Val, key: string): boolean => {
    if (
      base.tag !== "obj" ||
      !base.isArray ||
      shaped.has(base) ||
      strange ||
      index.mayAccessProto ||
      index.hasAccessor(key) ||
      index.hasAccessor("length") ||
      index.mayWriteMember(key) ||
      index.mayHold(key)
    )
      return false;
    const cell = st.heap.get(base);
    const held = cell?.fields.get(key);
    return (
      cell !== undefined &&
      cell.patched !== true &&
      (held === undefined || (held.tag === "opaque" && held.was === undefined))
    );
  };
  const arrayLengthDelta = (
    current: number,
    key: string,
    items: ReadonlyArray<Item>
  ): number => {
    if (key === "push" || key === "unshift") {
      const added = A.filter(items, (item) => !item.open).length;
      return current + added;
    }
    if (key === "pop" || key === "shift") return Math.max(0, current - 1);
    if (key === "splice") {
      const [start, count, ...rest] = items;
      if (start === undefined || start.open) return 0;
      const added =
        count !== undefined && !count.open
          ? A.filter(rest, (item) => !item.open).length
          : 0;
      if (count === undefined || count.open) return 0;
      const raw = count.value;
      if (raw.tag === "lit" && typeof raw.value === "number") {
        if (raw.value === Number.POSITIVE_INFINITY) return added;
        const deleted = Number.isFinite(raw.value)
          ? Math.max(0, Math.trunc(raw.value))
          : 0;
        return Math.max(added, current - deleted + added);
      }
      return added;
    }
    return current;
  };
  const callOpaque = (
    st: State,
    target: Val,
    base: Val | undefined,
    vals: ReadonlyArray<Val>
  ): Val =>
    unknownCall(st, [target, ...(base === undefined ? [] : [base]), ...vals]);
  const evalTagged = (st: State, env: Env, n: AstNode): Val => {
    const { base, target } = evalCallee(st, env, n["tag"]);
    const parts = X.nodesOf(n["quasi"], "expressions");
    const vals = [fresh(), ...A.map(parts, (e) => evaluate(st, env, e))];
    if (st.dead) return undef;
    if (target.tag === "fn") return inline(st, env, target, vals, n, base);
    return callOpaque(st, target, base, vals);
  };
  const evalCall = (st: State, env: Env, call: AstNode): Val => {
    const { base, key, target } = evalCallee(st, env, call["callee"]);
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
      if (matcher === "deep")
        for (const v of [base.subject, ...vals]) observe(st, v, true);
      return undef;
    }
    if (target.tag === "api") {
      const out = applyApi(st, env, target.path, call, items);
      if (out !== undefined) return out;
    }
    if (target.tag === "fn")
      return inline(st, env, target, spread ? null : vals, call, base);
    const named = spread ? undefined : applyNamed(st, key, base, call, vals);
    if (named !== undefined) return named;
    within(() => runWrapper(st, call, items));
    if (key === "exec" || key === "test") {
      const regexOut = tryRegexLiteralExec({
        call,
        key,
        spread,
        mayOverride: isRegexOverridePossible({
          strange,
          shapedSize: shaped.size,
          mayWriteMember: index.mayWriteMember,
          mayAccessProto: index.mayAccessProto,
          mayHold: index.mayHold,
          hasAccessor: index.hasAccessor,
        }),
        onCoerce: () => convert(st, ...vals),
        result: fresh,
      });
      if (regexOut !== undefined) return regexOut;
    }
    if (target.tag === "choice" && A.some(target.options, mayObligate))
      within(() => record("unresolved", call));
    const logRoot = consoleLogRoot({ call, key });
    if (logRoot !== null && lookup(env.scope, logRoot) === undefined) {
      const savedLive = live;
      const out = callOpaque(st, target, base, vals);
      live = savedLive;
      return out;
    }
    if (base !== undefined && base.tag === "obj" && base.isArray) {
      const safe = isSafeArrayMethod(st, base, key);
      if (safe && !spread && (key === "map" || key === "filter")) {
        const cell = st.heap.get(base);
        if (
          cell?.complete === true &&
          cell.fields.get("length") === lit(0) &&
          cell.fields.size < 2 &&
          !cell.hides
        )
          return arrayOf(st, []);
      }
      if (
        key === "push" ||
        key === "unshift" ||
        key === "pop" ||
        key === "shift" ||
        key === "splice"
      ) {
        const cell = cellOf(st, base);
        if (safe) {
          const next = arrayLengthDelta(cell.grown ?? 0, key, items);
          cell.grown = next;
          if (next > 0) anyGrown = true;
        } else if (key === "pop" || key === "shift" || key === "splice")
          cell.grown = 0;
      }
    }
    return callOpaque(st, target, base, vals);
  };

  const evalObject = (
    st: State,
    env: Env,
    node: AstNode,
    start = 0,
    out = newObject(st, [], true)
  ): Val => {
    const props = X.nodesOf(node, "properties");
    for (let i = start; i < props.length; i += 1) {
      const p = props[i];
      if (!X.isNode(p)) continue;
      if (X.typeOf(p) === "SpreadElement") {
        const from = evaluate(st, env, p["argument"]);
        if (from.tag === "choice") {
          const baseCell = cellOf(st, out);
          const branched = spreadChoiceObject({
            st,
            from,
            out,
            maxVariants: MAX_VARIANTS,
            baseFields: [...baseCell.fields],
            baseComplete: baseCell.complete,
            baseClean:
              baseCell.complete &&
              baseCell.unsure.size === 0 &&
              !baseCell.jumbled &&
              baseCell.traps.size === 0 &&
              !baseCell.hides &&
              !baseCell.roams &&
              !baseCell.escaped,
            cloneState,
            newObject,
            copyFields: (s, into, src) => copyFields(s, env, into, src),
            evalRest: (s, copy) => evalObject(s, env, node, i + 1, copy),
            joinStates,
            adopt,
            either: values.either,
          });
          if (branched !== undefined) return branched;
        }
        copyFields(st, env, out, from);
        continue;
      }
      const key = memberKey(st, env, p);
      const v = evaluate(st, env, p["value"]);
      const cell = cellOf(st, out);
      const held = cell.fields.get(key);
      if (held?.tag === "volatile") cell.fields.set(key, undef);
      if (p["kind"] === "get" || p["kind"] === "set") {
        const bodies = held?.tag === "volatile" ? held.bodies : [];
        if (isComputed(key)) forget(cell, key);
        cell.fields.set(key, values.volatile([...bodies, v]));
        cell.traps = new Set([...cell.traps, v]);
      } else write(st, out, key, v);
    }
    return out;
  };
  const evalArray = (st: State, env: Env, node: AstNode): Val => {
    const items = evalItems(st, env, X.nodesOf(node, "elements"));
    return values.either(
      A.map(variantsOf(items), (variant) => {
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

  const havoc = (st: State, node: AstNode, mine: Effects): void => {
    const { names, keys } = index.mutatedWithin(node);
    st.vars.each((b) => {
      if (names.has(b.name)) st.vars.delete(b);
    });
    st.heap.each((v, seen) => {
      if (!seen.escaped || !V.holds(seen)) return;
      const cell = cellOf(st, v);
      for (const key of keys) forget(cell, key);
    });
    applyEffects(st, { ...mine, roams: false });
    st.roaming ||= mine.roams;
    if (X.suspends(node)) invalidate(st);
    st.dead = false;
  };
  const covers = (st: State, all: Effects, some: Effects): boolean => {
    let covered = all.roams || !some.roams;
    st.heap.eachMarked(some.cells, (v, _, gone) => {
      const known = all.cells.get(v);
      covered &&= known === true || known === gone;
    });
    return covered;
  };
  const checkpoint = () => {
    const [found, unsure] = [new Map(findings), new Map(unresolved)];
    const counts = [live, flagged] as const;
    return () => {
      findings.clear();
      unresolved.clear();
      for (const [node, f] of found) findings.set(node, f);
      for (const [node, f] of unsure) unresolved.set(node, f);
      [live, flagged] = counts;
    };
  };
  const collectGrown = (
    backEdges: ReadonlyArray<State>,
    entry: State
  ): Set<Val> => {
    const out = new Set<Val>();
    if (!anyGrown) return out;
    for (const st of backEdges)
      st.heap.each((v, cell) => {
        if ((cell.grown ?? 0) > 0 && entry.heap.get(v) !== undefined)
          out.add(v);
      });
    return out;
  };
  const applyGrown = (st: State, grown: ReadonlySet<Val>): void => {
    for (const v of grown) {
      if (st.heap.get(v) === undefined) continue;
      const cell = cellOf(st, v);
      if ((cell.grown ?? 0) === 0) cell.grown = 1;
    }
  };
  const isDead = (s: State): boolean => s.dead;
  const loopExitKind = (
    s: State,
    bodyEnv: Env,
    update: unknown,
    test: unknown,
    isDoWhile: boolean,
    isQuiet: boolean
  ): "none" | "repeat" | "exit" => {
    if (isDead(s)) return "none";
    const run = (expr: unknown) =>
      isQuiet
        ? quietly(() => evaluate(s, bodyEnv, expr))
        : evaluate(s, bodyEnv, expr);
    if (X.isNode(update)) run(update);
    if (isDead(s)) return "none";
    if (isDoWhile && X.isNode(test)) {
      const truth = values.truth(run(test));
      if (truth === false) return "exit";
    }
    return "repeat";
  };
  const coversGrown = (
    all: ReadonlySet<Val>,
    some: ReadonlySet<Val>
  ): boolean => {
    for (const v of some) if (!all.has(v)) return false;
    return true;
  };
  const speculate = (
    st: State,
    run: (s: State) => {
      readonly backEdges: ReadonlyArray<State>;
      readonly fellThrough: boolean;
      readonly breaks: boolean;
    }
  ) => {
    const draft = cloneState(st);
    const [result, mine] = scoped(() => quietly(() => run(draft)));
    return [mine, collectGrown(result.backEdges, st)] as const;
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
        type === "ForOfStatement" &&
        over.tag === "obj" &&
        over.isArray &&
        cell?.complete === true &&
        cell.fields.size === 1 &&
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
      const continues: Array<State> = [];
      const target: LoopTarget = {
        label: outer.label ?? null,
        continues,
        outer: outer.loop ?? null,
        breaks: false,
        continued: false,
      };
      const bodyEnv: Env = {
        scope: env.scope,
        frame: env.frame,
        label: undefined,
        inFinally: false,
        inSwitch: false,
        loop: target,
      };
      if (isEach && X.typeOf(left) === "VariableDeclaration") {
        for (const name of X.declaredNames([left])) declare(env.scope, name);
        for (const d of X.nodesOf(left, "declarations"))
          if (X.isNode(d)) bindPattern(s, bodyEnv, d["id"], fresh(), "declare");
      } else if (isEach) bindPattern(s, bodyEnv, left, fresh(), "assign");
      if (X.isNode(test) && type !== "DoWhileStatement")
        guardLoss(test, evaluate(s, bodyEnv, test), body, undefined);
      exec(s, bodyEnv, body);
      const backEdges: Array<State> = [];
      const isDoWhile = type === "DoWhileStatement";
      const mainExit = loopExitKind(s, bodyEnv, update, test, isDoWhile, false);
      let fellThrough = mainExit !== "none";
      if (mainExit === "repeat") backEdges.push(s);
      for (const c of continues) {
        const contExit = loopExitKind(
          c,
          bodyEnv,
          update,
          test,
          isDoWhile,
          true
        );
        if (contExit !== "none") fellThrough = true;
        if (contExit === "repeat") backEdges.push(c);
      }
      if (continues.length === 0 && target.continued) fellThrough = true;
      return { backEdges, fellThrough, breaks: target.breaks };
    };
    const guess = cloneState(st);
    havoc(guess, n, NOTHING);
    const exits = env.frame.exits.length;
    let [mine, grown] = speculate(guess, once);
    let lastExit = { fellThrough: true, breaks: false };
    for (let round = 0; ; round += 1) {
      env.frame.exits.length = exits;
      havoc(st, n, mine);
      if (round === MAX_ROUNDS) exposeEverything(st);
      applyGrown(st, grown);
      const undo = checkpoint();
      const [result, next] = scoped(() => once(cloneState(st)));
      lastExit = result;
      const nextGrown = collectGrown(result.backEdges, st);
      if (coversGrown(grown, nextGrown)) {
        if (round === MAX_ROUNDS || covers(st, mine, next)) break;
      } else if (round === MAX_ROUNDS) break;
      undo();
      mine = joinEffects({ a: mine, b: next });
      for (const v of nextGrown) grown.add(v);
    }
    const endless =
      !isEach &&
      (type === "ForStatement" && !X.isNode(test)
        ? true
        : test !== null &&
          test !== undefined &&
          values.truth(quietly(() => evaluate(cloneState(st), env, test))) ===
            true);
    st.dead = endless && X.isNode(body) && !X.breaksOut(body);
    if (
      (type === "DoWhileStatement" || endless) &&
      !lastExit.breaks &&
      (endless || !lastExit.fellThrough)
    )
      st.dead = true;
  };
  const execIf = (st: State, env: Env, n: AstNode): void => {
    const { alternate, consequent, test } = n;
    const outcome = evaluate(st, env, test);
    const known = values.truth(outcome);
    if (known === undefined) guardLoss(test, outcome, consequent, alternate);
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
  const completes = (st: State, env: Env, n: AstNode): boolean => {
    st.dead = false;
    exec(st, env, n);
    return !st.dead;
  };
  const execTry = (st: State, outer: Env, n: AstNode): void => {
    const { block: body, finalizer, handler } = n;
    const { frame } = outer;
    let env: Env = X.leaves(finalizer)
      ? { ...outer, frame: { ...frame, predicate: false } }
      : outer;
    if (X.isNode(finalizer)) env = { ...env, inFinally: true };
    const before = cloneState(st);
    const start = frame.exits.length;
    const savedLive = live;
    const [, mine] = scoped(() => exec(st, env, body));
    if (X.isNode(body)) havoc(before, body, mine);
    if (X.isNode(handler)) {
      live = savedLive;
      const caught = cloneState(before);
      const scope = makeScope(env.scope, handler);
      const inner: Env = { ...env, scope };
      for (const name of X.patternNames(handler["param"])) declare(scope, name);
      bindPattern(caught, inner, handler["param"], fresh(), "declare");
      exec(caught, inner, handler["body"]);
      const [joined] = joinStates(st, caught);
      adopt(st, joined);
    }
    if (!X.isNode(finalizer)) return;
    for (const { state, value } of frame.exits.splice(start)) {
      const s = cloneState(state);
      if (completes(s, outer, finalizer)) frame.exits.push({ state: s, value });
    }
    const finBefore = live;
    const finState = st.dead ? before : st;
    exec(finState, outer, finalizer);
    if (finState.dead && live === finBefore) live = savedLive;
  };
  const execSwitch = (st: State, env: Env, n: AstNode): void => {
    evaluate(st, env, n["discriminant"]);
    const inner: Env = {
      ...env,
      scope: makeScope(env.scope, n),
      inSwitch: true,
    };
    runSwitch({
      st,
      node: n,
      evaluate: (s, expr) => evaluate(s, inner, expr),
      hoist: (statements) => hoist(st, inner, statements),
      cloneState,
      scoped,
      joinStates,
      exec: (s, stmt) => exec(s, inner, stmt),
      havoc,
    });
  };
  const hoist = (
    st: State,
    env: Env,
    statements: ReadonlyArray<unknown>
  ): void =>
    runHoist({
      st,
      statements,
      declareName: (name) => st.vars.delete(declare(env.scope, name)),
      declareFn: (name, s) =>
        st.vars.set(declare(env.scope, name), closure(env, s)),
    });
  const block = (
    st: State,
    env: Env,
    statements: ReadonlyArray<unknown>
  ): void =>
    runBlock({
      st,
      statements,
      hoist: () => hoist(st, env, statements),
      deadBranch,
      exec: (s) => exec(st, env, s),
    });
  const execImport = (st: State, env: Env, n: AstNode): void =>
    applyImport({
      st,
      node: n,
      resolveApi: importedApi,
      bindApi: (local, path) =>
        st.vars.set(
          declare(env.scope, local),
          path === null ? fresh() : values.api(path)
        ),
    });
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
        escape(st, evaluate(st, env, n["argument"]));
        live += 1;
        st.dead = true;
        return;
      case "BreakStatement": {
        const name = X.isNode(n["label"]) ? X.textOf(n["label"], "name") : null;
        let target = env.loop ?? null;
        if (name !== null) {
          while (target !== null && target.label !== name)
            target = target.outer;
          if (target !== null) target.breaks = true;
        } else if (target !== null && env.inSwitch !== true)
          target.breaks = true;
        st.dead = true;
        return;
      }
      case "ContinueStatement": {
        const name = X.isNode(n["label"]) ? X.textOf(n["label"], "name") : null;
        let target = env.loop ?? null;
        while (target !== null && name !== null && target.label !== name)
          target = target.outer;
        if (target !== null) {
          target.continued = true;
          if (anyGrown && env.inFinally !== true)
            target.continues.push(cloneState(st));
        }
        st.dead = true;
        return;
      }
      case "BlockStatement":
      case "TSModuleBlock":
        block(
          st,
          { ...env, scope: makeScope(env.scope, n) },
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
        const bodyType = X.typeOf(n["body"]);
        const labeled =
          X.isNode(n["body"]) &&
          (bodyType === "ForStatement" ||
            bodyType === "ForInStatement" ||
            bodyType === "ForOfStatement" ||
            bodyType === "WhileStatement" ||
            bodyType === "DoWhileStatement")
            ? { ...env, label: X.textOf(n["label"], "name") }
            : env;
        const [, mine] = scoped(() => exec(st, labeled, n["body"]));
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
        if (!X.isClassifiedObligationNode(n))
          unresolved.set(n, { kind: "unresolved", offset: X.startOf(n) });
    }
  };

  const scope = makeScope(null, program);
  const frame = makeFrame(false);
  const env: Env = { scope, frame };
  const st: State = {
    vars: new V.SlotMap((v) => v, copiesEagerly),
    heap: new V.SlotMap(copyCell, copiesEagerly),
    dead: false,
    roaming: false,
  };
  for (const name of X.hoistedVars(program))
    st.vars.set(declare(scope, name), undef);
  block(st, env, X.nodesOf(program, "body"));
  for (const fn of frame.created) if (!executed.has(fn)) runDeferred(st, fn);
};

interface AnalysisInput {
  readonly parsed: ReturnType<typeof parseJsSync>;
  readonly source: string;
  readonly workLimit?: number | undefined;
  readonly copiesEagerly?: boolean | undefined;
}

const analyzeProgram = (
  input: AnalysisInput,
  budgetState: BudgetState,
  findings: Map<AstNode, ObligationFinding>,
  unresolved: Map<AstNode, ObligationFinding>
): ReadonlyArray<ObligationFinding> => {
  const {
    parsed,
    source,
    workLimit = DEFAULT_WORK_LIMIT,
    copiesEagerly = false,
  } = input;
  if (Number.isNaN(workLimit))
    return [{ kind: "unresolved", offset: 0, refusal: true }];
  if (parsed.internalFailure)
    return [{ kind: "unresolved", offset: 0, refusal: true }];
  if (parsed.errors.length > 0) return [{ kind: "unresolved", offset: 0 }];
  const program: AstNode = asJsNode({ ...parsed.program });
  const unhandled = X.findUnhandledObligationNodes(program);
  if (unhandled.length > 0)
    return A.sort(
      A.map(unhandled, (u): ObligationFinding => ({
        kind: "unresolved",
        offset: u.start ?? 0,
      })),
      Order.mapInput(Order.Number, (f: ObligationFinding) => f.offset)
    );
  if (!canTriggerObligation(program)) return [];
  runProgram(
    program,
    source,
    workLimit,
    copiesEagerly,
    budgetState,
    findings,
    unresolved
  );
  return [];
};

const captureFailure = (run: () => void): ReadonlyArray<ObligationFinding> => {
  try {
    run();
    return [];
  } catch {
    return [{ kind: "unresolved", offset: 0 }];
  }
};

export const analyzeObligations = (
  input: AnalysisInput
): ReadonlyArray<ObligationFinding> => {
  const findings = new Map<AstNode, ObligationFinding>();
  const unresolved = new Map<AstNode, ObligationFinding>();
  const budgetState: BudgetState = { hit: undefined, offset: 0 };
  let preflight: ReadonlyArray<ObligationFinding> = [];
  const aborted = captureFailure(() => {
    preflight = analyzeProgram(input, budgetState, findings, unresolved);
  });
  const failures = A.map(aborted, (failure): ObligationFinding =>
    budgetState.hit !== undefined
      ? { ...failure, offset: budgetState.offset, budget: budgetState.hit }
      : { ...failure, refusal: true }
  );
  return A.sort(
    [...preflight, ...failures, ...findings.values(), ...unresolved.values()],
    Order.mapInput(Order.Number, (f: ObligationFinding) => f.offset)
  );
};
export const detectTautologicalObligations = (input: {
  readonly filename: string;
  readonly source: string;
  readonly workLimit?: number | undefined;
  readonly copiesEagerly?: boolean | undefined;
}): ReadonlyArray<ObligationFinding> =>
  analyzeObligations({ ...input, parsed: parseSourceSync(input) });
