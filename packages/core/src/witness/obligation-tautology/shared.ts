import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import type { parseJsSync } from "../js-parse.ts";
import * as X from "../obligation-syntax.ts";
import type {
  AstNode,
  Binding,
  Cell,
  ComparisonKind,
  Effects,
  FnVal,
  makeValues,
  Marks,
  Scope,
  State,
  Val,
} from "../obligation-values.ts";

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

export interface Exit {
  readonly value: Val;
  readonly state: State;
}
interface Frame {
  readonly exits: Array<Exit>;
  readonly created: Array<FnVal>;
  readonly predicate: boolean;
}
export interface Item {
  readonly node: unknown;
  readonly value: Val;
  readonly open: boolean;
  readonly ways?: ReadonlyArray<ReadonlyArray<Item>>;
}
export interface LoopTarget {
  readonly label: string | null;
  readonly continues: Array<State>;
  readonly outer: LoopTarget | null;
  breaks: boolean;
  continued: boolean;
}
export interface Env {
  readonly scope: Scope;
  readonly frame: Frame;
  readonly loop?: LoopTarget | undefined;
  readonly label?: string | undefined;
  readonly inFinally?: boolean | undefined;
  readonly inSwitch?: boolean | undefined;
}
export type Args = ReadonlyArray<Val> | null;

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
export type AssertKind =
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
const MAX_EVAL_DEPTH = 1_024;
const MAX_INLINE = 6;
const MAX_SETUP_INLINE = 1;
const MAX_SETUP_TAPE_INLINE = 4;
const MAX_VARIANTS = 64;
const MAX_ELEMENTS = 4096;
const MAX_ROUNDS = 4;
const DEFAULT_WORK_LIMIT = 40_000_000;

export class ObligationBudgetError extends S.TaggedError<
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

export interface BudgetState {
  hit: ObligationBudgetExhaustion | undefined;
  offset: number;
}

export interface AnalysisInput {
  readonly parsed: ReturnType<typeof parseJsSync>;
  readonly source: string;
  readonly workLimit?: number | undefined;
  readonly copiesEagerly?: boolean | undefined;
}

export interface Runtime {
  readonly values: ReturnType<typeof makeValues>;
  readonly fresh: ReturnType<typeof makeValues>["fresh"];
  readonly lit: ReturnType<typeof makeValues>["lit"];
  readonly undef: Val;
  readonly source: string;
  readonly findings: Map<AstNode, ObligationFinding>;
  readonly unresolved: Map<AstNode, ObligationFinding>;
  readonly copiesEagerly: boolean;
  readonly index: ReturnType<typeof X.indexMutations>;
  readonly exportedFns: ReadonlySet<AstNode>;
  readonly mayCoerce: boolean;
  readonly mayHook: boolean;
  readonly forwardedParams: Map<Val, AstNode>;
  readonly globals: Map<string, Val>;
  readonly operands: Map<AstNode, readonly [Val, Val]>;
  readonly outcomes: Map<AstNode, Val>;
  readonly shaped: Set<Val>;
  readonly laden: Set<Val>;
  readonly nestedWrites: Map<Binding, boolean>;
  readonly laterMembers: Map<AstNode, ReadonlySet<string | null>>;
  readonly ran: Map<string, Effects>;
  readonly generic: Set<string>;
  readonly executed: Set<Val>;
  readonly specialized: Set<Val>;
  readonly stack: Array<AstNode>;
  activeExportedFn: AstNode | null;
  strange: boolean;
  touched: Marks;
  roamed: boolean;
  wandered: boolean;
  active: number;
  quiet: number;
  inlined: number;
  evalDepth: number;
  special: boolean;
  live: number;
  flagged: number;
  slots: number;
  anyGrown: boolean;
  site: AstNode | null;
  readonly charge: (work: number) => void;
  readonly cloneState: (st: State) => State;
  readonly record: (kind: ObligationFindingKind, node: AstNode) => void;
  readonly touch: (v: Val, lost?: boolean) => void;
  readonly scoped: <T>(run: () => T) => readonly [T, Effects];
  readonly quietly: <T>(run: () => T) => T;
  readonly markShaped: (st: State, v: Val) => void;
  readonly isShaped: (base: Val, cell: Cell, key: string | null) => boolean;
  readonly cellOf: (st: State, base: Val) => Cell;
  readonly closure: (env: Env, node: AstNode) => FnVal;
  readonly checkReturn: (argument: unknown) => void;
  readonly runPredicate: (
    st: State,
    v: Val,
    args: Args,
    predicate: boolean,
    call: AstNode
  ) => void;
  readonly within: (run: () => void) => void;
  readonly applyApi: (
    st: State,
    env: Env,
    path: string,
    call: AstNode,
    items: ReadonlyArray<Item>
  ) => Val | undefined;
  newObject: (
    st: State,
    fields: ReadonlyArray<readonly [string, Val]>,
    complete: boolean,
    isArray?: boolean
  ) => Val;
  arrayOf: (st: State, items: ReadonlyArray<Val>) => Val;
  read: (st: State, base: Val, key: string) => Val;
  observe: (st: State, v: Val, deep: boolean, seen?: Set<Val>) => void;
  access: (st: State, base: Val, bodies: ReadonlySet<Val>) => void;
  hide: (cell: Cell, v: Val | undefined) => void;
  forget: (cell: Cell, key: string | null) => void;
  isLocal: (v: Val) => boolean;
  expose: (cell: Cell, lost?: boolean, roams?: boolean) => void;
  exposeEverything: (st: State, lost?: boolean) => void;
  write: (st: State, base: Val, key: string | null, v: Val) => void;
  invalidate: (st: State, lost?: boolean) => void;
  applyEffects: (st: State, effects: Effects) => void;
  escape: (st: State, v: Val) => void;
  mayAct: (v: Val | undefined) => boolean;
  isInertValue: (
    st: State,
    v: Val,
    proven?: Set<Val>,
    depth?: number
  ) => boolean;
  deferredState: (st: State, fnNode: AstNode, args?: Args) => State;
  joinStates: (
    a: State,
    b: State,
    va?: Val,
    vb?: Val,
    deep?: boolean
  ) => readonly [State, Val];
  makeScope: (parent: Scope | null, node: AstNode) => Scope;
  declare: (scope: Scope, name: string) => Binding;
  readVar: (st: State, b: Binding) => Val;
  globalVal: (name: string) => Val;
  branch: (st: State, left: (s: State) => Val, right: (s: State) => Val) => Val;
  deadBranch: (node: unknown) => void;
  dependsOnErased: (v: Val) => boolean;
  guardLoss: (
    test: unknown,
    v: Val,
    consequent: unknown,
    alternate: unknown
  ) => void;
  placeOf: (
    st: State,
    env: Env,
    pattern: unknown
  ) => (s: State, v: Val) => void;
  bindPattern: (
    st: State,
    env: Env,
    pattern: unknown,
    v: Val,
    how: "declare" | "assign"
  ) => void;
  convert: (st: State, ...vals: ReadonlyArray<Val>) => void;
  memberKey: (st: State, env: Env, member: AstNode) => string;
  runFunction: (
    st: State,
    fn: FnVal,
    args: Args,
    predicate: boolean,
    self?: Val
  ) => ReadonlyArray<Exit>;
  merged: (exits: ReadonlyArray<Exit>, deep: boolean) => Exit | undefined;
  exposeDeep: (st: State, v: Val, above?: Set<Val>) => void;
  isolated: <T>(run: () => T, fn?: FnVal) => T;
  runDeferred: (st: State, fn: FnVal) => Effects;
  runCallback: (
    st: State,
    fn: FnVal,
    args: Args,
    predicate: boolean
  ) => ReadonlyArray<Exit>;
  unknownCall: (st: State, parts: ReadonlyArray<Val>, lost?: boolean) => Val;
  inline: (
    st: State,
    env: Env,
    fn: FnVal,
    args: Args,
    call: AstNode,
    self?: Val
  ) => Val;
  deepSame: (
    st: State,
    left: Val,
    right: Val,
    hopeful?: boolean,
    proven?: Set<string>,
    depth?: number
  ) => boolean;
  comparedBy: (n: AstNode) => ComparisonKind;
  checkConjuncts: (
    condition: unknown,
    wanted: boolean,
    strict: boolean,
    bareLiteral: boolean,
    hopeful?: boolean
  ) => boolean;
  judge: (
    st: State,
    kind: AssertKind,
    call: AstNode,
    nodes: ReadonlyArray<unknown>,
    vals: ReadonlyArray<Val>,
    negated: boolean
  ) => void;
  runTape: (st: State, spec: Val, call: AstNode) => void;
  runModel: (st: State, arg: Val, call: AstNode, stated: boolean) => void;
  literalChecks: (call: AstNode) => boolean;
  cellFields: (st: State, v: Val) => ReadonlyMap<string, Val>;
  elementsOf: (st: State, v: Val) => ReadonlyArray<Val> | undefined;
  evalItems: (
    st: State,
    env: Env,
    items: ReadonlyArray<unknown>
  ) => ReadonlyArray<Item>;
  variantsOf: (
    items: ReadonlyArray<Item>
  ) => ReadonlyArray<ReadonlyArray<Item>>;
  isStated: (items: ReadonlyArray<Item>, count: number) => boolean;
  isCallable: (v: Val) => boolean;
  runObligation: (
    st: State,
    path: string,
    call: AstNode,
    items: ReadonlyArray<Item>
  ) => void;
  runWrapper: (st: State, call: AstNode, items: ReadonlyArray<Item>) => void;
  reshape: (st: State, before: State, target: Val) => void;
  copyFields: (st: State, env: Env, into: Val, from: Val) => void;
  applyNamed: (
    st: State,
    name: string,
    base: Val | undefined,
    call: AstNode,
    vals: ReadonlyArray<Val>
  ) => Val | undefined;
  callOpaque: (
    st: State,
    target: Val,
    base: Val | undefined,
    vals: ReadonlyArray<Val>
  ) => Val;
  isTapeSpec: (st: State, spec: Val) => boolean;
  tentatively: (st: State, n: AstNode, run: () => Val) => Val;
  evalTagged: (st: State, env: Env, n: AstNode) => Val;
  evalCall: (st: State, env: Env, call: AstNode) => Val;
  evalObject: (
    st: State,
    env: Env,
    node: AstNode,
    start?: number,
    out?: Val
  ) => Val;
  evalArray: (st: State, env: Env, node: AstNode) => Val;
  evalClass: (st: State, env: Env, node: AstNode) => void;
  evaluate: (st: State, env: Env, expression: unknown) => Val;
  havoc: (st: State, node: AstNode, mine: Effects) => void;
  hoist: (st: State, env: Env, statements: ReadonlyArray<unknown>) => void;
  block: (st: State, env: Env, statements: ReadonlyArray<unknown>) => void;
  exec: (st: State, env: Env, raw: unknown) => void;
}

export const sharedConst = {
  ARITY,
  ASSERTIONS,
  DEFAULT_WORK_LIMIT,
  DEFINERS,
  GUARDS,
  MATCHERS,
  MAX_ELEMENTS,
  MAX_EVAL_DEPTH,
  MAX_INLINE,
  MAX_ROUNDS,
  MAX_SETUP_INLINE,
  MAX_SETUP_TAPE_INLINE,
  MAX_VARIANTS,
  OBLIGATIONS,
  PROPERTIES,
  PROTOTYPE_KEYS,
  PURE_GLOBALS,
  RUNNERS,
  TAPES,
};

export const sharedOps = {
  adopt,
  copyCell,
  hasSameKeys,
  importedApi,
  inherits,
  inOrder,
  isComputed,
  isIndex,
  lookup,
  makeFrame,
  ownEntries,
  union,
};
