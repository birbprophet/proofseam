import * as Arr from "effect/Array";
import * as Str from "effect/String";

import type { JsVal } from "./ast-walker.ts";

export type AstNode = Readonly<Record<string, JsVal>>;
type Primitive = string | number | bigint | boolean | null | undefined;

export type ComparisonKind = "circular-alias" | "constant-obligation";
export type Val =
  | {
      readonly tag: "lit";
      readonly id: number;
      readonly value: Primitive;
      readonly compared: ComparisonKind | undefined;
    }
  | {
      readonly tag: "opaque";
      readonly id: number;
      readonly was: Val | undefined;
      readonly roams: boolean;
    }
  | {
      readonly tag: "volatile";
      readonly id: number;
      readonly bodies: ReadonlyArray<Val>;
    }
  | { readonly tag: "obj"; readonly id: number; readonly isArray: boolean }
  | { readonly tag: "api"; readonly id: number; readonly path: string }
  | {
      readonly tag: "choice";
      readonly id: number;
      readonly options: ReadonlyArray<Val>;
    }
  | {
      readonly tag: "term";
      readonly id: number;
      readonly op: string;
      readonly lost: boolean;
      readonly boolean: boolean;
      readonly roams: boolean;
      readonly known: boolean | undefined;
      readonly args: ReadonlyArray<Val>;
    }
  | {
      readonly tag: "fn";
      readonly id: number;
      readonly node: AstNode;
      readonly scope: Scope;
    }
  | {
      readonly tag: "wrapped";
      readonly id: number;
      readonly body: Val;
    }
  | {
      readonly tag: "eff";
      readonly id: number;
      readonly value: Val;
    }
  | {
      readonly tag: "expect";
      readonly id: number;
      readonly node: AstNode | undefined;
      readonly subject: Val;
      readonly negated: boolean;
    };
export type FnVal = Extract<Val, { readonly tag: "fn" }>;

export interface Binding {
  readonly id: number;
  readonly name: string;
  readonly scopeNode: AstNode;
  readonly fnNode: AstNode | null;
}
export interface Scope {
  readonly parent: Scope | null;
  readonly names: Map<string, Binding>;
  readonly node: AstNode;
  readonly fnNode: AstNode | null;
}

const CHUNK_BITS = 4;
const CHUNK_SIZE = 16;
interface Slot {
  readonly id: number;
}
interface Chunk<K, V> {
  readonly owner: object;
  readonly keys: Array<K | undefined>;
  readonly vals: Array<V | undefined>;
  live: number;
  mine: number;
  filter?:
    | { readonly matches: (k: K) => boolean; readonly mask: number }
    | undefined;
}
const place = (k: Slot): number => k.id % CHUNK_SIZE;

export class Marks {
  private readonly bits: Map<number, number>;
  constructor(from?: Marks) {
    this.bits = new Map(from?.bits);
  }
  at(chunk: number): number {
    return this.bits.get(chunk) ?? 0;
  }
  put(chunk: number, touched: number, lost: number): void {
    const known = this.at(chunk);
    const bits = known | touched | lost | (lost << CHUNK_SIZE);
    if (bits !== known) this.bits.set(chunk, bits);
  }
  add(k: Slot, lost: boolean): void {
    const bit = 1 << place(k);
    this.put(k.id >> CHUNK_BITS, bit, lost ? bit : 0);
  }
  addAll(from: Marks): void {
    for (const [chunk, bits] of from.bits)
      this.put(chunk, bits & 0xffff, bits >>> CHUNK_SIZE);
  }
  get(k: Slot): boolean | undefined {
    const bits = this.at(k.id >> CHUNK_BITS) >>> place(k);
    return (bits & 1) === 0 ? undefined : ((bits >>> CHUNK_SIZE) & 1) === 1;
  }
  loseAll(): void {
    for (const [chunk, bits] of this.bits)
      this.bits.set(chunk, bits | (bits << CHUNK_SIZE));
  }
  hasLost(): boolean {
    for (const bits of this.bits.values())
      if (bits >>> CHUNK_SIZE !== 0) return true;
    return false;
  }
}

export class SlotMap<K extends Slot, V extends object> {
  size = 0;
  private owner = {};
  private readonly chunks: Map<number, Chunk<K, V>>;
  private readonly copy: (v: V) => V;
  private readonly eager: boolean;
  constructor(copy: (v: V) => V, eager: boolean, from?: SlotMap<K, V>) {
    this.copy = copy;
    this.eager = eager;
    this.chunks = new Map(from?.chunks);
    if (from === undefined) return;
    this.size = from.size;
    from.owner = {};
  }
  fork(): SlotMap<K, V> {
    if (!this.eager) return new SlotMap(this.copy, false, this);
    const out = new SlotMap<K, V>(this.copy, true);
    for (const [index, chunk] of this.chunks) {
      visitSlots(chunk.keys, chunk.vals, chunk.live, (k, v) =>
        out.keep(k, this.copy(v))
      );
      out.owned(index).filter = chunk.filter;
    }
    return out;
  }
  get(k: K): V | undefined {
    return this.chunks.get(k.id >> CHUNK_BITS)?.vals[place(k)];
  }
  set(k: K, v: V): void {
    const at = place(k);
    const chunk = this.owned(k.id >> CHUNK_BITS);
    if (chunk.vals[at] === undefined) this.size += 1;
    chunk.filter = undefined;
    chunk.live |= 1 << at;
    chunk.mine &= ~(1 << at);
    chunk.keys[at] = k;
    chunk.vals[at] = v;
  }
  keep(k: K, v: V): V {
    this.set(k, v);
    this.owned(k.id >> CHUNK_BITS).mine |= 1 << place(k);
    return v;
  }
  own(k: K): V | undefined {
    const shared = this.get(k);
    if (shared === undefined) return undefined;
    const chunk = this.owned(k.id >> CHUNK_BITS);
    return ((chunk.mine >>> place(k)) & 1) === 1
      ? shared
      : this.keep(k, this.copy(shared));
  }
  delete(k: K): void {
    if (this.get(k) === undefined) return;
    const at = place(k);
    const chunk = this.owned(k.id >> CHUNK_BITS);
    this.size -= 1;
    chunk.filter = undefined;
    chunk.live &= ~(1 << at);
    chunk.keys[at] = undefined;
    chunk.vals[at] = undefined;
    if (chunk.live === 0) this.chunks.delete(k.id >> CHUNK_BITS);
  }
  indexKeys(matches: (k: K) => boolean, charge: (work: number) => void): void {
    charge(this.chunks.size);
    for (const chunk of this.chunks.values()) {
      if (chunk.filter?.matches === matches) continue;
      let mask = 0;
      visitSlots(chunk.keys, chunk.vals, chunk.live, (k) => {
        charge(1);
        if (matches(k)) mask |= 1 << place(k);
      });
      chunk.filter = { matches, mask };
    }
  }
  each(visit: (k: K, v: V) => void, candidates?: (k: K) => boolean): void {
    for (const { keys, live, vals, filter } of this.chunks.values()) {
      const mask =
        !this.eager && filter !== undefined && filter.matches === candidates
          ? filter.mask
          : live;
      visitSlots(keys, vals, mask, visit);
    }
  }
  eachMarked(marks: Marks, visit: (k: K, v: V, lost: boolean) => void): void {
    for (const [index, { keys, live, vals }] of this.chunks) {
      const bits = marks.at(index);
      visitSlots(keys, vals, live & bits, (k, v) => {
        visit(k, v, ((bits >>> (place(k) + CHUNK_SIZE)) & 1) === 1);
      });
    }
  }
  eachUnlike(
    other: SlotMap<K, V>,
    visit: (k: K, v: V, w: V | undefined) => void
  ): void {
    for (const [index, chunk] of this.chunks) {
      const rival = other.chunks.get(index);
      if (rival === chunk) continue;
      visitSlots(chunk.keys, chunk.vals, chunk.live, (k, v) => {
        const w = rival?.vals[place(k)];
        if (v !== w) visit(k, v, w);
      });
    }
  }
  markLost(marks: Marks): void {
    for (const [index, { live }] of this.chunks) marks.put(index, live, live);
  }
  private owned(index: number): Chunk<K, V> {
    const held = this.chunks.get(index);
    if (held?.owner === this.owner) return held;
    const chunk: Chunk<K, V> = {
      owner: this.owner,
      keys: held?.keys.slice() ?? Arr.makeBy(CHUNK_SIZE, () => undefined),
      vals: held?.vals.slice() ?? Arr.makeBy(CHUNK_SIZE, () => undefined),
      live: held?.live ?? 0,
      mine: 0,
    };
    this.chunks.set(index, chunk);
    return chunk;
  }
}
const visitSlots = <K, V>(
  keys: ReadonlyArray<K | undefined>,
  vals: ReadonlyArray<V | undefined>,
  mask: number,
  visit: (k: K, v: V) => void
): void => {
  for (let rest = mask; rest !== 0; rest &= rest - 1) {
    const at = 31 - Math.clz32(rest & -rest);
    const [k, v] = [keys[at], vals[at]];
    if (k !== undefined && v !== undefined) visit(k, v);
  }
};

export interface Cell {
  readonly fields: Map<string, Val>;
  complete: boolean;
  escaped: boolean;
  former: ReadonlyMap<string, Val>;
  wasComplete: boolean;
  grown?: number;
  patched?: boolean;
  roams: boolean;
  hides: boolean;
  traps: ReadonlySet<Val>;
  readonly memos: Map<string, Val>;
  readonly unsure: Set<string>;
  jumbled: boolean;
}
export interface Effects {
  readonly cells: Marks;
  readonly roams: boolean;
  readonly wandered?: boolean | undefined;
}
export interface State {
  vars: SlotMap<Binding, Val>;
  heap: SlotMap<Val, Cell>;
  dead: boolean;
  roaming: boolean;
  wandered?: boolean | undefined;
  coercing?: boolean | undefined;
}

export const NO_FIELDS: ReadonlyMap<string, Val> = new Map();
export const NO_TRAPS: ReadonlySet<Val> = new Set();
export const recall = (cell: Cell): void => {
  if (cell.fields.size === 0 && !cell.complete) return;
  cell.wasComplete =
    cell.complete || (cell.wasComplete && cell.fields.size > 0);
  if (cell.fields.size === 0) return;
  cell.former = new Map([...cell.former, ...cell.fields]);
};
export const holds = (c: Cell): boolean =>
  c.complete || c.fields.size > 0 || c.memos.size > 0;
export const isBare = (c: Cell): boolean => c.escaped && !holds(c);
export const copyState = (st: State): State => ({
  ...st,
  vars: st.vars.fork(),
  heap: st.heap.fork(),
});
const MAX_TEXT = 4096;
const MAX_SHIFT = 256;
const COMPARISONS = new Set(["===", "!==", "==", "!=", "<", "<=", ">", ">="]);
const BOOLEAN_OPS = new Set(["eq", "loose", "not", "<", "<=", "is", "success"]);
const SELECTORS = new Set(["and", "or", "??"]);
const ARITHMETIC = new Set(Str.split(" ")("+ - * / % & | ^ << >> >>> **"));
const COMMUTATIVE = new Set(["*", "&", "|", "^"]);

export const isComparison = (op: unknown): boolean =>
  typeof op === "string" && COMPARISONS.has(op);

const primitiveKey = (v: Primitive): string => {
  if (typeof v === "number" && Object.is(v, -0)) return "number:-0";
  return `${v === null ? "null" : typeof v}:${String(v)}`;
};

const looseEqual = (a: Primitive, b: Primitive): boolean => {
  const nullish = (v: Primitive) => v === null || v === undefined;
  if (nullish(a) || nullish(b)) return nullish(a) && nullish(b);
  return a <= b ? a >= b : false;
};
const bigintOp = (op: string, a: bigint, b: bigint): Primitive => {
  switch (op) {
    case "+":
      return a + b;
    case "-":
      return a - b;
    case "*":
      return a * b;
    case "/":
      return b === 0n ? undefined : a / b;
    case "%":
      return b === 0n ? undefined : a % b;
    case "&":
      return a & b;
    case "|":
      return a | b;
    case "^":
      return a ^ b;
    case "<<":
      return b >= 0n && b <= BigInt(MAX_SHIFT) ? a << b : undefined;
    case ">>":
      return b >= 0n && b <= BigInt(MAX_SHIFT) ? a >> b : undefined;
    case "**":
      return b >= 0n && b <= BigInt(MAX_SHIFT) ? a ** b : undefined;
    default:
      return undefined;
  }
};
const numberOp = (op: string, a: number, b: number): Primitive => {
  switch (op) {
    case "+":
      return a + b;
    case "-":
      return a - b;
    case "*":
      return a * b;
    case "/":
      return a / b;
    case "%":
      return a % b;
    case "&":
      return a & b;
    case "|":
      return a | b;
    case "^":
      return a ^ b;
    case "<<":
      return a << b;
    case ">>":
      return a >> b;
    case ">>>":
      return a >>> b;
    case "**":
      return a ** b;
    default:
      return undefined;
  }
};
const foldArithmetic = (op: string, a: Primitive, b: Primitive): Primitive => {
  if (typeof a === "number" && typeof b === "number") return numberOp(op, a, b);
  if (typeof a === "bigint" && typeof b === "bigint") {
    const out = bigintOp(op, a, b);
    return typeof out === "bigint" && out.toString(16).length > MAX_TEXT
      ? undefined
      : out;
  }
  if (op === "+" && typeof a === "string" && typeof b === "string")
    return a.length + b.length <= MAX_TEXT ? a + b : undefined;
  return undefined;
};
const foldOrder = (
  op: "<" | "<=",
  a: Primitive,
  b: Primitive
): boolean | undefined => {
  if (
    (typeof a === "number" || typeof a === "bigint") &&
    (typeof b === "number" || typeof b === "bigint")
  )
    return op === "<" ? a < b : a <= b;
  if (typeof a === "string" && typeof b === "string")
    return op === "<" ? a < b : a <= b;
  return undefined;
};

const isBoolean = (v: Val): boolean =>
  v.tag === "lit"
    ? typeof v.value === "boolean"
    : v.tag === "term" && v.boolean;
const isLost = (v: Val): boolean => {
  if (v.tag === "opaque") return v.was !== undefined;
  if (v.tag === "term") return v.lost;
  return v.tag === "choice" && Arr.some(v.options, isLost);
};
const isRoaming = (v: Val): boolean =>
  (v.tag === "opaque" || v.tag === "term") && v.roams;
const truth = (v: Val): boolean | undefined => {
  if (v.tag === "lit") return Boolean(v.value);
  if (v.tag === "obj" || v.tag === "fn") return true;
  return v.tag === "term" ? v.known : undefined;
};

export const makeValues = (charge: (work: number) => void) => {
  let next = 0;
  const interned = new Map<string, Val>();
  const id = () => {
    next += 1;
    return next;
  };
  const intern = (key: string, make: () => Val): Val => {
    const hit = interned.get(key);
    if (hit !== undefined) return hit;
    const made = make();
    interned.set(key, made);
    return made;
  };
  const lit = (value: Primitive): Val =>
    intern(`lit:${primitiveKey(value)}`, () => ({
      tag: "lit",
      id: id(),
      value,
      compared: undefined,
    }));
  const comparison = (value: boolean, compared: ComparisonKind): Val =>
    intern(`${compared}:${String(value)}`, () => ({
      tag: "lit",
      id: id(),
      value,
      compared,
    }));
  const api = (path: string): Val =>
    intern(`api:${path}`, () => ({ tag: "api", id: id(), path }));
  const plain = (v: Val): Val =>
    v.tag === "lit" && v.compared !== undefined ? lit(v.value) : v;
  const contradicts = (op: "and" | "or", args: ReadonlyArray<Val>): boolean => {
    const seen = new Set(args);
    for (const v of seen) {
      charge(1);
      if (v.tag === "term" && v.op === op) for (const a of v.args) seen.add(a);
    }
    return Arr.some([...seen], (v) => {
      const [inner] = v.tag === "term" && v.op === "not" ? v.args : [];
      return inner !== undefined && seen.has(inner);
    });
  };
  const decide = (
    op: "and" | "or",
    args: ReadonlyArray<Val>
  ): boolean | undefined => {
    const decisive = op === "or";
    if (Arr.some(args, (v) => truth(v) === decisive)) return decisive;
    if (Arr.every(args, (v) => truth(v) === !decisive)) return !decisive;
    return contradicts(op, args) ? decisive : undefined;
  };
  const term = (op: string, operands: ReadonlyArray<Val>): Val => {
    const args = Arr.map(operands, plain);
    return intern(
      `term:${op}:${Arr.join(
        Arr.map(args, (a) => String(a.id)),
        ","
      )}`,
      () => ({
        tag: "term",
        id: id(),
        op,
        args,
        lost: Arr.some(args, isLost),
        boolean:
          BOOLEAN_OPS.has(op) ||
          ((op === "and" || op === "or") && Arr.every(args, isBoolean)),
        roams: SELECTORS.has(op) && Arr.some(args, isRoaming),
        known: op === "and" || op === "or" ? decide(op, args) : undefined,
      })
    );
  };
  const keyOf = (v: Val): number => plain(v).id;
  const ordered = (a: Val, b: Val): readonly [Val, Val] =>
    keyOf(a) < keyOf(b) ? [a, b] : [b, a];
  const success = (): Val => term("success", [fresh()]);
  const fresh = (was?: Val, roams = false): Val => ({
    tag: "opaque",
    id: id(),
    was,
    roams,
  });
  const object = (isArray: boolean): Val => ({ tag: "obj", id: id(), isArray });
  const volatile = (bodies: ReadonlyArray<Val>): Val => ({
    tag: "volatile",
    id: id(),
    bodies,
  });
  const closure = (node: AstNode, scope: Scope): FnVal => ({
    tag: "fn",
    id: id(),
    node,
    scope,
  });
  const wrapped = (body: Val): Val => ({ tag: "wrapped", id: id(), body });
  const eff = (value: Val): Val => ({ tag: "eff", id: id(), value });
  const expectation = (
    subject: Val,
    node: AstNode | undefined,
    negated: boolean
  ): Val => ({ tag: "expect", id: id(), node, subject, negated });

  const not = (v: Val): Val => {
    const known = truth(v);
    if (known !== undefined)
      return v.tag === "lit" && v.compared !== undefined
        ? comparison(!known, v.compared)
        : lit(!known);
    if (v.tag === "term" && v.op === "not") {
      const inner = v.args[0];
      if (inner !== undefined && isBoolean(inner)) return inner;
    }
    return term("not", [v]);
  };
  const logical = (op: "and" | "or", a: Val, b: Val): Val => {
    const known = truth(a);
    if (known !== undefined) return known === (op === "and") ? credit(b, a) : a;
    return a === b ? a : term(op, [a, b]);
  };
  const credit = (v: Val, source: Val): Val =>
    v.tag === "lit" &&
    typeof v.value === "boolean" &&
    v.compared === undefined &&
    source.tag === "lit" &&
    source.compared !== undefined
      ? comparison(v.value, source.compared)
      : v;
  const chosenBy = (test: Val, yes: Val, no: Val): Val | undefined => {
    if (yes.tag !== "lit" || no.tag !== "lit") return undefined;
    if (typeof yes.value !== "boolean" || typeof no.value !== "boolean")
      return undefined;
    if (yes.value === no.value) return yes;
    return yes.value ? not(not(test)) : not(test);
  };
  const optionsOf = (v: Val): ReadonlyArray<Val> =>
    v.tag === "choice" ? v.options : [v];
  const sourcesOf = (v: Val): ReadonlyArray<Val> => {
    if (v.tag === "choice") return v.options;
    return v.tag === "term" && SELECTORS.has(v.op) ? v.args : [];
  };
  const isTracked = (v: Val): boolean =>
    v.tag === "choice" ||
    v.tag === "obj" ||
    v.tag === "fn" ||
    v.tag === "wrapped" ||
    v.tag === "eff" ||
    v.tag === "api";
  const isSame = (a: Val, b: Val): boolean =>
    a === b ||
    (a.tag === "lit" && b.tag === "lit" && Object.is(a.value, b.value));
  const isCompared = (v: Val): boolean => {
    if (v.tag === "lit") return v.compared !== undefined;
    if (v.tag === "opaque") return v.was !== undefined && isCompared(v.was);
    if (v.tag === "choice") return Arr.some(v.options, isCompared);
    return (
      v.tag === "term" &&
      (v.op === "and" ||
        v.op === "or" ||
        (v.op === "not" ? Arr.some(v.args, isCompared) : BOOLEAN_OPS.has(v.op)))
    );
  };
  const either = (vals: ReadonlyArray<Val>): Val => {
    const distinct = new Map<number, Val>();
    for (const v of Arr.flatMap(vals, optionsOf)) {
      charge(1);
      if (!distinct.has(keyOf(v))) distinct.set(keyOf(v), v);
    }
    const options = [...distinct.values()];
    const [only] = options;
    if (only !== undefined && options.length === 1) return only;
    if (Arr.some(options, isTracked))
      return { tag: "choice", id: id(), options };
    const lost = Arr.findFirst(options, isLost);
    const agreed =
      lost._tag === "Some" &&
      Arr.every(options, (o) => isSame(restored(o), restored(lost.value)));
    return fresh(agreed ? lost.value : undefined, Arr.some(options, isRoaming));
  };
  const isIdentity = (v: Val): boolean =>
    v.tag === "obj" || v.tag === "fn" || v.tag === "eff";
  const isMutable = (v: Val): boolean => v.tag === "choice" || isIdentity(v);
  const nullish = (v: Val): boolean | undefined => {
    if (v.tag === "lit") return v.value === null || v.value === undefined;
    return isIdentity(v) || isBoolean(v) ? false : undefined;
  };
  const coalesce = (a: Val, b: Val): Val => {
    const known = nullish(a);
    if (known === true) return b;
    return known === false || isSame(a, b) ? a : term("??", [a, b]);
  };
  const cannotEqual = (a: Val, b: Val): boolean => {
    if (a.tag === "choice" || b.tag === "choice")
      return Arr.every(optionsOf(a), (x) =>
        Arr.every(optionsOf(b), (y) => cannotEqual(x, y))
      );
    if (a.tag === "lit" && b.tag === "lit")
      return a.value !== b.value && !isSame(a, b);
    if (a === b) return false;
    const [x, y] = [isIdentity(a), isIdentity(b)];
    return (
      (x && (y || b.tag === "lit" || isBoolean(b))) ||
      (y && (a.tag === "lit" || isBoolean(a))) ||
      (isBoolean(a) && b.tag === "lit" && !isBoolean(b)) ||
      (isBoolean(b) && a.tag === "lit" && !isBoolean(a))
    );
  };
  const sameValue = (a: Val, b: Val): Val => {
    if (isSame(a, b)) return lit(true);
    if (a.tag === "lit" && b.tag === "lit") return lit(false);
    if (cannotEqual(a, b)) return lit(false);
    if (isBoolean(a) && isBoolean(b)) return equal(a, b);
    return term("is", ordered(a, b));
  };
  const equal = (a: Val, b: Val, strict = true): Val => {
    const matches = (x: Primitive, y: Primitive) =>
      strict ? x === y : looseEqual(x, y);
    if (a.tag === "lit" && b.tag === "lit")
      return lit(matches(a.value, b.value));
    if (a === b) return lit(true);
    if (isIdentity(a) && isIdentity(b)) return lit(false);
    if (strict && cannotEqual(a, b)) return lit(false);
    for (const [known, other] of [
      [a, b],
      [b, a],
    ] as const) {
      if (known.tag !== "lit") continue;
      if (nullish(known) === true && isIdentity(other)) return lit(false);
      if (!isBoolean(other)) continue;
      if (matches(true, known.value)) return other;
      return matches(false, known.value) ? not(other) : lit(false);
    }
    if (!strict && nullish(a) !== true && nullish(b) !== true)
      if (isMutable(a) || isMutable(b)) return success();
    return term(strict ? "eq" : "loose", ordered(a, b));
  };
  const order = (op: "<" | "<=", a: Val, b: Val): Val => {
    if (a.tag === "lit" && b.tag === "lit") {
      const out = foldOrder(op, a.value, b.value);
      if (out !== undefined) return lit(out);
    }
    if (isMutable(a) || isMutable(b)) return success();
    return a === b ? lit(op === "<=") : term(op, [a, b]);
  };
  const binary = (op: string, a: Val, b: Val): Val => {
    switch (op) {
      case "===":
        return equal(a, b);
      case "!==":
        return not(equal(a, b));
      case "==":
        return equal(a, b, false);
      case "!=":
        return not(equal(a, b, false));
      case "<":
      case "<=":
        return order(op, a, b);
      case ">":
        return order("<", b, a);
      case ">=":
        return order("<=", b, a);
      case "in":
      case "instanceof":
        return success();
      default: {
        if (isMutable(a) || isMutable(b)) return fresh();
        if (a.tag === "lit" && b.tag === "lit") {
          const out = foldArithmetic(op, a.value, b.value);
          if (out !== undefined) return lit(out);
        }
        return term(op, COMMUTATIVE.has(op) ? ordered(a, b) : [a, b]);
      }
    }
  };
  const unary = (op: string, v: Val): Val => {
    if (op === "!") return not(v);
    if (op === "void") return lit(undefined);
    if (isMutable(v)) return fresh();
    if (op === "typeof" && isBoolean(v)) return lit("boolean");
    if (v.tag === "lit") {
      const { value } = v;
      if (op === "typeof") return lit(value === null ? "object" : typeof value);
      if (op === "-" && typeof value === "bigint") return lit(-value);
      if (op === "-" && typeof value === "number") return lit(-value);
      if (op === "+" && typeof value === "number") return v;
      if (op === "~" && typeof value === "number") return lit(~value);
      if (op === "~" && typeof value === "bigint") return lit(~value);
    }
    return term(`unary:${op}`, [v]);
  };
  const rebuild = (op: string, args: ReadonlyArray<Val>): Val => {
    const [a, b] = args;
    if (a === undefined) return term(op, args);
    if (op === "not") return not(a);
    if (Str.startsWith("unary:")(op)) return unary(Str.slice(6)(op), a);
    if (b === undefined) return term(op, args);
    if (op === "??") return coalesce(a, b);
    if (op === "eq") return equal(a, b);
    if (op === "is") return sameValue(a, b);
    if (op === "loose") return equal(a, b, false);
    if (op === "and" || op === "or") return logical(op, a, b);
    return op === "<" || op === "<=" || ARITHMETIC.has(op)
      ? binary(op, a, b)
      : term(op, args);
  };
  const former = new Map<Val, Val>();
  const restored = (v: Val): Val => {
    if (!isLost(v) || v.tag === "choice") return v;
    const hit = former.get(v);
    if (hit !== undefined) return hit;
    charge(1);
    let made: Val = v;
    if (v.tag === "term") made = rebuild(v.op, Arr.map(v.args, restored));
    else if (v.tag === "opaque" && v.was !== undefined) made = restored(v.was);
    former.set(v, made);
    return made;
  };
  const template = (
    texts: ReadonlyArray<string>,
    parts: ReadonlyArray<Val>
  ): Val => {
    if (Arr.some(parts, isMutable)) return fresh();
    let text = texts[0] ?? "";
    let folded = true;
    for (const [i, part] of parts.entries()) {
      if (part.tag !== "lit") folded = false;
      else text += String(part.value) + (texts[i + 1] ?? "");
    }
    return folded && text.length <= MAX_TEXT
      ? lit(text)
      : term("template", [...Arr.map(texts, lit), ...parts]);
  };
  const coerce = (name: string, v: Val): Val => {
    if (isMutable(v)) return fresh();
    if (name === "Boolean") {
      const known = truth(v);
      if (known === undefined) return not(not(v));
      return v.tag === "lit" && v.compared !== undefined ? v : lit(known);
    }
    if (v.tag === "lit") {
      const { value } = v;
      if (name === "String") return lit(String(value));
      if (name === "Number") return lit(Number(value));
      if (typeof value === "bigint") return v;
      if (typeof value === "number" && Number.isSafeInteger(value))
        return lit(BigInt(value));
    }
    return term(`call:${name}`, [v]);
  };
  const numeric = (v: Val): Val => {
    if (isMutable(v)) return fresh();
    if (v.tag !== "lit") return term("numeric", [v]);
    return typeof v.value === "bigint" ? v : lit(Number(v.value));
  };
  const asLength = (v: Val): number | undefined => {
    if (v.tag !== "lit" || typeof v.value === "bigint") return undefined;
    const size = Number(v.value);
    return size >>> 0 === size ? size >>> 0 : undefined;
  };
  const lengthOf = (v: Val): Val | undefined =>
    v.tag === "lit" && typeof v.value === "string"
      ? lit(Str.length(v.value))
      : undefined;
  return {
    lit,
    api,
    term,
    fresh,
    object,
    volatile,
    closure,
    wrapped,
    eff,
    expectation,
    either,
    optionsOf,
    sourcesOf,
    isBoolean,
    isTracked,
    keyOf,
    sameValue,
    nullish,
    coalesce,
    success,
    credit,
    chosenBy,
    isSame,
    isCompared,
    comparison,
    isLost,
    isRoaming,
    restored,
    truth,
    not,
    logical,
    equal,
    binary,
    unary,
    template,
    coerce,
    numeric,
    asLength,
    lengthOf,
    watermark: () => next,
  };
};
export const emptyCell = (roams: boolean): Cell => ({
  fields: new Map(),
  complete: false,
  escaped: true,
  former: NO_FIELDS,
  wasComplete: false,
  roams,
  hides: false,
  traps: NO_TRAPS,
  memos: new Map(),
  unsure: new Set(),
  jumbled: false,
});
