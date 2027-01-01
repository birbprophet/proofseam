import * as Arr from "effect/Array";
import * as Str from "effect/String";

import type { JsVal } from "./ast-walker.ts";

export type AstNode = Readonly<Record<string, JsVal>>;
export type Primitive = string | number | bigint | boolean | null | undefined;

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

export const MAX_TEXT = 4096;
const MAX_SHIFT = 256;
const COMPARISONS = new Set(["===", "!==", "==", "!=", "<", "<=", ">", ">="]);
export const BOOLEAN_OPS = new Set([
  "eq",
  "loose",
  "not",
  "<",
  "<=",
  "is",
  "success",
]);
export const SELECTORS = new Set(["and", "or", "??"]);
export const ARITHMETIC = new Set(
  Str.split(" ")("+ - * / % & | ^ << >> >>> **")
);
export const COMMUTATIVE = new Set(["*", "&", "|", "^"]);

export const isComparison = (op: unknown): boolean =>
  typeof op === "string" && COMPARISONS.has(op);

const primitiveKey = (v: Primitive): string => {
  if (typeof v === "number" && Object.is(v, -0)) return "number:-0";
  return `${v === null ? "null" : typeof v}:${String(v)}`;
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

export const obligationValueOps = {
  foldArithmetic,
  foldOrder,
  isBoolean,
  isLost,
  isRoaming,
  primitiveKey,
  truth,
};
