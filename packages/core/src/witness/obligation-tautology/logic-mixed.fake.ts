import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";

import type { Tape } from "../../tape-replay.fake.ts";

type Logic =
  | { readonly k: "same" | "differ" }
  | { readonly k: "flag"; readonly value: boolean }
  | { readonly k: "free"; readonly n: number }
  | { readonly k: "not"; readonly a: Logic }
  | {
      readonly k: "and" | "or" | "is" | "eq" | "ne";
      readonly a: Logic;
      readonly b: Logic;
    }
  | {
      readonly k: "pick";
      readonly a: Logic;
      readonly b: Logic;
      readonly c: Logic;
    };
export const FREE = 3;
const genLogic = (t: Tape, depth: number): Logic => {
  const k = t.int(0, depth > 0 ? 10 : 3);
  if (k === 0) return { k: "same" };
  if (k === 1) return { k: "differ" };
  if (k === 2) return { k: "flag", value: t.int(0, 1) === 0 };
  if (k === 3) return { k: "free", n: t.int(0, FREE - 1) };
  const a = genLogic(t, depth - 1);
  if (k === 4) return { k: "not", a };
  const b = genLogic(t, depth - 1);
  if (k === 5) return { k: "pick", a, b, c: genLogic(t, depth - 1) };
  return { k: t.pick(["and", "or", "is", "eq", "ne"] as const) ?? "and", a, b };
};
export const showLogic = (e: Logic): string => {
  switch (e.k) {
    case "same":
      return "(m.r === target)";
    case "differ":
      return "(m.r !== target)";
    case "flag":
      return String(e.value);
    case "free":
      return `(u${e.n} < 1)`;
    case "not":
      return `!${showLogic(e.a)}`;
    case "and":
      return `(${showLogic(e.a)} && ${showLogic(e.b)})`;
    case "or":
      return `(${showLogic(e.a)} || ${showLogic(e.b)})`;
    case "is":
      return `Object.is(${showLogic(e.a)}, ${showLogic(e.b)})`;
    case "eq":
      return `(${showLogic(e.a)} === ${showLogic(e.b)})`;
    case "ne":
      return `(${showLogic(e.a)} !== ${showLogic(e.b)})`;
    case "pick":
      return `(${showLogic(e.a)} ? ${showLogic(e.b)} : ${showLogic(e.c)})`;
  }
};
const truthOf = (e: Logic, row: number): boolean => {
  const at = (x: Logic) => truthOf(x, row);
  switch (e.k) {
    case "same":
      return true;
    case "differ":
      return false;
    case "flag":
      return e.value;
    case "free":
      return ((row >> e.n) & 1) === 1;
    case "not":
      return !at(e.a);
    case "and":
      return at(e.a) && at(e.b);
    case "or":
      return at(e.a) || at(e.b);
    case "is":
    case "eq":
      return at(e.a) === at(e.b);
    case "ne":
      return at(e.a) !== at(e.b);
    case "pick":
      return at(e.a) ? at(e.b) : at(e.c);
  }
};
export const IDENTITIES: ReadonlyArray<(e: string) => string> = [
  (e) => `(${e} && true)`,
  (e) => `(true && ${e})`,
  (e) => `(${e} || false)`,
  (e) => `(false || ${e})`,
  (e) => `(${e} ? true : false)`,
  (e) => `!(${e} ? false : true)`,
  (e) => `!!${e}`,
  (e) => `Boolean(${e})`,
  (e) => `(${e} ?? false)`,
  (e) => `Object.is(${e}, true)`,
  (e) => `(${e} === true)`,
  (e) => `(${e} !== false)`,
];
export const STEADY = [
  "ok ||= false;",
  "ok &&= true;",
  "ok ??= false;",
  "ok ??= true;",
] as const;
export const ERASERS = [
  "const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);",
  'Reflect.defineProperty(m, "extra", { value: 1 });',
  "Object.setPrototypeOf(m, null);",
] as const;
export const DECLARED: ReadonlyMap<string, string> = new Map([
  ["flag", "const flag = true;"],
  ["x", "const x = ext(1);"],
  ["ok", "const ok = m.r === target;"],
]);
export const ORDERS = [
  "flag x ok",
  "ok x flag",
  "x flag ok",
  "x ok flag",
  "flag ok x",
  "ok flag x",
] as const;
const nested = (name: string, width: number) =>
  `${name} = [${Arr.join(Arr.replicate(name, width), ", ")}];`;
export const GROWTH = {
  sum: "x = x + x; y = y + y;",
  product: "x = x * x; y = y * y;",
  text: "x = `${x}${x}`; y = `${y}${y}`;",
  fallback: "x = x ?? y; y = y ?? x;",
  tuple: `${nested("x", 6)} ${nested("y", 6)}`,
} as const;
type Operand = number | boolean | string;
const isFalsy = (a: Operand) => a === false || a === 0 || a === "";
const looselyEqual = (a: Operand, b: Operand) =>
  typeof a === typeof b ? a === b : Number(a) === Number(b);
export const OPERATORS = {
  "===": (a: Operand, b: Operand) => a === b,
  "!==": (a: Operand, b: Operand) => a !== b,
  "*": (a: Operand, b: Operand) => Number(a) * Number(b),
  "&": (a: Operand, b: Operand) => Number(a) & Number(b),
  "|": (a: Operand, b: Operand) => Number(a) | Number(b),
  "^": (a: Operand, b: Operand) => Number(a) ^ Number(b),
  "-": (a: Operand, b: Operand) => Number(a) - Number(b),
  "+": (a: Operand, b: Operand) =>
    typeof a === "string" || typeof b === "string"
      ? `${String(a)}${String(b)}`
      : Number(a) + Number(b),
  "<": (a: Operand, b: Operand) => Number(a) < Number(b),
  "&&": (a: Operand, b: Operand) => (isFalsy(a) ? a : b),
  "||": (a: Operand, b: Operand) => (isFalsy(a) ? b : a),
  "==": (a: Operand, b: Operand) => looselyEqual(a, b),
  "!=": (a: Operand, b: Operand) => !looselyEqual(a, b),
  is: (a: Operand, b: Operand) => Object.is(a, b),
} as const;
export const OPERANDS: ReadonlyArray<Operand> = [
  true,
  false,
  0,
  1,
  2,
  "",
  "a",
  "1",
];
export const commutesInJs = (op: keyof typeof OPERATORS): boolean =>
  Arr.every(OPERANDS, (a) =>
    Arr.every(OPERANDS, (b) =>
      Object.is(OPERATORS[op](a, b), OPERATORS[op](b, a))
    )
  );
type Mixed =
  | { readonly k: "value" | "flag"; readonly n: number }
  | { readonly k: "lit"; readonly value: Operand }
  | { readonly k: "not"; readonly a: Mixed }
  | { readonly k: "and" | "or"; readonly a: Mixed; readonly b: Mixed };
export const FLAGS = ["(w0 < 1)", "(w1 instanceof f)", '("a" in w2)'] as const;
const genMixed = (t: Tape, depth: number, plain: boolean): Mixed => {
  const k = t.int(0, depth > 0 ? 9 : 3);
  if (k === 0 || (k === 1 && !plain))
    return { k: plain ? "flag" : "value", n: t.int(0, 1) };
  if (k <= 2) return { k: "flag", n: t.int(0, FLAGS.length - 1) };
  if (k === 3) return { k: "lit", value: t.int(0, 1) === 0 };
  const a = genMixed(t, depth - 1, plain);
  if (k === 4) return { k: "not", a };
  const b: Mixed =
    t.int(0, 2) === 0
      ? { k: "lit", value: k < 7 }
      : genMixed(t, depth - 1, plain);
  return { k: k < 7 ? "or" : "and", a, b };
};
export const showMixed = (e: Mixed): string => {
  switch (e.k) {
    case "value":
      return `v${e.n}`;
    case "flag":
      return FLAGS[e.n] ?? FLAGS[0];
    case "lit":
      return JSON.stringify(e.value);
    case "not":
      return `!${showMixed(e.a)}`;
    case "and":
      return `(${showMixed(e.a)} && ${showMixed(e.b)})`;
    case "or":
      return `(${showMixed(e.a)} || ${showMixed(e.b)})`;
  }
};
const mixedValue = (
  e: Mixed,
  row: ReadonlyArray<Operand>,
  flags: number
): Operand => {
  const at = (x: Mixed) => mixedValue(x, row, flags);
  switch (e.k) {
    case "value":
      return row[e.n] ?? false;
    case "flag":
      return ((flags >> e.n) & 1) === 1;
    case "lit":
      return e.value;
    case "not":
      return isFalsy(at(e.a));
    case "and":
      return OPERATORS["&&"](at(e.a), at(e.b));
    case "or":
      return OPERATORS["||"](at(e.a), at(e.b));
  }
};
type Form = readonly [
  source: (wanted: boolean) => string,
  holds: (value: Operand, wanted: boolean) => boolean,
];
const same = (value: Operand, wanted: boolean) => value === wanted;
export const STRICT_FORMS: ReadonlyArray<Form> = [
  [(w) => `assert.strictEqual(e, ${w});`, same],
  [(w) => `assert.is${w ? "True" : "False"}(e);`, same],
  [(w) => `assert(e === ${w});`, same],
  [(w) => `assert(e !== ${!w});`, (value, w) => value !== !w],
  [(w) => `expect(e).toBe(${w});`, same],
  [(w) => `expect(e).toEqual(${w});`, same],
];
export const LOOSE_FORMS: ReadonlyArray<Form> = [
  [(w) => `return ${w ? "e" : "e === false"};`, same],
  [(w) => `assert.equal(e, ${w});`, looselyEqual],
  [
    (w) => `assert.notEqual(e, ${Number(w)});`,
    (value, w) => !looselyEqual(value, Number(w)),
  ],
  [
    (w) => `assert.${w ? "isOk" : "isNotOk"}(e);`,
    (value, w) => isFalsy(value) !== w,
  ],
];
export const LENGTHS = [
  "1",
  "2",
  "01",
  "",
  "a",
  true,
  false,
  null,
  0,
  -0,
  1,
  1.5,
  -1,
] as const;
export type Length = (typeof LENGTHS)[number];
interface Holder {
  length?: unknown;
  readonly 1?: number;
}
export const showLength = (v: Length) =>
  Object.is(v, -0) ? "-0" : JSON.stringify(v);
export const HOLDERS: Readonly<
  Record<
    "array" | "record" | "unknown",
    { readonly source: string; readonly make: ReadonlyArray<() => Holder> }
  >
> = {
  array: { source: "[target, 7]", make: [() => [5, 7]] },
  record: { source: "{}", make: [() => ({})] },
  unknown: { source: "f(1)", make: [() => [5, 7], () => ({})] },
};
export type LengthCheck = (holder: Holder, assigned: Length) => boolean;
export const LENGTH_CHECKS = {
  "xs.length === size": (xs, size) => xs.length === size,
  "xs.length === 0": (xs) => xs.length === 0,
  "xs.length === 1": (xs) => xs.length === 1,
  "Object.is(xs.length, -0)": (xs) => Object.is(xs.length, -0),
  "xs[1] === undefined": (xs) => xs[1] === undefined,
} satisfies Record<string, LengthCheck>;
const resized = (
  make: () => Holder,
  size: Length
): Option.Option<Holder> =>
  Option.liftThrowable(() => {
    const holder = make();
    holder.length = size;
    return holder;
  })();
export const PRIMITIVES = [
  true,
  false,
  0,
  -0,
  1,
  "",
  "0",
  "1",
  " 1 ",
  "01",
  "a",
  1n,
  9_007_199_254_740_993n,
  "9007199254740993",
  9_007_199_254_740_992,
  null,
  undefined,
] as const;
type Primitive = (typeof PRIMITIVES)[number];
export const showPrimitive = (v: Primitive): string => {
  if (typeof v === "string") return JSON.stringify(v);
  if (typeof v === "bigint") return `${v}n`;
  return Object.is(v, -0) ? "-0" : String(v);
};
export const passes = (check: () => void): boolean =>
  Option.isSome(Option.liftThrowable(check)());
export const LOOSE_CHECKS = {
  "assert.equal(a, b);": (a: unknown, b: unknown) =>
    passes(() => assert.equal(a, b)),
  "assert.notEqual(a, b);": (a: unknown, b: unknown) =>
    passes(() => assert.notEqual(a, b)),
  "assert(a == b);": (a: unknown, b: unknown) =>
    passes(() => assert.equal(a, b)),
  "assert(a != b);": (a: unknown, b: unknown) =>
    passes(() => assert.notEqual(a, b)),
} as const;
export const STRICT_CHECKS = {
  "assert.strictEqual(a, b);": (a: unknown, b: unknown) =>
    passes(() => assert.strictEqual(a, b)),
  "assert.notStrictEqual(a, b);": (a: unknown, b: unknown) =>
    passes(() => assert.notStrictEqual(a, b)),
} as const;
export interface Cell {
  r: number;
}
const HOOK = "() => { m.r = other; return '1'; }";
const HOOKED = `class C { constructor() { this.valueOf = ${HOOK}; } }`;
const hook = (m: Cell) => () => {
  m.r = 9;
  return "1";
};
export const COERCIBLES = {
  [`const o = { valueOf: ${HOOK} };`]: (m) => ({ valueOf: hook(m) }),
  [`const o = { toString: ${HOOK} };`]: (m) => ({ toString: hook(m) }),
  [`const o = { [Symbol.toPrimitive]: ${HOOK} };`]: (m) => ({
    [Symbol.toPrimitive]: hook(m),
  }),
  [`const o = {}; o[Symbol.toPrimitive] = ${HOOK};`]: (m) => ({
    [Symbol.toPrimitive]: hook(m),
  }),
  [`const o = []; o.join = ${HOOK};`]: (m) =>
    Object.assign([], { join: hook(m) }),
  [`const o = Object.assign([], { join: ${HOOK} });`]: (m) =>
    Object.assign([], { join: hook(m) }),
  [`const o = []; o.toString = ${HOOK};`]: (m) =>
    Object.assign([], { toString: hook(m) }),
  [`const o = []; o.valueOf = ${HOOK};`]: (m) =>
    Object.assign([], { valueOf: hook(m) }),
  [`const o = []; o[Symbol.toPrimitive] = ${HOOK};`]: (m) =>
    Object.assign([], { [Symbol.toPrimitive]: hook(m) }),
  [`const p = []; const o = [[p]]; p.join = ${HOOK};`]: (m) => [
    [Object.assign([], { join: hook(m) })],
  ],
  [`const o = [{ toString: ${HOOK} }];`]: (m) => [{ toString: hook(m) }],
  [`const o = [[{ toString: ${HOOK} }]];`]: (m) => [[{ toString: hook(m) }]],
  [`const o = [{ [Symbol.toPrimitive]: ${HOOK} }];`]: (m) => [
    { [Symbol.toPrimitive]: hook(m) },
  ],
  [`const p = []; p.join = ${HOOK}; const o = f(1) ? p : [];`]: (m) =>
    Object.assign([], { join: hook(m) }),
  [`const o = () => 1; o.toString = ${HOOK};`]: (m) =>
    Object.assign(() => 1, { toString: hook(m) }),
  [`const o = () => 1; o.valueOf = ${HOOK};`]: (m) =>
    Object.assign(() => 1, { valueOf: hook(m) }),
  [`const o = () => 1; o[Symbol.toPrimitive] = ${HOOK};`]: (m) =>
    Object.assign(() => 1, { [Symbol.toPrimitive]: hook(m) }),
  [`const p = () => 1; p.toString = ${HOOK}; const o = [p];`]: (m) => [
    Object.assign(() => 1, { toString: hook(m) }),
  ],
  [`${HOOKED} const o = new C();`]: (m) => ({ valueOf: hook(m) }),
  [`${HOOKED} const c = new C(); const o = c ?? 1;`]: (m) => ({
    valueOf: hook(m),
  }),
  [`const o = { [Symbol.toPrimitive]: ${HOOK}, label: 0 };`]: (m) => ({
    [Symbol.toPrimitive]: hook(m),
  }),
  [`const o = { label: 0, [Symbol.toPrimitive]: ${HOOK} };`]: (m) => ({
    [Symbol.toPrimitive]: hook(m),
  }),
  [`const o = { [Symbol.toPrimitive]: ${HOOK} }; o.label = 0;`]: (m) => ({
    [Symbol.toPrimitive]: hook(m),
  }),
  [`const o = { [Symbol.toPrimitive]: ${HOOK} }; o[0] = 0;`]: (m) => ({
    [Symbol.toPrimitive]: hook(m),
  }),
  [`const o = []; o[Symbol.toPrimitive] = ${HOOK}; o.push(1);`]: (m) =>
    Object.assign([1], { [Symbol.toPrimitive]: hook(m) }),
  [`const o = { [f(1)]: ${HOOK}, label: 0 };`]: (m) => ({ valueOf: hook(m) }),
  [`const o = { valueOf: ${HOOK} }; o[f(1)] = 0;`]: (m) => ({
    valueOf: hook(m),
  }),
  [`const p = { [Symbol.toPrimitive]: ${HOOK}, label: 0 }; const o = { ...p };`]:
    (m) => ({ [Symbol.toPrimitive]: hook(m) }),
  [`const o = { [Symbol.toPrimitive]: ${HOOK} }; if (f(1)) o.label = 0;`]: (
    m
  ) => ({ [Symbol.toPrimitive]: hook(m) }),
  [`const o = { valueOf: ${HOOK}, label: 0 }; f(() => { o.label = 1; });`]: (
    m
  ) => ({ valueOf: hook(m) }),
  [`const o = {}; for (const q of f(1)) o.valueOf = ${HOOK};`]: (m) => ({
    valueOf: hook(m),
  }),
  [`const o = {}; f(() => { o.valueOf = ${HOOK}; });`]: (m) => ({
    valueOf: hook(m),
  }),
  [`const o = { valueOf: ${HOOK} }; const c = f(1) ? o : {}; c.valueOf = 0;`]: (
    m
  ) => ({ valueOf: hook(m) }),
  [`const o = () => 1; if (f(1)) o.valueOf = ${HOOK};`]: (m) =>
    Object.assign(() => 1, { valueOf: hook(m) }),
  [`const o = { join: ${HOOK} };`]: (m) => ({ join: hook(m) }),
  "const o = [1, [2], null];": () => [1, [2], null],
  "const o = [f(1) < 1 || f(2) < 1];": () => [true],
  "const o = { v: 1 };": () => ({ v: 1 }),
  "const o = () => 1;": () => () => 1,
} satisfies Readonly<Record<string, (m: Cell) => unknown>>;

export const logicOps = { genLogic, genMixed, mixedValue, resized, truthOf };
