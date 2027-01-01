import * as vm from "node:vm";

import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as R from "effect/Record";
import * as Str from "effect/String";

import type { Tape } from "../../tape-replay.fake.ts";
import type * as W from "../obligation-tautology.ts";
import { type Cell, LOOSE_CHECKS, passes } from "./logic-mixed.fake.ts";
import {
  CIRCULAR,
  type Code,
  IMPORTS,
  isCallable,
  isRecord,
  last,
  prop,
  scan,
  sharedOps,
  UNRESOLVED,
  VACUOUS,
} from "./shared.fake.ts";

const { chain } = sharedOps;

const KEYS = ["a", "r", "length", "0", "1", "valueOf", "join", "z"] as const;
const probe = (x: unknown, seen: Set<unknown>): void => {
  if (!isRecord(x) || seen.has(x) || seen.size > 12) return;
  seen.add(x);
  const visit = (y: unknown) => {
    probe(y, seen);
  };
  if (isCallable(x)) {
    if (Str.includes("[native code]")(Function.prototype.toString.call(x)))
      return;
    passes(() => {
      visit(x({}));
    });
  }
  for (const key of R.keys(x))
    passes(() => {
      visit(x[key]);
    });
  passes(() => {
    x["r"] = 99;
  });
  passes(() => {
    Number(x);
  });
};
const LIGHT = {
  deepStrictEqual: (a: unknown, b: unknown) => {
    for (const x of [a, b]) if (isRecord(x)) R.values(x);
  },
  notEqual: (a: unknown, b: unknown) => a === b || Number(a) === Number(b),
};
const falsified = (body: string, trials: number): boolean => {
  const program: unknown = vm.compileFunction(
    `"use strict"; ${body}\nreturn m.r === k || Object.is(m.r, k);`,
    ["target", "other", "f", "assert"]
  );
  if (!isCallable(program)) return false;
  return Arr.some(
    Arr.makeBy(trials, (trial) => trial),
    (trial) => {
      const held: Array<unknown> = [];
      let calls = 0;
      const outside = (x: unknown) => {
        calls += 1;
        const roll = Math.imul(trial * 31 + calls * 17 + 7, 0x9e_37_79_b1);
        const n = (roll >>> 16) % 64;
        if (typeof x !== "number") held.push(x);
        if (typeof x !== "number" || n < 12)
          for (const y of held.slice(-4)) probe(y, new Set());
        if (typeof x === "number" && n < 56) return KEYS[n % KEYS.length];
        return n % 2 === 0 ? undefined : { r: 5 };
      };
      const out = Option.liftThrowable(() => program(7, 9, outside, LIGHT))();
      return Option.isSome(out) && out.value === false;
    }
  );
};
export const claimsEnd = (body: string) => {
  const source = `${IMPORTS}${prop(`${body}\nassert(m.r === k);`)}`;
  const end = Str.split("\n")(source).length - 1;
  const found = Arr.filter(scan(source), ({ line }) => line === end);
  return {
    source,
    claimed: Arr.some(found, ({ code }) => code !== UNRESOLVED),
  };
};
const VALUES = [
  "#v",
  "1",
  "target",
  "#v#k",
  "#v[f(2)]",
  "f(3)",
  "[#e, #v]",
  "{ a: #e, r: #e }",
  "{ [f(1)]: #e, length: #v }",
  "{ get a() { #a return #v; }, b: #e }",
  "{ set a(z) { #a }, r: #e }",
  "{ get [f(1)]() { #a return 1; } }",
  "{ get [f(1)]() { #a return 1; }, set a(z) { #a } }",
  "{ get a() { #a return 1; }, set [f(1)](z) { #a } }",
  "{ ['@@a']: #e, ['@1']: #v }",
  "{ valueOf() { #a return 1; }, b: 0 }",
  "{ ...#v, a: #e }",
  "Object.assign(#v, #e)",
  "Object.assign(#v, `ab`, #e)",
  "{ set 0(z) { #a }, ...String(#e) }",
  "Object.freeze({ a: #v })",
  "Object.assign([], { length: 0, ...'x', 0: #e })",
  "Object.assign([#v], { a: #e, length: 1, ...f(1) })",
  "(f(1) ? #v : #v)",
  "((z) => { #a return z; })(#v)",
] as const;
const STATEMENTS = [
  "#v = #e;",
  "#v = #e;",
  "#v#k = #e;",
  "#v[f(1)] = #e;",
  "{ const y = #v#k; y.r = other; }",
  "{ const y = #v[f(2)]; y.r = other; }",
  "{ const { a: y, ...o } = #v; f(o); y.r = other; }",
  "f(#v);",
  "f(() => { #s });",
  "(() => { #s })();",
  "{ const s = #v + 1; }",
  "delete #v#k;",
  "if (f(1)) { #s }",
  "for (const u of [1, 2]) { #s }",
  "for (const y of [#v, #v]) { y.a = #v; }",
  "try { #s } catch {}",
  "switch (f(1)) { case 1: #s break; default: #a }",
  "try { assert.deepStrictEqual(#v, #e); } catch {}",
  "try { assert.notEqual(#v, 1); } catch {}",
  "#v.length = #e;",
  "#v.push(#v);",
  "#v.a ??= #e;",
  "Object.assign(#v, `${#v.a}`, 'x');",
] as const;
const fill = (t: Tape, template: string, depth: number): string => {
  const [head, ...parts] = Str.split("#")(template);
  const nested = (from: ReadonlyArray<string>, bare: string) =>
    fill(t, depth > 0 ? (t.pick(from) ?? bare) : bare, depth - 1);
  const hole = (kind: string): string => {
    switch (kind) {
      case "v":
        return t.pick(["m", "p", "q", "w"]) ?? "m";
      case "k":
        return t.pick([".r", ".a", ".length", "[0]", "['@@a']"]) ?? ".r";
      case "e":
        return nested(VALUES, "#v");
      case "s":
        return nested(STATEMENTS, "#v.r = other;");
      default:
        return fill(t, t.pick(["", "m.r = other;", "#v.r = other;"]) ?? "", 0);
    }
  };
  return Arr.join(
    [
      head,
      ...Arr.map(parts, (x) => `${hole(Str.slice(0, 1)(x))}${Str.slice(1)(x)}`),
    ],
    ""
  );
};
export const NAMES = [
  "@@x",
  "@@@1",
  "@x",
  "#x",
  "\\\\@@x",
  "x:lost",
  "__proto__",
  "constructor",
  "toString",
  "length",
  ...Arr.makeBy(90, (i) => `@${i}`),
  ...Arr.makeBy(90, (i) => `@@@${i}`),
];
export const READS = [
  "w.x",
  "w[f(1)]",
  "w['@' + '@x']",
  "w['x']",
  "w.length",
] as const;
const IF = "if (f(1) === 'a' || f(1) === 'r')";
export const PRESENCE = [
  `const s = { length: 1 }; ${IF} s[0] = undefined;`,
  `const s = { b: 1 }; ${IF} s.a = undefined;`,
  `const s = { b: 1 }; ${IF} s.a = 5;`,
  `const s = {}; ${IF} s.a = undefined; ${IF} s.a = undefined;`,
  `const s = { a: 5 }; ${IF} delete s.a;`,
  `const s = {}; const c = f(1) === 'a' ? s : {}; c.a = 5;`,
  `const s = { a: 5 }; const c = f(1) === 'a' ? s : { a: 1 }; delete c.a;`,
  `const s0 = { z: 0 }; ${IF} s0.a = undefined; const { z, ...s } = s0;`,
  `const s0 = {}; ${IF} s0.a = undefined; const s = { ...s0 };`,
  `const s = {}; (() => { ${IF} return; s.a = undefined; })();`,
  "const s = { ...f(1) }; const y = s.a;",
  "const s = { a: undefined, 0: undefined };",
];
export const CLONES = [
  "const w = Object.assign({ a: 7, 0: 7 }, s);",
  "const w = Object.assign([7], s);",
  "const w = { a: 7, 0: 7, ...s };",
  "const w = Object.assign({}, s);",
] as const;
export const COPIED = [
  "w.a === undefined",
  "w[0] === undefined",
  "w.a === 7",
  "w.a === 5",
  "w.a === s.a",
  "w[0] === s[0]",
] as const;
export const INHERITED = [
  "toString",
  "valueOf",
  "constructor",
  "hasOwnProperty",
  "__defineGetter__",
  "push",
  "length",
  "z",
] as const;
export const OWNERS = [
  "const s = {};",
  "const s = { b: 1 };",
  "const s = [];",
  "const s = Object.assign([7], {});",
] as const;
export const MAYBE = [
  `${IF} s.# = undefined;`,
  `${IF} { s.b = 2; } else { s.# = undefined; }`,
  `(() => { ${IF} return; s.# = undefined; })();`,
  "const c = f(1) === 'a' ? s : {}; c.# = undefined;",
  `const e = {}; ${IF} e.# = undefined; Object.assign(s, e);`,
];
export const LOOKUPS = [
  "s.#",
  "Object.assign({}, s).#",
  "({ ...s }).#",
] as const;
export const ARRANGED = [
  `const s = {}; ${IF} s.a = 1; s.length = { valueOf() { s.a = 9; return 1; } }; s.a = 3;`,
  "const s = { a: 3, b: 2 };",
  "const s = { b: 2, a: 3 };",
  `const s = {}; ${IF} s.a = 1; s.b = 2; s.a = 3;`,
  `const s = {}; ${IF} s.a = 1; s.b = 2; s.a = 3; ${IF} s.c = 1;`,
  `const s = {}; ${IF} { s.a = 3; s.b = 2; } else { s.b = 2; s.a = 3; }`,
  `const s0 = {}; ${IF} s0.a = 1; s0.b = 2; s0.a = 3; const s = { ...s0 };`,
  `const s0 = {}; ${IF} s0.a = 1; s0.b = 2; s0.a = 3; const { z, ...s } = s0;`,
  `const s = { a: 1, b: 2 }; ${IF} delete s.a; s.a = 3;`,
  `const s = {}; ${IF} s.length = 0; s.a = 3; s.length = { valueOf() { s.a = 9; return 1; } };`,
  "const s = { a: 1, b: 2 }; s.a = 3;",
  "const s = { a: 1, b: 2, a: 3 };",
  "const s = { a: 1, b: 2 }; delete s.a; s.a = 3;",
  "const s = { b: 1, get a() { return 1; }, b: 3 };",
  `const s = {}; ${IF} { s.a = 1; s.b = 2; } else { s.b = 2; s.a = 1; }`,
] as const;
export const OBSERVED = [
  "const w = { a: 0, set b(v) { s.a = 9; } }; Object.assign(w, s); const m = { r: w.a };",
  "const w = { a: 0, set b(v) { delete s.a; } }; Object.assign(w, s); const m = { r: w.a };",
  "const w = { a: 0, set b(v) { w.a = 9; } }; Object.assign(w, s); const m = { r: w.a };",
  "const w = { a: 0, set b(v) { this.a = 9; } }; Object.assign(w, { ...s }); const m = { r: w.a };",
  "const w = Object.assign([], s); const m = { r: w.a };",
  "const w = Object.assign([], s); const m = { r: s.a };",
  "const m = { r: 0 }; const w = { set a(v) { m.r = 1; }, set b(v) { m.r = 2; } }; Object.assign(w, s);",
  "const xs = [0]; const m = { get r() { return xs[0]; } }; const w = { set a(v) { xs[0] = 1; }, set b(v) { xs[0] = 2; } }; Object.assign(w, s);",
  "const m = { r: Object.keys(s)[0] === 'a' ? 1 : 2 };",
  "let q = 0; for (const k in s) q = k === 'a' ? 1 : 2; const m = { r: q };",
] as const;
export const MEMBERS = [
  "length: 0",
  "length: 1",
  "...'xy'",
  "0: 'x'",
  "'01': 'q'",
  "4294967295: 'z'",
  "[f(1)]: 'u'",
  "...f(1)",
] as const;
export const RECEIVERS = [
  "const w = Object.assign([], #);",
  "const c = #; c[0] = 'x'; const w = Object.assign([], c);",
  "const w = Object.assign([], #); w.length = 1;",
  "const w = Object.assign({}, #);",
] as const;
export const FACTS = [
  "w[0] === 'x'",
  "w[0] === undefined",
  "w[1] === 'y'",
  "w.length === 0",
  "w.length === 1",
  "w['01'] === 'q'",
] as const;
export const SOURCES = [
  "{ a: 1, 0: 2 }",
  "'x'",
  "'xy'",
  "''",
  "`${target}`",
  "String(target)",
  "new String('x')",
  "Object('x')",
  "f(1)",
  "(f(1) ? 'x' : '')",
  "['x']",
  "[...'x']",
  "{ ...'x' }",
  "{ ...`${target}` }",
  "5",
] as const;
export const COPIES = [
  "Object.assign(w, #);",
  "Object.assign(w, {}, null, #);",
  "Object.assign(w, #, 'xy');",
  "Object.assign(...[w, #]);",
  "const copy = Object.assign; copy(w, #);",
  "f(() => { Object.assign(w, #); });",
  "for (const i in #) w[i] = 1;",
  "const o = { ...#, z: 1 }; Object.assign(w, o);",
] as const;
export const SETTERS = [
  "const w = { set a(v) { m.r = other; }, set 0(v) { m.r = target; } };",
  "const w = { set 0(v) { m.r = other; } };",
  "const w = { set 1(v) { m.r = other; } };",
  "const w = { get [target]() { return 1; }, set 0(v) { m.r = other; } };",
  "const w = { set [f(1)](v) { m.r = other; } };",
  "const w = {}; Object.defineProperty(w, '0', { set(v) { m.r = other; } });",
  "const w = f(1) ? { set 0(v) { m.r = other; } } : {};",
] as const;
export const TRAPS = [
  "const w = { get [f(1)]() { m.r = other; return 1; }, set a(z) {} };",
  "const w = { set a(z) {}, get [f(1)]() { m.r = other; return 1; } };",
  "const w = { get a() { return 1; }, set [f(1)](z) { m.r = other; } };",
  "const w = { set [f(1)](z) { m.r = other; }, get a() { return 1; } };",
  "const w = { get a() { return 1; } }; Object.defineProperty(w, f(1), { set(z) { m.r = other; } });",
  "const w = { set a(z) {} }; w.__defineGetter__(f(1), () => { m.r = other; return 1; });",
  "class C { set a(z) {} get [f(1)]() { m.r = other; return 1; } } const w = new C();",
  "const w = { get a() { m.r = other; return 1; }, set a(z) { m.r = other; } };",
  "const w = { b: 0, get [f(1)]() { m.r = other; return 1; }, set [f(1)](z) { m.r = other; } };",
  "const w = f(1) ? { get a() { m.r = other; return 1; }, set a(z) { m.r = other; } } : { a: 1 };",
  "const w = {}; Object.defineProperty(w, 'a', { get() { m.r = other; return 1; }, set(z) { m.r = other; } });",
  "class C { get a() { m.r = other; return 1; } set a(z) { m.r = other; } } const w = new C();",
  "const h = { n: { get a() { m.r = other; return 1; }, set a(z) { m.r = other; } } }; h[f(1)] = 0; const w = h.n;",
] as const;
export const LOSSES = [
  "",
  "w[f(1)] = 0;",
  "f(w);",
  "f(() => { w.q = 1; });",
  "if (f(1)) w[f(1)] = 0;",
  "delete w[f(1)];",
] as const;
export const USES = [
  "const x = w.a;",
  "const x = w[f(1)];",
  "const { a } = w;",
  "const { z, ...o } = w;",
  "const o = { ...w };",
  "Object.values(w);",
  "try { assert.deepStrictEqual({ w }, { w: 1 }); } catch {}",
  "try { expect(w).toEqual(1); } catch {}",
  "w.a = 1;",
  "w[f(1)] = 1;",
  "w.a++;",
  "Object.assign(w, { a: 1 });",
  "[w.a] = [1];",
] as const;
export const LATE = {
  literal: "HOOK const m = { r: target };",
  copied: "HOOK const m = Object.assign({}, { r: target });",
  made: "const h = { make: () => ({ r: target }) }; HOOK const m = h.make();",
  assigned: "let m; HOOK m = Object.assign({}, { r: target });",
} as const;
export const coerces = (make: (m: Cell) => unknown): boolean => {
  const m: Cell = { r: 1 };
  LOOSE_CHECKS["assert.equal(a, b);"](make(m), "none");
  return m.r !== 1;
};
interface Surface {
  readonly source: (depth: number) => string;
  readonly codes: ReadonlyArray<Code>;
  readonly filename?: string;
  readonly limits?: ReadonlyArray<
    readonly [number, ReadonlyArray<W.ObligationFindingKind>]
  >;
}
const imported = (body: string) => `import { runs } from "./helper.ts";
runs({ gen: (t) => t.int(0, 9), prop: (x) => { ${body} } });`;
export const SURFACES: ReadonlyArray<Surface> = [
  {
    source: (depth) =>
      `${IMPORTS}const f${depth} = (x) => x;\n${Arr.join(
        Arr.reverse(
          Arr.makeBy(
            depth,
            (i) => `const f${i} = (x) => { f${i + 1}(x); f${i + 1}(x); };`
          )
        ),
        "\n"
      )}\n${prop("f0(target);")}`,
    codes: [VACUOUS],
    limits: [
      [300, ["unresolved"]],
      [2_000_000, ["vacuous-property"]],
    ],
  },
  {
    source: (depth) => `${chain(depth, "1")}const view = <p>{Date.now()}</p>;`,
    codes: ["PROOFSEAM_NONDETERMINISM"],
    filename: "view.js",
  },
  {
    source: (depth) =>
      imported(`${chain(depth, "x")}assert(${last(depth)} === x);`),
    codes: [CIRCULAR],
  },
  {
    source: (depth) =>
      imported(`${chain(depth, "f(x)")}assert(${last(depth)} === x);`),
    codes: [],
  },
  {
    source: () => `import { runs } from "./helper.ts";
const spec = { gen: (t) => 1, prop: (x) => { assert(x === x); } }; runs(spec);`,
    codes: [VACUOUS],
  },
];

export const hostileOps = { falsified, fill };
