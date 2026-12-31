import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import * as vm from "node:vm";

import { assert } from "@effect/vitest";
import { checkTape, exploreModel } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { partitionControls } from "../split-suite.fake.ts";
import { checkTapeRuns, type Tape } from "../tape-replay.fake.ts";
import { jsChildEntries, type JsNode } from "./ast-walker.ts";
import { collectDiagnostics, runAnalyze } from "./dx.ts";
import { parseSourceSync } from "./js-parse.ts";
import { controls } from "./obligation-controls.fake.ts";
import * as W from "./obligation-tautology.ts";

const it = partitionControls(R.values(controls).flat());

const IMPORTS = `import { Verify, checkTape } from "@milkenjoyer/formal/mbt";
import * as fc from "fast-check";
import { assert, expect } from "@effect/vitest";
import * as Effect from "effect/Effect";
`;
const MARK = "§";
const OPEN_MARK = "¶";
const MANY_BRANCHES = Arr.join(
  Arr.makeBy(8, (i) => `...(f(${i}) ? [fc.integer()] : [fc.nat()])`),
  ", "
);
type Code = C.ProofseamDiagnosticCode;
const CIRCULAR = "PROOFSEAM_CIRCULAR_OBLIGATION";
const VACUOUS = "PROOFSEAM_VACUOUS_OBLIGATION";
const UNRESOLVED = "PROOFSEAM_UNRESOLVED_OBLIGATION";

const prop = (body: string) =>
  `fc.assert(fc.property(fc.integer(), fc.integer(), (target, other) => {\n${body}\n}));`;
const tape = (gen: string, body: string) =>
  `checkTape({ gen: (t) => { ${gen} }, prop: (${body} });`;
const chain = (depth: number, from: string) =>
  Arr.join(
    Arr.makeBy(
      depth,
      (i) => `const c${i} = ${i === 0 ? from : `c${i - 1}`};\n`
    ),
    ""
  );
const last = (depth: number) => `c${depth - 1}`;
const model = (o: {
  readonly init: string;
  readonly step: string;
  readonly check: string;
}) => `const picked = pick();
Verify.model({ spec: {
  init: () => (${o.init}),
  clone: (dst, src) => { dst.installed = src.installed; dst.target = src.target; },
  actions: (state, out) => { out.push(1); },
  step: (state, action, out) => { ${o.step} return true; },
  key: (state) => String(state.target),
  properties: [{ name: "installed", check: (state) => ${o.check} }],
} });`;

type Case = (depth: number) => string;
const POSITIVE: ReadonlyArray<readonly [Code, Case]> = [
  [
    VACUOUS,
    () =>
      prop(`const s = { a: 3, b: 2 }; const w = { a: 0, set b(v) { s.a = 9; } };
Object.assign(w, s); §assert(w.a === 3);`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const s = {}; if (f(1)) s.a = 1; s.a = 5;
const w = Object.assign({ a: 7 }, s); §assert(w.a === 5);`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const s = {}; if (f(1)) s.length = 1; s.length = 5;
const w = Object.assign({ length: 7 }, s); §assert(w.length === 5);`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const w = { get a() { return 1; }, a: 5 };
§assert(w.a === 5);`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const xs = [7]; xs["01"] = 1; xs.length = 0;
§assert(xs["01"] === 1);`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const xs = [7]; xs[4294967295] = 1; xs.length = 0;
§assert(xs[4294967295] === 1);`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const w = Object.assign([], { 2: "b", 0: "a", length: 1 });
§assert(w[0] === "a");`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const w = Object.assign([], { ...f(1), length: 2 });
§assert(w.length === 2);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target };
const w = { set 5(v) { m.r = other; } }; Object.assign(w, "xy", "", 5, null);
§assert(m.r === target);`),
  ],
  [
    VACUOUS,
    () => prop(`const w = Object.assign({}, "xy"); §assert(w[1] === "y");`),
  ],
  [
    VACUOUS,
    () => prop("const w = { a: 1 }; w[0] = 1; §assert(w.b === undefined);"),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target };
const w = { get a() { return 1; }, get b() { m.r = other; return 1; } };
const x = w.a; §assert(m.r === target);`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const xs = [{ a: 1 }, { a: 2 }]; const at = f(1);
§assert(xs[at] === xs[at]);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const go = () => go;
f(go); §assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const w = { a: m }; w[f(1)] = 0;
§assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const w = { a: {} }; f(w); f(w);
§assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const o = [() => { m.r = other; }]; o.length = 0; f(o);
§assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const o = { v: () => { m.r = other; } }; delete o.v; f(o);
§assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const o = { v: () => { m.r = other; } }; o.v = 1; f(o);
§assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const o = { [f(1)]: 0, label: 0 }; f(o); const s = o + 1;
§assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const w = {}; f(() => { w.a = 1; }); f(w);
§assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const o = () => 0; o.valueOf = () => { m.r = other; return 1; };
const m = Object.assign({}, { r: target });
assert.equal(o, 1);\n§assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const w = { get: () => m };
f2(() => { w.get().r = other; }); §assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const o = f(m) < 1; const k = m.r;
const s = o + 1; §assert(m.r === k);`),
  ],
  [VACUOUS, () => prop("const o = { v: target }; §assert(o != null);")],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const w = { get a() { m.r = other; return 1; }, b: 1 };
const x = w.b; w.c = 2; §assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const w = { length: 2 }; w[0] = 1;
§assert(m.r === target);`),
  ],
  [
    VACUOUS,
    () => prop("const w = { length: 2 }; w[0] = 1; §assert(w.length === 2);"),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const xs = [{ a: 1 }]; const y = xs[f(1)];
xs[0] = 1; f(xs); §assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const xs = [{ a: 1 }, { a: 2 }];
xs[f(1)].a = 3; f(xs[f(2)]); §assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const w = { n: 0 }; const go = () => { w.n = 1; return go; };
f(go); §assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const w = {}; for (const u of f(1)) w.n = u;
§assert(m.r === target);`),
  ],
  [VACUOUS, () => prop("§assert.equal(1 || target, true);")],
  [
    VACUOUS,
    () =>
      prop(
        "const p = f(1) < 1; assert.equal(p && §(target === target), true);"
      ),
  ],
  [VACUOUS, () => prop("assert.isTrue(§(target || true) && f(1) === other);")],
  [VACUOUS, () => prop("assert.isTrue(f(1) && §(other === other));")],
  [VACUOUS, () => prop("assert.isTrue(!§(target && false));")],
  [
    VACUOUS,
    () =>
      prop("const p = f(1) < 1; assert.isTrue(§Implies(other, p || true));"),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; let t = { r: 0 }; const z = f2(5);
const g = () => { (t || z).r = other; }; t = m; run(g);
§assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; let t = { r: 0 }; const z = f2(5);
const g = () => { const q = t ?? z; q.r = other; }; t = m; run(g);
§assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; let t = { r: 0 }; const z = f2(5);
const g = () => { (t || z).r++; }; t = m; run(g);
§assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; let t = { r: 0 }; const z = f2(5);
const g = () => { delete (t || z).r; }; t = m; run(g);
§assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; let t = { r: 0 }; const z = f2(5);
const g = () => { f2(t ?? 1); }; t = m; run(g);
§assert(m.r === target);`),
  ],
  [VACUOUS, () => prop("const p = f2(1) < 1;\n§assert(!(p && 1 > 2));")],
  [
    VACUOUS,
    (d) =>
      prop(`const p = f2(0) < 1; let a = p;
${steps(d * 20, "a = a && f2(1) < 1;")}\n§assert(!(a && !p));`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; Reflect.defineProperty(m, "extra", { value: 1 });
let ok = m.r === target; ok ||= false; §assert(ok);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const flag = true; const x = f2(1); const m = { r: target };
const ok = m.r === target;\n§assert(Object.is(x, ok) === Object.is(x, flag));`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; let a = m.r === target; let b = true;
const x = f2(1); if (f2(2)) { a = x; b = x; } §assert(a === b);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const p = { v: m.r === target };
const o = f2(2) ? p : { v: f2(1) }; const k = o.v; p.v = true; §assert(o.v === k);`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const m = { r: target }; const p = { v: m.r === target };
const o = f2(2) ? p : { v: true };\n§assert(o.v === true);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target };
const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const v = m.r === target ? 1 : 2; §assert(v === 1);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; let ok = true; ok ||= (m.r = other);
§assert(m.r === target);`),
  ],
  [
    VACUOUS,
    () => prop("const a = {}; const b = {};\n§assert(!Object.is(a, b));"),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; assert(f2(target) === 1);
const ok = m.r === target ? true : false; return §ok;`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; assert(f2(target) === 1);
let ok = false; ok ||= m.r === target; return §ok;`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; assert(f2(target) === 1);
let ok = m.r === target; ok &&= true; return §ok;`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; assert(f2(target) === 1);
const ok = m.r === target && true; return §ok;`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const m = { r: target }; const s = Reflect.defineProperty(m, 'x', { value: 1 });
§assert(s !== m);`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const m = { r: target }; const s = Reflect.setPrototypeOf(m, null);
§assert(s !== m);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const s = Object.defineProperty(m, 'x', { value: 1 });
§assert(s === m);`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const m = { r: target }; const s = Reflect.setPrototypeOf(m, null);
§assert(typeof s === "boolean");`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const a = {}; const b = {}; const s = Reflect.setPrototypeOf(a, null);
§assert(s !== (f2(1) ? a : b));`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; Reflect.defineProperty(m, 'x', { value: 1 });
§assert(Object.is(m.r, target));`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const m = { r: target }; const ok = m.r === target;
§assert(Object.is(ok, true));`),
  ],
  [VACUOUS, () => prop(`§assert(Object.is(NaN, NaN));`)],
  [VACUOUS, () => prop(`§assert(!Object.is(0, -0));`)],
  [
    VACUOUS,
    () =>
      prop(`const x = f2(1);
§assert(Object.is(x, 0) === Object.is(x, 0));`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const ok = m.r === target; const s = f2(1);
§assert(s + ok === s + true);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { p: target }; f(() => { Object.defineProperty(m, "p", { get: () => f(9) }); });
const kept = m.p; §assert(kept === m.p);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = f(3); if (f(1)) Object.defineProperty(m, "p", { get: () => f(9) });
const kept = m.p; §assert(kept === m.p);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const a = f(3); const b = f(4); Object.defineProperty(a, "p", { get: () => f(9) });
const kept = b.p; §assert(kept === b.p);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`let b = f(3); const h = () => { b = f(4); Object.defineProperty(b, "p", { get: () => f(9) }); };
h(); const kept = b.p; §assert(kept === b.p);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`class K { get p() { return f(9); } } const k = new K();
const kept = k.p; §assert(kept === k.p);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const k = new Proxy({}, { get: () => f(9) });
const kept = k.p; §assert(kept === k.p);`),
  ],
  [
    UNRESOLVED,
    () =>
      "const t = pick(); const spec = { assert: t === t };\n§Verify.model(spec);",
  ],
  [
    UNRESOLVED,
    () =>
      prop(`let a = { p: target }; let b = { p: other }; a = b;
if (f(1)) {
  const h = () => {
    try {} finally { b = a; Object.defineProperty(b, "x", { value: f(2) }); }
  };
  h();
}
const kept = b.p; §assert(kept === b.p);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; assert(f2(target) === 1);
const ok = m.r === target; const bad = !ok; return !§bad;`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const n = { r: target }; const m = { n };
Object.defineProperty(m, "x", { value: 1 }); f2(m); §assert(n.r === target);`),
  ],
  [
    UNRESOLVED,
    () => `const p = [(x) => x > 0]; let c = { valueOf() { p.length = 0; return 0; } };
c++; p.length = 1;
§fc.property(fc.integer(), ...p);`,
  ],
  [
    UNRESOLVED,
    () => `const p = [(x) => x > 0]; const xs = [{ toString() { p.length = 0; return '1'; } }];
--xs[0]; p.length = 1;
§fc.property(fc.integer(), ...p);`,
  ],
  [VACUOUS, () => prop(`let v = '5'; v++; §assert(v === 6);`)],
  [
    VACUOUS,
    () =>
      prop(`let i = 0; const o = { tag() {} }; (i++, o).tag\`hello\`;
§assert(i === 1);`),
  ],
  [
    VACUOUS,
    () =>
      prop(`let i = 0; const o = { a() {} }; o[(i++, 'a')]\`hello\`;
§assert(i === 1);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(
        `const t = (s, v) => v; const k = t\`a\${target}\`; §assert(k === target);`
      ),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const ok = m.r === target; return §ok;`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const bad = m.r !== target; return !§bad;`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const ok = m.r === target; return §ok && f2(target) === 1;`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const ok = m.r === target; return §ok || f2(target) === 1;`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const a = m.r === target; const b = a; return §b;`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const o = { ok: m.r === target }; return §o.ok;`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const ok = Boolean(m.r === target); return §ok;`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const ok = m.r === target; if (§!ok) throw new TypeError("drift");`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const ok = m.r === target; if (§ok) return; assert(f2(target) === 1);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const ok = m.r === target; return §ok ? true : f2(1);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const ok = f2(1) ? m.r === target : m.r === target; return §ok;`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const ok = m.r === target; §fc.pre(ok); assert(f2(target) === 1);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const bad = m.r !== target; §fc.pre(bad); assert(f2(target) === 1);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);
const ok = m.r === target; §expect(ok).toBe(true);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; assert(f2(target) === 1);
const ok = m.r === target; return §ok;`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const m = { r: target }; const bad = m.r !== target;
§fc.pre(bad); assert(f2(target) === 1);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; Object.defineProperty(m, 'extra', { value: 1 });
§assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; Object.setPrototypeOf(m, null);
§assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; Object.defineProperties(m, { extra: { value: 1 } });
§assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; Reflect.defineProperty(m, 'extra', { value: 1 });
§assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; Reflect.setPrototypeOf(m, null);
§assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; Object.defineProperty(m, 'extra', { value: 1 }); f2(1);
§assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; Object.defineProperty(f2(1) ? m : {}, 'extra', { value: 1 });
§assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = f2(1); Object.defineProperty(m, 'x', { value: 1 });
const k = m.r; §assert(k === m.r);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const n = { r: target }; const m = {};
Object.defineProperty(m, 'g', { get: () => { n.r = other; } });
n.r = target; const k = m.g; §assert(n.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const n = { q: 1 }; Object.defineProperty(n, 'extra', { value: 1 });
§assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const xs = []; run(() => { xs.push(1); });
xs.concat([2]); §assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const z = ext.flag; run(() => { ext.count = 1; });
run(ext.count); §assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const o = { k: 1 };
const s = \`\${[o, 2]}\` + o; §assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`let t = { r: 0 }; const g = () => { t.r = other; }; run(g);
const m = { r: target }; t = m; run(1);\n§assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () => `const p = [(x) => x > 0]; let q = p; q.length = (q = [], 0); p.length = 1;
§fc.property(fc.integer(), ...p);`,
  ],
  [
    UNRESOLVED,
    () => `const p = [(x) => x > 0]; let q = p; q.length -= (q = [], 1); p.length = 1;
§fc.property(fc.integer(), ...p);`,
  ],
  [
    UNRESOLVED,
    () => `const p = [(x) => x > 0]; let k = 'length'; p[k] = (k = 'other', 0); p.length = 1;
§fc.property(fc.integer(), ...p);`,
  ],
  [
    UNRESOLVED,
    () => `const p = [(x) => x > 0]; let q = p; [q.length = (q = [], 0)] = []; p.length = 1;
§fc.property(fc.integer(), ...p);`,
  ],
  [
    UNRESOLVED,
    () => `const p = [(x) => x > 0]; let q = p; ({ a: q.length = (q = [], 0) } = {}); p.length = 1;
§fc.property(fc.integer(), ...p);`,
  ],
  [
    UNRESOLVED,
    () => `const p = [(x) => x > 0]; let q = p; q.length &&= (q = [], 0); p.length = 1;
§fc.property(fc.integer(), ...p);`,
  ],
  [
    UNRESOLVED,
    () => `const p = [(x) => x > 0]; const keys = []; keys.flag = true;
for (const k in keys) p.length = 0; p.length = 1;
§fc.property(fc.integer(), ...p);`,
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) f(n - 1); };
f(1); §assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const a = (n) => { if (n > 0) b(n - 1); }; const b = (n) => { a(n); };
a(1); §assert(m.r === target);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } };
f(1); m.r = target; §assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } };
f(1); §assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { ext(m); f(n - 1); } };
f(1); §assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } };
f(1); §assert.deepStrictEqual(m, { r: target });`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } };
f(1); if (§m.r !== target) throw new TypeError("drift");`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } };
f(1); return §m.r === target;`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`let v = target; const f = (n) => { if (n > 0) { v = other; f(n - 1); } };
f(1); §assert(v === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n === 0) { m.r = other; return; } run(f);
assert(m.r === target); };
§f(target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target };
const a = () => { run(b); }; const b = () => { run(a); m.r = other; };
run(a); §assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const n = { r: target };
const a = () => { m.r = other; run(a); n.r = other; }; run(a);
§assert(n.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; const f = (n) => { if (n > 0) { f(n - 1);
assert(m.r === target); } m.r = other; };
§f(target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = {}; Object.defineProperty(m, 'r', { get: () => other });
m.r = target; §assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      prop(`const m = { r: target }; let t = { r: 0 }; const g = () => { t.r = other; };
t = m; run(g); §assert(m.r === target);`),
  ],
  [
    VACUOUS,
    () =>
      prop(`const m = { r: 0 }; const o = [m, { r: 5 }]; let i = 0; o[i++].r++;
§assert(i === 1);`),
  ],
  [
    CIRCULAR,
    () =>
      prop(`const m = { r: target }; const f = () => { try { return 1; } finally { log(1); } };
f(); §assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    (d) =>
      prop(`const m = { r: target }; const f0 = () => { m.r = other; };
${Arr.join(
  Arr.makeBy(d + 13, (i) => `const f${i + 1} = () => { f${i}(); };`),
  "\n"
)}
f${d + 13}(); §assert(m.r === target);`),
  ],
  [
    UNRESOLVED,
    () =>
      "const p = [(x) => x > 0]; p.length = 0; p.length = 1;\n§fc.property(fc.integer(), ...p);",
  ],
  [
    UNRESOLVED,
    () =>
      "const p = [(x) => x === x]; const q = p; q.length--; q.length++;\n§fc.property(fc.integer(), ...p);",
  ],
  [
    UNRESOLVED,
    () =>
      "const p = [(x) => x > 0]; p.length = size(); p.length = 1;\n§fc.property(fc.integer(), ...p);",
  ],
  [
    UNRESOLVED,
    () =>
      "const p = [(x) => x > 0]; if (flag) p.length = 0; p.length = 1;\n§fc.property(fc.integer(), ...p);",
  ],
  [
    CIRCULAR,
    (d) =>
      prop(`const xs = [target, other]; xs.length = 1;
${chain(d, "xs[0]")}§assert(${last(d)} === target);`),
  ],
  [
    CIRCULAR,
    (d) =>
      prop(`const o = { 0: target, length: 1 }; o.length = 0;
${chain(d, "o[0]")}§assert(${last(d)} === target);`),
  ],
  [VACUOUS, () => "¶fc.property(fc.integer(), (x) =>\n§x === x, ...imported);"],
  [
    UNRESOLVED,
    () => "§fc.property(fc.integer(), (x) => x === f(x), ...imported);",
  ],
  [VACUOUS, () => "¶Verify.model(...imported, { check: (x) =>\n§x === x });"],
  [
    UNRESOLVED,
    () =>
      "§Verify.model(...imported, { check: (x) => x === 1 }, { maxStates: 3 });",
  ],
  [
    CIRCULAR,
    (d) => `¶checkTape(...imported, { gen: (t) => t.int(0, 9), prop: (x) => {
${chain(d, "x")}§assert(${last(d)} === x); } });`,
  ],
  [UNRESOLVED, () => "§checkTape(...imported, { runs: 3 });"],
  [
    VACUOUS,
    () => `const tapeOf = (body) => ({ gen: (t) => t.int(0, 9), prop: body });
¶runs(...imported, tapeOf((x) => { assert(f(x) === x); }), tapeOf((x) => {
§assert(x === x); }));`,
  ],
  [UNRESOLVED, () => "§fc.property(...{ length: 0 }, (x) => x > 0);"],
  [
    VACUOUS,
    () =>
      "const none = { length: 0 };\n¶fc.property(...none, (x) =>\n§x === x);",
  ],
  [
    UNRESOLVED,
    () =>
      "const arbs = flag ? [fc.integer()] : { length: 0 };\n§fc.property(...arbs, (x) => x > 0);",
  ],
  [UNRESOLVED, () => "§Verify.model({ properties: { length: 0 } });"],
  [
    UNRESOLVED,
    () =>
      "const arbs = []; arbs.length = 4000000000;\n§fc.property(...arbs, (x) => x > 0);",
  ],
  [UNRESOLVED, () => prop("§assert.strictEqual(...imported, imported);")],
  [UNRESOLVED, () => `§fc.property(${MANY_BRANCHES}, (x) => x === f(x));`],
  [VACUOUS, () => `¶fc.property(${MANY_BRANCHES}, (x) =>\n§x === x);`],
  [UNRESOLVED, () => "§fc.property(...imported, (x) => x === f(x));"],
  [
    UNRESOLVED,
    () =>
      "§fc.property(...(flag ? [fc.integer()] : imported), (x) => x === f(x));",
  ],
  [UNRESOLVED, () => "§fc.property(fc.integer(), ...((x) => x === x));"],
  [
    UNRESOLVED,
    () =>
      "§checkTape({ gen: (t) => 1, prop: (x) => { assert(f(x) === 1); } }, ...imported);",
  ],
  [
    UNRESOLVED,
    () => "§Verify.model({ check: (s) => s.x === 1 }, ...imported);",
  ],
  [
    UNRESOLVED,
    () =>
      "§runs(...imported, { gen: (t) => 1, prop: (x) => { assert(f(x) === 1); } });",
  ],
  [UNRESOLVED, () => "§fc.assert(...imported);"],
  [UNRESOLVED, () => prop("§assert(f(target) === other, ...notes());")],
  [UNRESOLVED, () => prop("§assert.strictEqual(...pair(target), target);")],
  [
    CIRCULAR,
    (d) =>
      prop(
        `${chain(d, "target")}§¶assert.strictEqual(${last(d)}, target, ...notes());`
      ),
  ],
  [UNRESOLVED, () => prop("§expect(f(target), ...notes()).toBe(1);")],
  [UNRESOLVED, () => prop("§expect(f(target)).toBe(1, ...notes());")],
  [UNRESOLVED, () => prop("§expect(f(target) === 1).toBeTruthy(...notes());")],
  [
    UNRESOLVED,
    () => prop("§fc.pre(target > 1, ...notes()); assert(f(target) === 1);"),
  ],
  [
    UNRESOLVED,
    () => "§Verify.model({ check: importedFactory((x) => x > 0) });",
  ],
  [
    UNRESOLVED,
    () => "§Verify.model({ check: importedFactory((x) => x === x) });",
  ],
  [
    UNRESOLVED,
    () =>
      "const p = importedFactory((x) => x > 0);\n§fc.property(fc.integer(), p);",
  ],
  [
    UNRESOLVED,
    () =>
      "§checkTape({ gen: (t) => 1, prop: lib.fnUntraced((x) => { assert(f(x) === 1); }) });",
  ],
  [
    UNRESOLVED,
    () =>
      '§checkTape({ gen: (t) => 1, prop: lib.fn("a")((x) => { assert(f(x) === 1); }) });',
  ],
  [
    UNRESOLVED,
    () => "§checkTape({ gen: (t) => 1, prop: Effect.fn(imported) });",
  ],
  [
    CIRCULAR,
    (d) =>
      `checkTape({ gen: (t) => t.int(0, 9), prop: Effect.fn("tape")(function* (x) {
${chain(d, "x")}§assert(${last(d)} === x); }) });`,
  ],
  [
    VACUOUS,
    () => `import { fnUntraced } from "effect/Effect"; import { Effect as E } from "effect";
checkTape({ gen: (t) => 1, prop: fnUntraced(function* (x) {\n§assert(x === x); }) });
checkTape({ gen: (t) => 1, prop: E.fn(function* (x) { assert(f(x) === 1); }) });`,
  ],
  [
    CIRCULAR,
    (d) => `const arbs = flag ? [fc.integer()] : [fc.nat(), fc.nat()];
const parts = [...arbs, (x) => {
${chain(d, "x")}§assert(${last(d)} === x); }]; fc.property(...parts);`,
  ],
  [
    VACUOUS,
    () =>
      "const parts = [fc.integer(), flag ? (x) => §x === x : (y) => y === y];\nfc.property(...parts);",
  ],
  [
    VACUOUS,
    () =>
      "const parts = [fc.integer(), flag ? (x) => x === f(x) :\n(y) => §y === y];\nfc.property(...parts);",
  ],
  [
    VACUOUS,
    () =>
      "let check = (x) => x === f(x); if (flag) check = (y) =>\n§y === y;\nfc.property(fc.integer(), check);",
  ],
  [
    VACUOUS,
    () => `const tapeOf = (body) => ({ gen: (t) => t.int(0, 9), prop: body });
checkTape(flag ? tapeOf((x) => { assert(f(x) === x); }) : tapeOf((x) => {
§assert(x === x); }));`,
  ],
  [
    VACUOUS,
    () => `Verify.model({ spec: { init: () => ({ x: pick() }),
step: (s, a, out) => { out.x = pick(); return true; },
properties: [flag ? { name: "a", check: (s) => s.x === 1 } : { name: "b", check: (s) =>
§s.x === s.x }] } });`,
  ],
  [
    VACUOUS,
    () =>
      "const parts = flag ? [fc.integer(), (x) => §x === x] : [fc.nat(), (y) => y === y];\nfc.property(...parts);",
  ],
  [
    VACUOUS,
    () =>
      "const parts = flag ? [fc.integer(), (x) => x === f(x)] : [fc.nat(), fc.nat(), (y, z) =>\n§y === y];\nfc.property(...parts);",
  ],
  [
    VACUOUS,
    () => `const arbs = flag ? [fc.integer()] : [fc.nat(), fc.nat()];
const parts = [...arbs, (x) => §x === x]; fc.property(...parts);`,
  ],
  [
    VACUOUS,
    () => `const tapeOf = (body) => ({ gen: (t) => t.int(0, 9), prop: body });
runs(...(flag ? [tapeOf((x) => { assert(f(x) === x); })] : [tapeOf((x) => {
§assert(x === x); })]));`,
  ],
  [
    VACUOUS,
    () => `Verify.model(...(flag ? [{ check: (s) => s.x === 1 }] : [{ check: (s) =>
§s.x === s.x }]));`,
  ],
  [
    UNRESOLVED,
    () =>
      "const parts = flag ? [fc.integer(), (x) => x === f(x)] : imported;\n§fc.property(...parts);",
  ],
  [
    UNRESOLVED,
    () =>
      "const parts = flag ? [fc.integer(), (x) => x === f(x)] : [fc.nat(), ...imported];\n§fc.property(...parts);",
  ],
  [
    UNRESOLVED,
    () =>
      "const parts = flag ? [fc.integer(), (x) => x === f(x)] : (y) => y === f(y);\n§fc.property(...parts);",
  ],
  [
    UNRESOLVED,
    () => "§fc.property(...(flag ? [fc.integer(), (x) => x === f(x)] : []));",
  ],
  [
    UNRESOLVED,
    () =>
      "§runs(...(flag ? [{ gen: (t) => 1, prop: (x) => { assert(f(x) === 1); } }] : imported));",
  ],
  [
    UNRESOLVED,
    () => `const parts = [${Arr.join(
      Arr.makeBy(8, (i) => `...(f(${i}) ? [fc.integer()] : [fc.nat()])`),
      ", "
    )}, (x) => x === f(x)];
§fc.property(...parts);`,
  ],
  [UNRESOLVED, () => "§Verify.model({ check: imported });"],
  [UNRESOLVED, () => "§Verify.model({ spec: { invariant: imported.holds } });"],
  [UNRESOLVED, () => "§Verify.model({ check: given ?? imported });"],
  [UNRESOLVED, () => "§Verify.model({ check: given || imported });"],
  [
    VACUOUS,
    () =>
      "const t = pick(); const held = t === t;\n§Verify.model({ assert: held });",
  ],
  [
    UNRESOLVED,
    () => "§fc.property(fc.integer(), flag ? imported : (y) => y === f(y));",
  ],
  [UNRESOLVED, () => "§fc.property(fc.integer(), imported);"],
  [UNRESOLVED, () => "§checkTape(imported);"],
  [
    UNRESOLVED,
    () => "§checkTape({ gen: (t) => t.int(0, 9), prop: imported });",
  ],
  [UNRESOLVED, () => "§Verify.model({ spec: imported });"],
  [
    UNRESOLVED,
    () =>
      "§Verify.model({ spec: { init: () => ({ x: 1 }), step: () => true, properties: imported } });",
  ],
  [
    UNRESOLVED,
    () =>
      "§(flag ? checkTape : other)({ gen: (t) => t.int(0, 9), prop: (x) => { assert(f(x) === 1); } });",
  ],
  [
    VACUOUS,
    () => "fc.assert(fc.property(...[fc.integer()], (x) => §x === x));",
  ],
  [
    VACUOUS,
    () =>
      "const parts = [fc.integer(), (x) =>\n§x === x]; fc.assert(fc.property(...parts));",
  ],
  [
    VACUOUS,
    () =>
      "const parts = [fc.integer()];\nfc.property(...[...parts, (x) => §x === x]);",
  ],
  [VACUOUS, () => "¶fc.property(...arbitraries(), (x) =>\n§x === x);"],
  [
    CIRCULAR,
    (d) =>
      prop(
        `${chain(d, "target")}§assert.strictEqual(...[${last(d)}, target]);`
      ),
  ],
  [
    VACUOUS,
    () => prop("const facts = [target === target];\n§assert(...facts);"),
  ],
  [
    VACUOUS,
    () =>
      "runs(...[{ gen: (t) => t.int(0, 9), prop: (x) => {\n§assert(x === x); } }]);",
  ],
  [
    VACUOUS,
    () =>
      "¶runs(...[...extra(), { gen: (t) => 1, prop: (x) => {\n§assert(x === x); } }]);",
  ],
  [
    VACUOUS,
    () =>
      "const spec = { gen: (t) => t.int(0, 9), prop: (x) => {\n§assert(x === x); } };\ncheckTape(spec);",
  ],
  [UNRESOLVED, () => "fc.assert(§fc.property(fc.integer(), ...rest()));"],
  [
    UNRESOLVED,
    () =>
      "const parts = [fc.integer()]; parts.push((x) => x === x);\n§fc.property(...parts);",
  ],
  [
    UNRESOLVED,
    () =>
      "const parts = [fc.integer()]; parts[1] = (x) => x === x;\n§fc.property(...parts);",
  ],
  [UNRESOLVED, () => "§checkTape(...specs());"],
  [UNRESOLVED, () => "§Verify.model(...specs());"],
  [
    UNRESOLVED,
    () => prop("§fc.pre(...facts(target)); assert(f(target) === 1);"),
  ],
  [UNRESOLVED, () => prop("§assert.strictEqual(...pair(target));")],
  [UNRESOLVED, () => prop("§expect(...pair(target)).toBe(1);")],
  [UNRESOLVED, () => prop("§expect(f(target)).toBe(...pair(target));")],
  [
    CIRCULAR,
    (d) => prop(`${chain(d, "target")}§assert(${last(d)} === target);`),
  ],
  [
    CIRCULAR,
    (d) =>
      prop(`const m = { installedRefusal: target };
${chain(d, "m")}§assert.strictEqual(${last(d)}.installedRefusal, target);`),
  ],
  [
    CIRCULAR,
    (d) =>
      prop(
        `const m = {}; m.r = target;\n${chain(d, "m")}return §c0.r === target;`
      ),
  ],
  [
    CIRCULAR,
    (d) => prop(`${chain(d, "target")}§expect(${last(d)}).toBe(target);`),
  ],
  [
    VACUOUS,
    (d) =>
      prop(`let late;\nlate = target;\n${chain(d, "late")}
if (${last(d)} !== target) §throw new TypeError("drift");`),
  ],
  [
    CIRCULAR,
    (d) => prop(`${chain(d, "target + 1")}§assert(${last(d)} === target + 1);`),
  ],
  [
    CIRCULAR,
    (d) => prop(`${chain(d, "target")}return §${last(d)}.eq(target);`),
  ],
  [
    CIRCULAR,
    (d) =>
      prop(`const same = (p, q) => assert.strictEqual(p, q);
${chain(d, "target")}§same(${last(d)}, target);`),
  ],
  [
    CIRCULAR,
    (d) =>
      tape(
        `const target = t.int(0, 9); ${chain(d, "target")} return { target, installed: ${last(d)} };`,
        `{ target, installed }) => Effect.sync(() => {\n§assert.strictEqual(installed, target); })`
      ),
  ],
  [
    CIRCULAR,
    () =>
      tape(
        "return { target: t.int(0, 9), installed: 0 };",
        `state) => Effect.gen(function* () { state.installed = state.target;
§assert.strictEqual(state.installed, state.target); })`
      ),
  ],
  [
    CIRCULAR,
    (d) =>
      `checkTape({ gen: (t) => { const a = t.int(0, 9); ${chain(d, "a")} return { a, b: ${last(d)} }; },
prop: Effect.fnUntraced(function* ({ a, b }) {\n§assert.strictEqual(a, b); }) });`,
  ],
  [
    CIRCULAR,
    () =>
      model({
        init: "{ installed: picked, target: picked }",
        step: "out.target = pick(action); out.installed = out.target;",
        check: "\n§state.installed === state.target",
      }),
  ],
  [
    CIRCULAR,
    () =>
      model({
        init: "{ installed: picked, target: 0 }",
        step: "out.target = state.target + 1; out.installed = picked;",
        check: "\n§state.installed === picked",
      }),
  ],
  [
    CIRCULAR,
    () => `const targetAction = pick();
Verify.model({ state: { installedRefusal: targetAction },
assert: (state) => §state.installedRefusal === targetAction });`,
  ],
  [
    CIRCULAR,
    (d) => `const target = pick();\n${chain(d, "target")}
Verify.model({ assert: §${last(d)} === target });`,
  ],
  [
    CIRCULAR,
    () =>
      prop(`let a = target; let b = target; if (f(1)) { a = other; b = other; }
§assert(a === b);`),
  ],
  [VACUOUS, () => prop("§assert(0n === 0n);")],
  [
    VACUOUS,
    () => `const ON = 1; if (ON === 2) §{
runs({ gen: (t) => t.int(0, 9), prop: (x) => { assert(f(x) === 1); } }); }`,
  ],
  [
    CIRCULAR,
    (d) =>
      `import { checkTapeRuns } from "../tape-replay.fake.ts";
checkTapeRuns({ seed: 1, runs: 2, gen: (t, run) => t.int(0, 9), prop: (x, run) => {
${chain(d, "x")}§assert(${last(d)} === x); } });`,
  ],
  [VACUOUS, () => prop("return §target === target;")],
  [VACUOUS, () => prop("return §z.Implies(1 > 2, other === 3);")],
  [VACUOUS, () => prop("return §target <= target;")],
  [VACUOUS, () => prop("§assert.isTrue(true === true);")],
  [VACUOUS, () => prop("return §target === target && other > 3;")],
  [VACUOUS, () => prop("return §!(1 > 2 && other > 3) || other === 4;")],
  [VACUOUS, () => prop("const p = target > 1; return §!p || p;")],
  [
    VACUOUS,
    () => prop("§assert.deepStrictEqual({ a: target }, { a: target });"),
  ],
  [VACUOUS, () => prop("§assert.isFalse(target !== target);")],
  [VACUOUS, () => prop("if (2 < 1) §{ assert(other === 1); }")],
  [VACUOUS, () => prop("while (1n > 2n) §assert(other === 1);")],
  [VACUOUS, () => prop("for (const x of []) §assert(other === x);")],
  [VACUOUS, () => prop("§fc.pre(false); assert(other === 1);")],
  [
    VACUOUS,
    () =>
      "fc.assert(fc.property(fc.integer(),\n§(target) => { const kept = target; }));",
  ],
  [
    VACUOUS,
    () =>
      `import { checkTape as run } from "@milkenjoyer/formal/mbt";
const go = run; go({ gen: (t) => t.int(0, 9), prop: (x) => {\n§assert(x === x); } });`,
  ],
  [
    VACUOUS,
    () => `const { model } = Verify;
model({ spec: { init: () => ({ x: 1 }), clone: (d, s) => { Object.assign(d, s); },
actions() {}, step: () => true, properties: [{ name: "one", check: (s) =>
§s.x === 1 }] } });`,
  ],
  [
    VACUOUS,
    () =>
      `const ON = 1; if (ON === 2) §{ ${prop("assert(target === other);")} }`,
  ],
  [
    VACUOUS,
    (d) =>
      `checkTape({ gen: (t) => t.int(0, 9), prop: (x) => { ${chain(d, "x")}
return ${last(d)} === x ? Effect.void :\n§Effect.fail("drift"); } });`,
  ],
];

const LOST: ReadonlyArray<string> = [
  "const s = {}; if (f(1) === 'a') s.c = 1; s.b = 2; s.a = 3; const w = { a: 0, set b(v) { delete s.a; } }; Object.assign(w, s); if (w.a !== s.a) m.r = other;",
  "const w = []; w[f(1)] = { valueOf() { m.r = other; return 1; } };",
  "const w = Object.assign([], f(1) ? { length: { valueOf() { m.r = other; return 1; } } } : {});",
  "const o = { length: { valueOf() { m.r = other; return 1; } } }; o[f(1)] = 0; const w = Object.assign([], o);",
  "const s = { b: 2, a: 3 }; const w = { a: 0, set b(v) { delete s.a; } }; Object.assign(w, s); if (w.a !== s.a) m.r = other;",
  "const w = { a: 0 }; const s = { get b() { w.a = 9; return 1; } }; if (f(1) === 'a') s.a = 1; s.c = 2; s.a = 3; Object.assign(w, s); if (w.a !== 3) m.r = other;",
  "const w = {}; Object.defineProperty(w, f(1), { set(z) {} }); w.length = 1; if (w.length !== 1) m.r = other;",
  "const w = {}; w.__defineGetter__('a', () => { m.r = other; return 1; }); m.r = target; const x = w.a;",
  "const at = f(1); const w = [{ r: 1 }]; if (f(2)) { w[0] = m; } else { const y = w[at]; } w[at].r = other;",
  "const at = f(1); const w = [{ r: 1 }]; const y = w[at]; w[f(2)] = m; w[at].r = other;",
  "const at = f(1); const w = [{ r: 1 }]; if (f(2)) { const y = w[at]; w[0] = m; } w[at].r = other;",
  "const at = f(1); const w = [{ r: 1 }]; const y = w[at]; w[0] = m; w[at].r = other;",
  "const at = f(1); const w = [{ r: 1 }]; const y = w[at]; f(w); w[f(2)] = m; w[at].r = other;",
  "const at = f(1); const w = [{ r: 1 }]; const y = w[at]; f(() => { w[0] = m; }); w[at].r = other;",
  "const h = Object.assign({}, [m]); if (h.length !== 1) m.r = other;",
  "const w = {}; f(() => { w.a = m; }); const h = { w }; f(h);",
  "const w = { get [f(1)]() { m.r = other; return 1; } }; const x = w.a; m.r = target; const y = w.a;",
  "const w = { set a(z) { m.r = other; } }; w[f(1)] = 1;",
  "class w { static get a() { m.r = other; return 1; } } m.r = target; const { z, ...o } = w;",
  "const w = { get a() { m.r = other; return 1; } }; eq(w, w);",
  "const w = { n: { get a() { m.r = other; return 1; } } }; w[f(1)] = 0; try { assert.deepStrictEqual(w, {}); } catch {}",
  "const w = { n: { get a() { m.r = other; return 1; } } }; try { assert.deepStrictEqual(w, {}); } catch {}",
  "const w = { a: target, get [f(1)]() { return other; } }; m.r = w.a;",
  "const at = f(1); const w = [{ r: 1 }]; if (f(2)) { const y = w[at]; } else { w[0] = m; } w[at].r = other;",
  "const w = {}; const c = { a: w }; c[f(1)] = 0; c.a.v = 1; if (w.v) m.r = other;",
  "const w = { length: m }; w[0] = 0; w.length.r = other;",
  "const w = f(1); w.length = m; w[0] = 0; w.length.r = other;",
  "const w = {}; w[f(1)] = m; w[f(2)].r = other;",
  "const w = {}; w[f(1)] = m; w.a.r = other;",
  "const w = [m, 1]; w[f(1)].r = other;",
  "const w = Object.assign({}, f(1) ? { a: m } : {}); f(w);",
  "const w = {}; for (const u of f(1)) { if (w.n === 1) m.r = other; w.n = 1; }",
  "const w = {}; for (const u of f(1)) w[f(2)] = Object.assign(m, w);",
  "let w = 0; switch (f(1)) { case 1: w = m; break; default: w = {}; } const y = w.r; m.r = 5; f(y);",
  "const w = [m]; f(() => { w.push(1); }); f(w);",
  "const w = { v: () => { m.r = other; return 1; } }; f(() => { f(w); });",
  "const w = { a: m }; const c = { a: {} }; c[f(1)] = 0; c.a.a = 1; f(w);",
  "const w = { valueOf: () => { m.r = other; return 1; } }; f(() => { const s = w + 1; }); w.valueOf = 0;",
  "const p = { [f(1)]: 0 }; const w = { a: m, ...p }; f(w);",
  "const w = { a: m }; w[f(1)] = 0; w.a.r = other;",
  "const w = { a: m }; w[f(1)] = 0; f(w);",
  "const w = [m]; w.length = f(1); w[0].r = other;",
  "const w = { a: m }; const c = f(1) ? w : { a: 1 }; c.a = 1; w.a.r = other;",
  "const w = { a: () => { m.r = other; } }; w[f(1)] = 0; w.a();",
  "const w = { a: m }; w[f(1)] = 0; const v = { ...w }; f(v);",
  "const w = { [f(1)]: m, b: 0 }; const { b, ...v } = w; f(v);",
  "const w = {}; f(() => { w.a = m; }); f(w);",
  "const w = {}; for (const q of f(1)) w.a = m; f(w);",
  "const w = { [f(1)]: 0 }; if (f(2)) w.a = m; f(w);",
  "const w = { a: m }; const v = Object.assign(w, f(1)); f(v);",
];
const NEGATIVE: ReadonlyArray<Case> = [
  () =>
    prop(`const s = {}; if (target) s.a = undefined;
assert.deepStrictEqual(s, { a: undefined });`),
  () =>
    prop(`const w = []; const source = { length: 0, ..."x" };
Object.assign(w, source); return w[0] === "x";`),
  () =>
    prop(`const w = Object.assign([], { length: 0, 0: "x" });
assert(w[0] === "x");`),
  () =>
    prop(`const p = {}; const w = {};
for (const u of f(1)) { assert(p.n === undefined); if (w.n === 1) p.n = 1; w.n = 1; }`),
  () =>
    prop(`let m = { r: target }; const q = { a: 1 }; try { m = q; } catch {}
const k = m.r; q.r = 5; assert(m.r === k);`),
  () => prop("const xs = [target]; assert(xs.concat === undefined);"),
  () =>
    prop(`const m = { r: target };
const o = { valueOf() { m.r = other; return 1; } };
assert.notEqual(o, 2);\nassert(m.r === target);`),
  () =>
    prop(`let n = 0; const o = { valueOf() { n += 1; return n; } };
assert((o == 2) === (o == 2));`),
  () =>
    prop(`let n = 0; const o = { valueOf() { n += 1; return n; } };
assert((o < 2) === (o < 2)); assert(o <= o);`),
  () => prop("assert.strictEqual(target || true, true);"),
  () => prop("assert.isTrue(target || true);"),
  () => prop("assert.isFalse(target && false);"),
  () => prop("expect(target || true).toBe(true);"),
  () => prop("assert.isTrue(other && (target || true));"),
  () => prop("assert.isFalse(other || (target && false));"),
  () => prop("assert.isTrue(!(target || false));"),
  () => prop("return target || true;"),
  () => prop("assert.isTrue(Implies(other, target || true));"),
  () => prop("assert.isTrue({});"),
  () =>
    prop(
      "const xs = [target]; const size = '1'; xs.length = size; assert(xs.length === size);"
    ),
  () =>
    prop(
      "const m = { r: target }; const xs = [1];\nxs.length = { valueOf() { m.r = other; return 1; } }; assert(m.r === target);"
    ),
  () =>
    prop("const xs = f(1); xs.length = target; assert(xs.length === target);"),
  () =>
    prop("assert.deepStrictEqual([[target], [target]], [[target], [other]]);"),
  () =>
    prop("assert.deepStrictEqual([[target], [1], [2]], [[target], [1], [3]]);"),
  () =>
    prop(`const a0 = f(1) < 1; const b0 = f(2) < 1;
const a1 = a0 && b0; const b1 = b0 && a0; const a2 = a1 && b1; const b2 = b1 && a1; const a3 = a2 && b2; const b3 = b2 && a2; const a4 = a3 && b3; const b4 = b3 && a3; const a5 = a4 && b4; const b5 = b4 && a4; const a6 = a5 && b5; const b6 = b5 && a5; const a7 = a6 && b6; const b7 = b6 && a6;
assert(a7);`),
  () =>
    prop(`const a0 = f(1) < 1; const b0 = f(2) < 1;
const a1 = a0 || b0; const b1 = b0 || a0; const a2 = a1 || b1; const b2 = b1 || a1; const a3 = a2 || b2; const b3 = b2 || a2; const a4 = a3 || b3; const b4 = b3 || a3; const a5 = a4 || b4; const b5 = b4 || a4; const a6 = a5 || b5; const b6 = b5 || a5; const a7 = a6 || b6; const b7 = b6 || a6;
assert(!a7);`),
  () =>
    prop(`const a0 = f(1) < 1; const b0 = f(2) < 1;
const a1 = a0 && b0; const b1 = b0 && a0; const a2 = a1 || b1; const b2 = b1 || a1; const a3 = a2 && b2; const b3 = b2 && a2; const a4 = a3 || b3; const b4 = b3 || a3; const a5 = a4 && b4; const b5 = b4 && a4; const a6 = a5 || b5; const b6 = b5 || a5; const a7 = a6 && b6; const b7 = b6 && a6;
assert(a7);`),
  (d) =>
    prop(`let a = f(0) < 1;
${steps(d * 20, "a = a && f(1) < 1;")}\nassert(a);`),
  () =>
    prop(`const m = { r: target }; Reflect.defineProperty(m, "extra", { value: 1 });
let ok = m.r === target; ok &&= f(1) === 2; assert(ok);`),
  () =>
    prop(
      "const m = { r: target }; let o = f(1); o ||= m; o.r = other; assert(m.r === target);"
    ),
  () => prop("let ok = f(1) === 2; ok ||= false; assert(ok);"),
  () =>
    prop(
      `const m = { r: target }; const s = Reflect.defineProperty(m, 'x', { value: 1 }); assert(s === m);`
    ),
  () =>
    prop(
      `const m = { r: target }; const s = Reflect.defineProperty(m, 'x', { value: 1 }); assert(s);`
    ),
  () =>
    prop(
      `const m = { r: target }; const s = Reflect.setPrototypeOf(m, null); assert(s === m);`
    ),
  () =>
    prop(
      `const m = { r: target }; const s = Reflect.setPrototypeOf(m, null); assert(s);`
    ),
  () =>
    prop(
      `const m = { r: target }; const s = Reflect.setPrototypeOf(m, null); assert(s === f(1));`
    ),
  () => prop(`const x = f(1); assert(Object.is(x, 0) === (x === 0));`),
  () => prop(`assert(Object.is(0, -0));`),
  () => prop(`const v = f(1) ? NaN : {}; assert(!Object.is(v, NaN));`),
  () => prop(`const x = f(1); const ok = x ? true : false; assert(ok === x);`),
  () =>
    prop(
      `const m = { r: target }; let ok = false; ok ||= (m.r = other); assert(m.r === target);`
    ),
  () =>
    prop(
      `const m = { r: target }; const ok = f(1) ? ((m.r = other), true) : false; assert(m.r === target);`
    ),
  () =>
    prop(`assert(f(target) === 1); const done = true && true; return done;`),
  () =>
    prop(
      `const m = { r: target }; const o = { c: { valueOf() { m.r = other; return 0; } } }; o.c++; assert(m.r === target);`
    ),
  () =>
    prop(
      `const m = { r: target }; const o = { get c() { m.r = other; return 1; }, set c(v) {} }; o.c++; assert(m.r === target);`
    ),
  () => prop(`const v0 = f(1); let v = v0; const w = v++; assert(w === v0);`),
  () =>
    prop(
      `const m = { r: target, tag() { this.r = other; } }; m.tag\`x\`; assert(m.r === target);`
    ),
  () =>
    prop(
      `const m = { r: target }; const t = () => { m.r = other; }; t\`x\`; assert(m.r === target);`
    ),
  () =>
    prop(
      `const m = { r: target }; const t = (s, o) => { o.r = other; }; t\`x\${m}\`; assert(m.r === target);`
    ),
  () =>
    prop(
      `if (target === 0) return true; const ok = f(target) === 1; return ok;`
    ),
  () => prop(`assert(f(target) === 1); const done = true; return done;`),
  () =>
    prop(
      `const m = { r: target }; Object.defineProperty(m, 'extra', { value: 1 }); assert(m.r === f(1));`
    ),
  () =>
    prop(
      `const n = { r: target }; const m = {}; Object.defineProperty(m, 'x', { value: 1 }); m.n = n; f(m); assert(n.r === target);`
    ),
  () =>
    prop(`const m = { r: target };
const o = { [Symbol.toPrimitive]() { m.r = other; return 1; } }; const s = o + 1;
assert(m.r === target);`),
  () =>
    prop(
      "const m = { r: target }; const it = { *[Symbol.iterator]() { m.r = other; } }; const [x] = it; assert(m.r === target);"
    ),
  () =>
    prop(
      "const m = { r: target }; const o = { valueOf() { m.r = other; return 1; } }; const s = o + 1; assert(m.r === target);"
    ),
  () =>
    prop(
      "const m = { r: target }; const o = { toString() { m.r = other; return 'a'; } }; const s = +o; assert(m.r === target);"
    ),
  () =>
    prop(
      "const m = { r: target }; const o = { toString() { m.r = other; return 'a'; } }; const s = [o] < 1; assert(m.r === target);"
    ),
  () =>
    prop(
      "const m = { r: target }; const o = { toString() { m.r = other; return 'a'; } }; const q = {}; q[o] = 1; assert(m.r === target);"
    ),
  () =>
    prop(
      "const m = { r: target }; const o = { toString() { m.r = other; return 'a'; } }; String(o); assert(m.r === target);"
    ),
  () =>
    prop(
      "const m = { r: target }; const o = { toString() { m.r = other; return 'a'; } }; let s = 'b'; s += o; assert(m.r === target);"
    ),
  () =>
    prop(
      "const m = { r: target }; try { throw m; } catch (e) { e.r = other; } assert(m.r === target);"
    ),
  () =>
    prop(
      `const m = { r: target }; const o = { toString() { m.r = other; return "a"; } }; const s = \`\${o}\`; assert(m.r === target);`
    ),
  () => prop("const m = { r: target }; tag`${m}`; assert(m.r === target);"),
  () =>
    prop(`const m = { r: target }; const a = () => { m.r = other; };
const f = () => { run(a); }; const k = () => { f(); }; run(k);
assert(m.r === target);`),
  () => prop("for (const k in []) assert(f(k) === 1);"),
  () => prop("for (const x of { length: 0 }) assert(f(x) === 1);"),
  () =>
    prop(
      "const m = { r: other }; hook?.(m.r = target); assert(m.r === target);"
    ),
  () =>
    prop(
      `const m = { get r() { return other; }, set r(v) {} }; m.r = target; assert(m.r === target);`
    ),
  () =>
    prop(
      `const m = { r: target }; const o = { get g() { m.r = other; return 1; } }; const k = o.g; assert(m.r === target);`
    ),
  () =>
    prop(
      `const m = { r: target }; const o = { get g() { m.r = other; return 1; } }; run(o); assert(m.r === target);`
    ),
  () =>
    prop(
      `const m = { r: target }; const o = { set g(v) { m.r = other; } }; o.g = 1; assert(m.r === target);`
    ),
  () =>
    prop(
      `const m = { r: target, set() { this.r = other; } }; m.set(); assert(m.r === target);`
    ),
  () =>
    prop(
      `const m = { r: target }; const f = function () { arguments[0].r = other; }; f(m); assert(m.r === target);`
    ),
  () =>
    prop(
      `const m = { r: target }; const f = (...a) => { a[0].r = other; }; f(m); assert(m.r === target);`
    ),
  () =>
    prop(
      `const m = { r: target }; const [...r] = [m]; r[0].r = other; assert(m.r === target);`
    ),
  () =>
    prop(
      `const m = { r: target }; const { ...r } = { m }; r.m.r = other; assert(m.r === target);`
    ),
  () =>
    prop(
      `const m = { r: target }; const f = () => { try { return 1; } finally { m.r = other; } }; f(); assert(m.r === target);`
    ),
  () =>
    prop(
      `try { return target === target; } finally { return f(target) === other; }`
    ),
  () =>
    prop(
      `const m = { r: target }; const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1); assert(f2(target) === other);`
    ),
  () =>
    prop(
      `const m = { r: target }; class K { go() { m.r = other; } } new K().go(); assert(m.r === target);`
    ),
  () =>
    prop(
      `const m = { r: target }; hook?.(m.r = other); assert(m.r === target);`
    ),
  () => prop(`const m = { r: target }; run(() => m); assert(m.r === target);`),
  () =>
    prop(
      `const m = { r: target }; const h = {}; if (f(1)) h.o = m; const o = h.o; if (o) o.r = other; assert(m.r === target);`
    ),
  () =>
    prop(
      `const xs = []; xs[Symbol.iterator] = function* () { yield 1; }; const m = { r: target }; for (const x of xs) m.r = other; assert(m.r === target);`
    ),
  () =>
    prop(
      `const xs = []; xs.flag = true; for (const x of xs) assert(f(x) === 1);`
    ),
  () =>
    prop("const xs = [target]; xs.length = f(1); assert(xs[0] === undefined);"),
  () => prop("const xs = [target]; xs.length = 0; assert(xs[0] === target);"),
  () =>
    prop("const xs = [target]; xs.length = f(1); assert(xs[0] === target);"),
  () =>
    prop(`const xs = [target]; for (const k of f(1)) xs.length = 0;
assert(xs[0] === target);`),
  () =>
    prop(`const a = f(1); const b = f(2); a[0] = target; b.length = 0;
assert(a[0] === target);`),
  () =>
    "const parts = [fc.integer(), (x) => x === x]; parts.length = 1; fc.property(...parts, (x) => x > 0);",
  () => prop("for (const key in { length: 0 }) assert(f(key) === other);"),
  () => prop("assert.deepStrictEqual([], { length: 0 });"),
  () =>
    "const parts = flag ? [fc.integer(), (x) => x === f(x)] : [fc.nat(), fc.nat(), (y) => y > 1]; fc.property(...parts);",
  () => `const arbs = flag ? [fc.integer()] : [fc.nat(), fc.nat()];
const parts = [...arbs, (x) => x === f(x)]; fc.property(...parts);`,
  () => "runs(...(flag ? [fc.integer()] : imported));",
  () => "Verify.model({ check: (s) => s.x === 1 });",
  () => "const t = pick(); Verify.model({ assert: f(t) === t && t > 1 });",
  () =>
    "const parts = [fc.integer(), flag ? (x) => x === f(x) : (y) => y > 1]; fc.property(...parts);",
  () =>
    prop(`const m = { r: target }; const n = f(1) ? m : { r: 0 };
n.r = other; assert(m.r === target);`),
  () =>
    prop(`const m = { r: target }; const n = f(1) ? m : { r: 0 };
const a = n.r; m.r = other; assert(n.r === a);`),
  () =>
    prop(`const m = { r: target };
const g = f(1) ? () => { m.r = other; } : () => {}; g(); assert(m.r === target);`),
  () =>
    prop(`const m = { r: target };
run(f(1) && (() => { m.r = other; })); assert(m.r === target);`),
  () =>
    prop(`const m = { r: target }; const n = f(1) ? m : { r: 1 };
bump(n); assert(m.r === target);`),
  () =>
    prop(`const m = { r: 1 }; const k = { r: 2 };
const a = f(1) ? m : k; const b = f(2) ? m : k; assert(a.r === b.r);`),
  () =>
    `assert.strictEqual(...pair());\n${prop("assert(f(target) === other);")}`,
  () =>
    prop(
      "const xs = []; xs[0] = target; if (xs.length === 1) { assert(f(target) === 1); }"
    ),
  () => "fc.assert(fc.property(...[fc.integer(), (x) => x === f(x)]));",
  () => prop("assert.strictEqual(...[f(target), target]);"),
  () =>
    prop(
      "const xs = []; xs[0] = target; for (const x of xs) assert(f(x) === 1);"
    ),
  () =>
    `checkTape({ gen: (t) => t.int(0, 9), prop: (x, t) => {
if (t === undefined) throw new TypeError("tape"); assert(f(x) === t.int(0, 3)); } });`,
  () =>
    prop(`const seen = []; visit({ each: () => run(() => { seen.push(target); }) });
expect(seen).toStrictEqual([]);`),
  () =>
    prop(`const seen = [];
const make = () => ({ build: () => { const go = () => { seen.push(1); }; return go; } });
visit(make()); visit(make()); expect(seen).toStrictEqual([]);`),
  () => `const make = (o) => ({ gen: (t) => t.int(0, 9), prop: (x) => {
if (o.strict === true) { assert(f(x) === 1); } assert(f(x) < 9); } });
checkTape(make({ strict: false })); checkTape(make({ strict: true }));`,
  () =>
    prop(
      "let a = target; let b = other; if (f(1)) { a = 1; b = 2; } assert(a === b);"
    ),
  () => prop("assert(target < target);"),
  () => prop("return z.Implies(target > 2, other === 3);"),
  () =>
    prop(
      "const m = { r: target }; run(() => { m.r = other; }); return m.r === target;"
    ),
  () =>
    prop(
      "const a = get(); const b = get(); a.r = 1; b.r = 2; assert(a.r === 1);"
    ),
  () =>
    prop(`let x = target; try { x = other; risky(); } catch { return x === target; }
return f(target) === other;`),
  () => prop("assert.strictEqual(f(target), other);"),
  (d) =>
    prop(
      `${chain(d, "f(target)")}assert.deepStrictEqual(${last(d)}, f(target));`
    ),
  (d) =>
    prop(
      `let x = target; ${chain(d, "other")}x = ${last(d)}; assert(x === target);`
    ),
  () => prop("let x = target; if (other > 1) x = other; assert(x === target);"),
  () =>
    prop("const m = { r: target }; bump(m); assert.strictEqual(m.r, target);"),
  () =>
    prop("let x = target; run(() => { x = other; }); assert(x === target);"),
  (d) =>
    prop(
      `const m = { r: target }; ${chain(d, "m")}${last(d)}.r = other; assert(m.r === target);`
    ),
  () =>
    prop("const x = target; { const target = other; assert(x === target); }"),
  () => prop("const m = { get r() { return next(); } }; assert(m.r === m.r);"),
  () =>
    prop("let x = target; try { x = risky(); } catch {} assert(x === target);"),
  () => prop("if (target === 0) return true; return f(target) === other;"),
  () => prop("if (1 > 2) log(target); return f(target) === other;"),
  () =>
    prop(
      "let [a, b] = [target, other]; [a, b] = [b, a]; assert(a === target);"
    ),
  () => prop("return draw() === draw();"),
  () =>
    "assert(1 === 1); const x = pick(); if (x !== x) throw new TypeError();",
  () => `let x = 0; const target = pick(); x = target;
const later = checkTape({ gen: (t) => 1, prop: () => { assert(x === target); } });
x = 5; run(later);`,
  () => `const m = { r: 1 };
const later = checkTape({ gen: (t) => 1, prop: () => { assert(m.r === 1); } });
m.r = 5; run(later);`,
  () =>
    tape(
      "return { n: t.int(0, 9) };",
      `state) => Effect.gen(function* () { const before = state.n; yield* bump(state);
assert.strictEqual(state.n, before); })`
    ),
  () =>
    model({
      init: "{ installed: picked, target: picked }",
      step: "out.target = pick(action); out.installed = install(state, action);",
      check: "state.installed === state.target",
    }),
  () =>
    model({
      init: "{ installed: 0, target: 0 }",
      step: "if (action === 1) out.target = state.target + 1; else out.installed = state.target;",
      check: "state.installed <= state.target",
    }),
  () =>
    model({
      init: "{ installed: 0, target: 0 }",
      step: "out.target = state.target + 1;",
      check: "state.installed === state.target",
    }),
];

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
const FREE = 3;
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
const showLogic = (e: Logic): string => {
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
const IDENTITIES: ReadonlyArray<(e: string) => string> = [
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
const STEADY = [
  "ok ||= false;",
  "ok &&= true;",
  "ok ??= false;",
  "ok ??= true;",
] as const;
const ERASERS = [
  "const f = (n) => { if (n > 0) { m.r = other; f(n - 1); } }; f(1);",
  'Reflect.defineProperty(m, "extra", { value: 1 });',
  "Object.setPrototypeOf(m, null);",
] as const;
const DECLARED: ReadonlyMap<string, string> = new Map([
  ["flag", "const flag = true;"],
  ["x", "const x = ext(1);"],
  ["ok", "const ok = m.r === target;"],
]);
const ORDERS = [
  "flag x ok",
  "ok x flag",
  "x flag ok",
  "x ok flag",
  "flag ok x",
  "ok flag x",
] as const;
const steps = (count: number, step: string) =>
  Arr.join(Arr.replicate(step, count), "\n");
const nested = (name: string, width: number) =>
  `${name} = [${Arr.join(Arr.replicate(name, width), ", ")}];`;
const GROWTH = {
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
const OPERATORS = {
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
const OPERANDS: ReadonlyArray<Operand> = [true, false, 0, 1, 2, "", "a", "1"];
const commutesInJs = (op: keyof typeof OPERATORS): boolean =>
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
const FLAGS = ["(w0 < 1)", "(w1 instanceof f)", '("a" in w2)'] as const;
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
const showMixed = (e: Mixed): string => {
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
const STRICT_FORMS: ReadonlyArray<Form> = [
  [(w) => `assert.strictEqual(e, ${w});`, same],
  [(w) => `assert.is${w ? "True" : "False"}(e);`, same],
  [(w) => `assert(e === ${w});`, same],
  [(w) => `assert(e !== ${!w});`, (value, w) => value !== !w],
  [(w) => `expect(e).toBe(${w});`, same],
  [(w) => `expect(e).toEqual(${w});`, same],
];
const LOOSE_FORMS: ReadonlyArray<Form> = [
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
const LENGTHS = [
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
type Length = (typeof LENGTHS)[number];
interface Holder {
  length?: unknown;
  readonly 1?: number;
}
const showLength = (v: Length) => (Object.is(v, -0) ? "-0" : JSON.stringify(v));
const HOLDERS: Readonly<
  Record<
    "array" | "record" | "unknown",
    { readonly source: string; readonly make: ReadonlyArray<() => Holder> }
  >
> = {
  array: { source: "[target, 7]", make: [() => [5, 7]] },
  record: { source: "{}", make: [() => ({})] },
  unknown: { source: "f(1)", make: [() => [5, 7], () => ({})] },
};
type LengthCheck = (holder: Holder, assigned: Length) => boolean;
const LENGTH_CHECKS = {
  "xs.length === size": (xs, size) => xs.length === size,
  "xs.length === 0": (xs) => xs.length === 0,
  "xs.length === 1": (xs) => xs.length === 1,
  "Object.is(xs.length, -0)": (xs) => Object.is(xs.length, -0),
  "xs[1] === undefined": (xs) => xs[1] === undefined,
} satisfies Record<string, LengthCheck>;
const resized = (make: () => Holder, size: Length): Option.Option<Holder> =>
  Option.liftThrowable(() => {
    const holder = make();
    holder.length = size;
    return holder;
  })();
const PRIMITIVES = [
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
const showPrimitive = (v: Primitive): string => {
  if (typeof v === "string") return JSON.stringify(v);
  if (typeof v === "bigint") return `${v}n`;
  return Object.is(v, -0) ? "-0" : String(v);
};
const passes = (check: () => void): boolean =>
  Option.isSome(Option.liftThrowable(check)());
const LOOSE_CHECKS = {
  "assert.equal(a, b);": (a: unknown, b: unknown) =>
    passes(() => assert.equal(a, b)),
  "assert.notEqual(a, b);": (a: unknown, b: unknown) =>
    passes(() => assert.notEqual(a, b)),
  "assert(a == b);": (a: unknown, b: unknown) =>
    passes(() => assert.equal(a, b)),
  "assert(a != b);": (a: unknown, b: unknown) =>
    passes(() => assert.notEqual(a, b)),
} as const;
const STRICT_CHECKS = {
  "assert.strictEqual(a, b);": (a: unknown, b: unknown) =>
    passes(() => assert.strictEqual(a, b)),
  "assert.notStrictEqual(a, b);": (a: unknown, b: unknown) =>
    passes(() => assert.notStrictEqual(a, b)),
} as const;
interface Cell {
  r: number;
}
const HOOK = "() => { m.r = other; return '1'; }";
const HOOKED = `class C { constructor() { this.valueOf = ${HOOK}; } }`;
const hook = (m: Cell) => () => {
  m.r = 9;
  return "1";
};
const COERCIBLES = {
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
const KEYS = ["a", "r", "length", "0", "1", "valueOf", "join", "z"] as const;
type Callable = (...args: ReadonlyArray<unknown>) => unknown;
const isCallable = (x: unknown): x is Callable => typeof x === "function";
const isRecord = (x: unknown): x is Record<string, unknown> =>
  (typeof x === "object" && x !== null) || isCallable(x);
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
const claimsEnd = (body: string) => {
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
const NAMES = [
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
const READS = [
  "w.x",
  "w[f(1)]",
  "w['@' + '@x']",
  "w['x']",
  "w.length",
] as const;
const IF = "if (f(1) === 'a' || f(1) === 'r')";
const PRESENCE = [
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
const CLONES = [
  "const w = Object.assign({ a: 7, 0: 7 }, s);",
  "const w = Object.assign([7], s);",
  "const w = { a: 7, 0: 7, ...s };",
  "const w = Object.assign({}, s);",
] as const;
const COPIED = [
  "w.a === undefined",
  "w[0] === undefined",
  "w.a === 7",
  "w.a === 5",
  "w.a === s.a",
  "w[0] === s[0]",
] as const;
const INHERITED = [
  "toString",
  "valueOf",
  "constructor",
  "hasOwnProperty",
  "__defineGetter__",
  "push",
  "length",
  "z",
] as const;
const OWNERS = [
  "const s = {};",
  "const s = { b: 1 };",
  "const s = [];",
  "const s = Object.assign([7], {});",
] as const;
const MAYBE = [
  `${IF} s.# = undefined;`,
  `${IF} { s.b = 2; } else { s.# = undefined; }`,
  `(() => { ${IF} return; s.# = undefined; })();`,
  "const c = f(1) === 'a' ? s : {}; c.# = undefined;",
  `const e = {}; ${IF} e.# = undefined; Object.assign(s, e);`,
];
const LOOKUPS = ["s.#", "Object.assign({}, s).#", "({ ...s }).#"] as const;
const ARRANGED = [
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
const OBSERVED = [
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
const MEMBERS = [
  "length: 0",
  "length: 1",
  "...'xy'",
  "0: 'x'",
  "'01': 'q'",
  "4294967295: 'z'",
  "[f(1)]: 'u'",
  "...f(1)",
] as const;
const RECEIVERS = [
  "const w = Object.assign([], #);",
  "const c = #; c[0] = 'x'; const w = Object.assign([], c);",
  "const w = Object.assign([], #); w.length = 1;",
  "const w = Object.assign({}, #);",
] as const;
const FACTS = [
  "w[0] === 'x'",
  "w[0] === undefined",
  "w[1] === 'y'",
  "w.length === 0",
  "w.length === 1",
  "w['01'] === 'q'",
] as const;
const SOURCES = [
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
const COPIES = [
  "Object.assign(w, #);",
  "Object.assign(w, {}, null, #);",
  "Object.assign(w, #, 'xy');",
  "Object.assign(...[w, #]);",
  "const copy = Object.assign; copy(w, #);",
  "f(() => { Object.assign(w, #); });",
  "for (const i in #) w[i] = 1;",
  "const o = { ...#, z: 1 }; Object.assign(w, o);",
] as const;
const SETTERS = [
  "const w = { set a(v) { m.r = other; }, set 0(v) { m.r = target; } };",
  "const w = { set 0(v) { m.r = other; } };",
  "const w = { set 1(v) { m.r = other; } };",
  "const w = { get [target]() { return 1; }, set 0(v) { m.r = other; } };",
  "const w = { set [f(1)](v) { m.r = other; } };",
  "const w = {}; Object.defineProperty(w, '0', { set(v) { m.r = other; } });",
  "const w = f(1) ? { set 0(v) { m.r = other; } } : {};",
] as const;
const TRAPS = [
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
const LOSSES = [
  "",
  "w[f(1)] = 0;",
  "f(w);",
  "f(() => { w.q = 1; });",
  "if (f(1)) w[f(1)] = 0;",
  "delete w[f(1)];",
] as const;
const USES = [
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
const LATE = {
  literal: "HOOK const m = { r: target };",
  copied: "HOOK const m = Object.assign({}, { r: target });",
  made: "const h = { make: () => ({ r: target }) }; HOOK const m = h.make();",
  assigned: "let m; HOOK m = Object.assign({}, { r: target });",
} as const;
const coerces = (make: (m: Cell) => unknown): boolean => {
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
const SURFACES: ReadonlyArray<Surface> = [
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
const caseAt = <T>(cases: ReadonlyArray<T>, run: number): T =>
  Arr.getUnsafe(cases, run % cases.length);
const scan = (source: string) =>
  Arr.map(
    collectDiagnostics({ source, filename: "suite.mbt.test.ts" }),
    ({ code, line }) => ({ code, line })
  );
type Expr =
  | { readonly k: "var"; readonly n: number }
  | { readonly k: "num"; readonly n: number }
  | { readonly k: "call"; readonly n: number }
  | { readonly k: "field"; readonly o: number; readonly f: "p" | "q" }
  | { readonly k: "add"; readonly a: Expr; readonly b: Expr }
  | { readonly k: "mul"; readonly a: Expr; readonly b: Expr };
type Stmt =
  | { readonly k: "set"; readonly v: number; readonly e: Expr }
  | {
      readonly k: "put";
      readonly o: number;
      readonly f: "p" | "q";
      readonly e: Expr;
    }
  | { readonly k: "alias" | "leak" | "maybe"; readonly o: number }
  | {
      readonly k: "closure";
      readonly v: number;
      readonly f: "p" | "q" | null;
      readonly e: Expr;
      readonly direct: boolean;
    }
  | {
      readonly k: "if";
      readonly a: Expr;
      readonly b: Expr;
      readonly yes: ReadonlyArray<Stmt>;
      readonly no: ReadonlyArray<Stmt>;
    }
  | {
      readonly k: "loop" | "try" | "recurse" | "keys";
      readonly body: ReadonlyArray<Stmt>;
    }
  | {
      readonly k: "finally";
      readonly body: ReadonlyArray<Stmt>;
      readonly after: ReadonlyArray<Stmt>;
    }
  | {
      readonly k:
        | "swap"
        | "method"
        | "getter"
        | "rest"
        | "optional"
        | "coerce"
        | "tagged"
        | "reshape"
        | "install";
      readonly o: number;
      readonly f: "p" | "q";
      readonly e: Expr;
    };

const genExpr = (t: Tape, depth: number): Expr => {
  const k = t.int(0, depth > 0 ? 6 : 3);
  if (k <= 1) return { k: "var", n: t.int(0, 3) };
  if (k === 2)
    return { k: "field", o: t.int(0, 1), f: t.int(0, 1) === 0 ? "p" : "q" };
  if (k === 3) return { k: "num", n: t.int(0, 2) };
  if (k === 4) return { k: "call", n: t.int(0, 2) };
  return {
    k: k === 5 ? "add" : "mul",
    a: genExpr(t, depth - 1),
    b: genExpr(t, depth - 1),
  };
};
const genBody = (t: Tape, depth: number): ReadonlyArray<Stmt> =>
  Arr.makeBy(t.int(1, 4), (): Stmt => {
    const k = t.int(0, depth > 0 ? 10 : 7);
    const e = genExpr(t, 1);
    const o = t.int(0, 1);
    if (k <= 2) return { k: "set", v: t.int(0, 3), e };
    if (k === 3) return { k: "put", o, f: t.int(0, 1) === 0 ? "p" : "q", e };
    if (k === 4) return { k: "alias", o };
    if (k === 5) return { k: t.int(0, 1) === 0 ? "leak" : "maybe", o };
    if (k === 6)
      return {
        k: "closure",
        v: t.int(0, 3),
        f: t.pick(["p", "q", null]) ?? null,
        e,
        direct: t.int(0, 1) === 0,
      };
    if (k === 7)
      return {
        k:
          t.pick([
            "swap",
            "method",
            "getter",
            "rest",
            "optional",
            "coerce",
            "tagged",
            "reshape",
            "install",
          ] as const) ?? "method",
        o,
        f: t.int(0, 1) === 0 ? "p" : "q",
        e,
      };
    if (k === 8)
      return {
        k: "if",
        a: e,
        b: genExpr(t, 0),
        yes: genBody(t, depth - 1),
        no: genBody(t, depth - 1),
      };
    const body = genBody(t, depth - 1);
    if (t.int(0, 4) === 0) return { k: "finally", body, after: genBody(t, 0) };
    return {
      k: t.pick(["loop", "try", "recurse", "keys"] as const) ?? "loop",
      body,
    };
  });
const showExpr = (e: Expr): string => {
  if (e.k === "var") return `v${e.n}`;
  if (e.k === "num") return `${e.n}n`;
  if (e.k === "call") return `ext(v${e.n})`;
  if (e.k === "field") return `m${e.o}.${e.f}`;
  return `(${showExpr(e.a)} ${e.k === "add" ? "+" : "*"} ${showExpr(e.b)})`;
};
const showBody = (body: ReadonlyArray<Stmt>): string =>
  Arr.join(Arr.map(body, showStmt), "\n");
const showStmt = (s: Stmt): string => {
  switch (s.k) {
    case "set":
      return `v${s.v} = ${showExpr(s.e)};`;
    case "put":
      return `m${s.o}.${s.f} = ${showExpr(s.e)};`;
    case "alias":
      return `m${1 - s.o} = m${s.o};`;
    case "maybe":
      return `m${1 - s.o} = flip() ? m${s.o} : m${1 - s.o};`;
    case "leak":
      return `mutate(m${s.o});`;
    case "closure": {
      const into = s.f === null ? `v${s.v}` : `m${s.v % 2}.${s.f}`;
      const g = `() => { ${into} = ${showExpr(s.e)}; }`;
      return s.direct ? `{ const g = ${g}; g(); }` : `run(${g});`;
    }
    case "if":
      return `if (${showExpr(s.a)} < ${showExpr(s.b)}) {\n${showBody(s.yes)}\n} else {\n${showBody(s.no)}\n}`;
    case "loop":
      return `for (const item of items) {\n${showBody(s.body)}\n}`;
    case "try":
      return `try {\n${showBody(s.body)}\n} catch {}`;
    case "recurse":
      return `{ const h = (n) => { if (n > 0) {\n${showBody(s.body)}\nh(n - 1);\n} }; h(2); }`;
    case "keys":
      return `{ const ks = []; ks.flag = 1; for (const k in ks) {\n${showBody(s.body)}\n} }`;
    case "finally":
      return `{ const h = () => { try {\n${showBody(s.body)}\nreturn 1;\n} finally {\n${showBody(s.after)}\n} }; h(); }`;
    case "swap":
      return `m${s.o}.${s.f} = (m${s.o} = m${1 - s.o}, ${showExpr(s.e)});`;
    case "method":
      return `{ const h = { o: m${s.o}, go() { this.o.${s.f} = ${showExpr(s.e)}; } }; h.go(); }`;
    case "getter":
      return `{ const h = { get g() { m${s.o}.${s.f} = ${showExpr(s.e)}; return 0n; } }; const u = h.g; }`;
    case "rest":
      return `{ const h = (...r) => { r[0].${s.f} = ${showExpr(s.e)}; }; h(m${s.o}); }`;
    case "coerce":
      return `{ let c = { valueOf() { m${s.o}.${s.f} = ${showExpr(s.e)}; return 0; } }; c++; }`;
    case "tagged":
      return `{ const h = { o: m${s.o}, t(x, y) { this.o.${s.f} = y; } }; h.t\`a\${${showExpr(s.e)}}\`; }`;
    case "reshape":
      return `Object.defineProperty(m${s.o}, "extra", { value: ${showExpr(s.e)}, configurable: true });`;
    case "install":
      return `Object.defineProperty(m${s.o}, "${s.f}", { get: () => ext(v0), set() {}, configurable: true });`;
    case "optional":
      return `hook?.(m${s.o}.${s.f} = ${showExpr(s.e)});`;
  }
};
const PRELUDE =
  "let v0 = target; let v1 = other; let v2 = 0n; let v3 = v0; let m0 = { p: v0, q: v1 }; let m1 = { p: v2, q: v0 };";

class Interrupted extends S.TaggedError<
  Interrupted,
  { readonly brand: unique symbol }
>()("Interrupted", {}) {}
interface Box {
  p: bigint;
  q: bigint;
}
const interpret = (
  body: ReadonlyArray<Stmt>,
  finals: readonly [Expr, Expr],
  seed: number
): readonly [bigint, bigint] => {
  let word = seed;
  const draw = (n: number) => {
    word = (Math.imul(word ^ (word >>> 15), 0x2c1b_3c6d) + 0x6d2b_79f5) >>> 0;
    return word % n;
  };
  const wide = () => BigInt(draw(1_000_003));
  const vars = [wide(), wide(), 0n, 0n];
  vars[3] = vars[0] ?? 0n;
  const boxes: Array<Box> = [
    { p: vars[0] ?? 0n, q: vars[1] ?? 0n },
    { p: 0n, q: vars[0] ?? 0n },
  ];
  const leaked = new Set<Box>();
  const closures: Array<() => void> = [];
  let guarded = 0;
  let nesting = 0;
  const box = (o: number): Box => boxes[o] ?? { p: 0n, q: 0n };
  const outside = () => {
    for (const b of leaked) if (draw(2) === 0) b.p = wide();
    for (const b of leaked) if (draw(2) === 0) b.q = wide();
    nesting += 1;
    try {
      if (nesting < 4) for (const g of closures) if (draw(3) === 0) g();
    } finally {
      nesting -= 1;
    }
    if (guarded > 0 && draw(3) === 0) throw Interrupted.make({});
  };
  const value = (e: Expr): bigint => {
    if (e.k === "var") return vars[e.n] ?? 0n;
    if (e.k === "num") return BigInt(e.n);
    if (e.k === "field") return box(e.o)[e.f];
    if (e.k === "call") {
      outside();
      return wide();
    }
    const [a, b] = [value(e.a), value(e.b)];
    return (e.k === "add" ? a + b : a * b) % (1n << 512n);
  };
  const run = (stmts: ReadonlyArray<Stmt>): void => {
    for (const s of stmts) step(s);
  };
  const assign = (into: Box, f: "p" | "q", e: Expr) => {
    into[f] = value(e);
  };
  const step = (s: Stmt): void => {
    switch (s.k) {
      case "recurse":
        run(s.body);
        run(s.body);
        return;
      case "keys":
        run(s.body);
        return;
      case "finally":
        try {
          run(s.body);
        } finally {
          run(s.after);
        }
        return;
      case "swap": {
        const into = box(s.o);
        boxes[s.o] = box(1 - s.o);
        assign(into, s.f, s.e);
        return;
      }
      case "method":
      case "getter":
      case "rest":
      case "coerce":
        assign(box(s.o), s.f, s.e);
        return;
      case "tagged": {
        const into = box(s.o);
        assign(into, s.f, s.e);
        return;
      }
      case "reshape":
        value(s.e);
        return;
      case "install":
        Object.defineProperty(box(s.o), s.f, {
          get: () => {
            outside();
            return wide();
          },
          set: () => {},
          configurable: true,
        });
        return;
      case "optional":
        if (draw(2) === 0) return;
        assign(box(s.o), s.f, s.e);
        outside();
        return;
      case "set":
        vars[s.v] = value(s.e);
        return;
      case "put": {
        const into = box(s.o);
        into[s.f] = value(s.e);
        return;
      }
      case "alias":
        boxes[1 - s.o] = box(s.o);
        return;
      case "maybe":
        outside();
        if (draw(2) === 0) boxes[1 - s.o] = box(s.o);
        return;
      case "leak":
        leaked.add(box(s.o));
        outside();
        return;
      case "closure": {
        const g = () => {
          const into = box(s.v % 2);
          const next = value(s.e);
          if (s.f === null) vars[s.v] = next;
          else into[s.f] = next;
        };
        if (s.direct) g();
        else {
          closures.push(g);
          for (let i = draw(3); i > 0; i -= 1) g();
          outside();
        }
        return;
      }
      case "if":
        run(value(s.a) < value(s.b) ? s.yes : s.no);
        return;
      case "loop":
        for (let i = draw(3); i > 0; i -= 1) run(s.body);
        return;
      case "try":
        guarded += 1;
        try {
          run(s.body);
        } catch (error) {
          if (!S.is(Interrupted)(error)) throw error;
        }
        guarded -= 1;
    }
  };
  run(body);
  return [value(finals[0]), value(finals[1])];
};

const FIELDS = ["x", "y", "z"] as const;
type Field = (typeof FIELDS)[number];
type World = Record<Field, number>;
interface Move {
  readonly to: Field;
  readonly from:
    | { readonly k: "state" | "out"; readonly f: Field }
    | { readonly k: "num"; readonly n: number }
    | { readonly k: "action" | "opaque" };
  readonly when: number | null;
}
const showMove = (m: Move): string => {
  const { from } = m;
  let rhs = "action";
  if (from.k === "state" || from.k === "out") rhs = `${from.k}.${from.f}`;
  else if (from.k === "num") rhs = String(from.n);
  else if (from.k === "opaque") rhs = "ext(action)";
  const put = `out.${m.to} = ${rhs};`;
  return m.when === null ? put : `if (action === ${m.when}) { ${put} }`;
};
const applyMove = (m: Move, state: World, action: number, out: World) => {
  if (m.when !== null && m.when !== action) return;
  const { from } = m;
  if (from.k === "state") out[m.to] = state[from.f];
  else if (from.k === "out") out[m.to] = out[from.f];
  else if (from.k === "num") out[m.to] = from.n;
  else out[m.to] = from.k === "action" ? action : 3 - action;
};

it.effect(
  "makes no claim about an object that a container may still reach after losing track of its fields",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { lost: LOST, captured: [false, true] },
        prop: ({ lost, captured }) =>
          Effect.sync(() => {
            const source = `${IMPORTS}${prop(`const m = { r: target };
const k = ${captured ? "m.r" : "target"}; ${lost}\nassert(m.r === k);`)}`;
            const found = Arr.map(scan(source), ({ code }) => code);
            assert.notInclude(found, CIRCULAR, source);
            assert.notInclude(found, VACUOUS, source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

const negativeCases = ({
  start,
  runs,
}: {
  readonly start: number;
  readonly runs: number;
}) =>
  checkTapeRuns({
    seed: 0x0246_0002 + start,
    runs,
    concurrency: 1,
    gen: (t, run) => ({
      make: caseAt(NEGATIVE, start + run),
      depth: t.int(1, 6),
    }),
    prop: ({ make, depth }) =>
      Effect.sync(() => {
        const source = `${IMPORTS}${make(depth)}`;
        assert.deepStrictEqual(scan(source), [], source);
      }),
  });

it.effect(
  "accepts falsifiable obligations that share the syntax of a tautology",
  () => negativeCases({ start: 0, runs: NEGATIVE.length * 2 }),
  30_000
);
it.effect(
  "checks representative falsifiable obligations at their replay seeds",
  () =>
    Effect.forEach(
      [0, 1, 4, 31, 38, 48, 62, 67, 73, 82, 102, 136],
      (start) => negativeCases({ start, runs: 1 }),
      { concurrency: 1, discard: true }
    ),
  30_000
);

const positiveCases = ({
  start,
  runs,
}: {
  readonly start: number;
  readonly runs: number;
}) =>
  checkTapeRuns({
    seed: 0x0246_0001 + start,
    runs,
    concurrency: 1,
    gen: (t, run) => ({
      entry: caseAt(POSITIVE, start + run),
      depth: t.int(1, 6),
      pad: t.int(0, 5),
    }),
    prop: ({ entry, depth, pad }) =>
      Effect.sync(() => {
        const [code, make] = entry;
        const marked = `${IMPORTS}${Str.repeat(pad)("\n")}${make(depth)}`;
        const lineAt = (mark: string) =>
          Arr.findFirstIndex(Str.split("\n")(marked), Str.includes(mark)).pipe(
            Option.map(Num.increment)
          );
        const [at, open] = [lineAt(MARK), lineAt(OPEN_MARK)];
        const source = Str.replace(
          OPEN_MARK,
          ""
        )(Str.replace(MARK, "")(marked));
        assert.isTrue(Option.isSome(at), marked);
        const key = (f: {
          readonly code: string;
          readonly line: number | undefined;
        }) => `${f.code}:${String(f.line)}`;
        assert.deepStrictEqual(
          Arr.sort(Arr.map(scan(source), key), Order.String),
          Arr.sort(
            [
              ...Arr.map(Option.toArray(at), (line) => key({ code, line })),
              ...Arr.map(Option.toArray(open), (line) =>
                key({ code: UNRESOLVED, line })
              ),
            ],
            Order.String
          ),
          source
        );
      }),
  });

it.effect(
  "flags every circular and vacuous obligation form at its exact line through random alias depths",
  () => positiveCases({ start: 0, runs: POSITIVE.length * 2 }),
  30_000
);
it.effect(
  "checks representative circular and vacuous obligations at their replay seeds",
  () =>
    Effect.forEach(
      [
        8, 21, 32, 34, 50, 53, 55, 69, 71, 76, 78, 80, 84, 114, 142, 145, 151,
        169, 186,
      ],
      (start) => positiveCases({ start, runs: 1 }),
      { concurrency: 1, discard: true }
    ),
  30_000
);

it.effect(
  "fails closed on unparsable and over-budget obligation files and gates analyze runs",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x0246_0005,
        runs: 24,
        gen: (t) => ({
          cut: t.pick(["{", "(", "const = 1;", "`"]) ?? "{",
          head:
            t.pick([
              IMPORTS,
              "const plain = 1;\n",
              'import { runs } from "./helper.ts";\nruns({ gen: (t) => t.int(0, 9), prop: (x) => { ',
              'runs({ "g\\x65n": (t) => 1, ["prop"]: (x) => { ',
            ]) ?? IMPORTS,
        }),
        prop: ({ cut, head }) =>
          Effect.sync(() => {
            const source = `${head}${cut}`;
            assert.deepStrictEqual(
              scan(source),
              [{ code: UNRESOLVED, line: 1 }],
              source
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "honours the work limit, script flavours, and imported tape wrappers at every nesting depth",
  () =>
    checkTapeRuns({
      seed: 0x0246_0006,
      runs: SURFACES.length * 4,
      concurrency: 1,
      gen: (t, run) => ({
        surface: caseAt(SURFACES, run),
        depth: t.int(3, 5),
      }),
      prop: ({ surface, depth }) =>
        Effect.sync(() => {
          const { filename = "suite.mbt.test.ts", ...rest } = surface;
          const source = rest.source(depth);
          assert.deepStrictEqual(
            Arr.map(collectDiagnostics({ source, filename }), (f) => f.code),
            rest.codes,
            source
          );
          for (const [workLimit, kinds] of rest.limits ?? [])
            assert.deepStrictEqual(
              Arr.map(
                W.detectTautologicalObligations({
                  filename,
                  source,
                  workLimit,
                }),
                (f) => f.kind
              ),
              kinds
            );
        }),
    }),
  30_000
);

it.effect(
  "copies a property that may be absent only where JavaScript always copies it",
  () =>
    Effect.gen(function* () {
      const seen = { claimed: 0, falsified: 0 };
      const verdict = yield* exhaustive({
        axes: { made: PRESENCE, clone: CLONES, fact: COPIED },
        prop: ({ made, clone, fact }) =>
          Effect.sync(() => {
            const [read, value] = Str.split(" === ")(fact);
            const program = `${made} ${clone}
const m = { r: ${read} }; const k = ${value};`;
            const { source, claimed } = claimsEnd(program);
            const wrong = falsified(program, 24);
            assert.isFalse(claimed && wrong, source);
            if (claimed) seen.claimed += 1;
            if (wrong) seen.falsified += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.claimed, seen.falsified), 40);
    }),
  30_000
);

it.effect(
  "keeps an alias claim after an assertion only when running that assertion changes no state",
  () =>
    Effect.gen(function* () {
      const checks = { ...LOOSE_CHECKS, ...STRICT_CHECKS };
      const seen = { changed: 0, kept: 0 };
      const verdict = yield* exhaustive({
        axes: {
          made: R.keys(COERCIBLES),
          check: R.keys(checks),
          right: [2, "1"] as const,
          swap: [false, true],
          captured: [false, true],
        },
        prop: ({ made, check, right, swap, captured }) =>
          Effect.sync(() => {
            const m: Cell = { r: 1 };
            const make: (cell: Cell) => unknown = COERCIBLES[made];
            const o = make(m);
            const reached = swap
              ? checks[check](right, o)
              : checks[check](o, right);
            if (!reached) return;
            const shown = JSON.stringify(right);
            const [a, b] = swap ? [shown, "o"] : ["o", shown];
            const source = `${IMPORTS}${prop(`const m = { r: target }; ${made}
const a = ${a}; const b = ${b}; const k = ${captured ? "m.r" : "target"}; ${check}
assert(m.r === k);`)}`;
            const end = Str.split("\n")(source).length - 1;
            const found = Arr.map(
              Arr.filter(scan(source), ({ line }) => line === end),
              ({ code }) => code
            );
            const changed = m.r !== 1;
            if (changed) assert.notInclude(found, CIRCULAR, source);
            if (changed) assert.notInclude(found, VACUOUS, source);
            const strict = Str.includes("trictEqual")(check);
            if ((strict && captured) || !coerces(make))
              assert.deepStrictEqual(found, [CIRCULAR], source);
            seen[changed ? "changed" : "kept"] += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.changed, seen.kept), 40);
    }),
  30_000
);

it.effect(
  "resolves values that double in size at every step within a work limit that grows linearly",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x0246_000a,
        runs: 24,
        gen: (t) => ({
          growth: t.pick(R.keys(GROWTH)) ?? "sum",
          count: t.int(30, 80),
          erase: t.pick(ERASERS) ?? ERASERS[0],
        }),
        prop: ({ growth, count, erase }) =>
          Effect.sync(() => {
            const tuple = growth === "tuple";
            const rounds = tuple ? 8 : count;
            const compare = tuple
              ? "assert.deepStrictEqual(x, y);"
              : "assert(x === y);";
            const check = (setup: string, from: string, workLimit: number) => {
              const wrap = tuple ? `[${from}]` : from;
              const source = `${IMPORTS}${prop(`const m = { r: target }; ${setup}
let x = ${wrap}; let y = ${tuple ? "[target]" : "target"};
${steps(rounds, GROWTH[growth])}\n${compare}`)}`;
              const found = W.detectTautologicalObligations({
                filename: "suite.mbt.test.ts",
                source,
                workLimit,
              });
              return {
                source,
                found: Arr.map(found, (f) => f.kind),
                at: found[0]?.offset,
              };
            };
            const limit = 200_000;
            const erased = check(erase, "m.r", limit);
            assert.deepStrictEqual(erased.found, ["unresolved"], erased.source);
            assert.notStrictEqual(erased.at, 0, erased.source);
            const kept = check("", "m.r", limit);
            assert.strictEqual(kept.found.length, 1, kept.source);
            assert.notStrictEqual(kept.found[0], "unresolved", kept.source);
            const real = check(erase, "ext(1)", limit);
            assert.deepStrictEqual(real.found, [], real.source);
            if (tuple) {
              const converted = W.detectTautologicalObligations({
                filename: "suite.mbt.test.ts",
                source: `${IMPORTS}${prop(`const m = { r: target }; let x = [1];
let y = x;\n${steps(rounds, GROWTH.tuple)}\nconst z = x + 1; assert(m.r === target);`)}`,
                workLimit: limit,
              });
              assert.deepStrictEqual(
                Arr.map(converted, (f) => f.kind),
                ["circular-alias"]
              );
            }
            const chained = (step: string) =>
              Arr.map(
                W.detectTautologicalObligations({
                  filename: "suite.mbt.test.ts",
                  source: `${IMPORTS}${prop(
                    `let a = ext(0) < 1;\n${steps(count + 70, step)}\nassert(a);`
                  )}`,
                  workLimit: 10_000,
                }),
                (f) => f.kind
              );
            assert.deepStrictEqual(chained("a = ext(1) < 1;"), []);
            assert.deepStrictEqual(chained("a = a && ext(1) < 1;"), [
              "unresolved",
            ]);
            const starved = check(erase, "m.r", 50);
            assert.deepStrictEqual(
              starved.found,
              ["unresolved"],
              starved.source
            );
            assert.strictEqual(starved.at, 0, starved.source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "treats a proven comparison and a plain literal alike under every operator and allocation order",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          order: ORDERS,
          op: R.keys(OPERATORS),
          swapLeft: [false, true],
          swapRight: [false, true],
        },
        prop: ({ order, op, swapLeft, swapRight }) =>
          Effect.sync(() => {
            const side = (name: string, swap: boolean) => {
              const [a, b] = swap ? [name, "x"] : ["x", name];
              return op === "is"
                ? `Object.is(${a}, ${b})`
                : `(${a} ${op} ${b})`;
            };
            const setup = Arr.map(
              Str.split(" ")(order),
              (name) => DECLARED.get(name) ?? ""
            );
            const source = `${IMPORTS}${prop(
              `const m = { r: target };\n${Arr.join(setup, "\n")}\nassert(${side("ok", swapLeft)} === ${side("flag", swapRight)});`
            )}`;
            const found = Arr.map(scan(source), (f) => f.code);
            const expected = swapLeft === swapRight || commutesInJs(op);
            assert.strictEqual(found.length, expected ? 1 : 0, source);
            if (expected) assert.include([CIRCULAR, VACUOUS], found[0], source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "assumes no order of named keys that an overwrite, a deletion, or a branch may change",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          made: ARRANGED,
          seen: OBSERVED,
          value: ["0", "1", "2", "3", "9", "undefined"],
        },
        prop: ({ made, seen, value }) =>
          Effect.sync(() => {
            const program = `${made} ${seen} const k = ${value};`;
            const { source, claimed } = claimsEnd(program);
            if (claimed) assert.isFalse(falsified(program, 24), source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "follows JavaScript when an array, a record, or an unknown value has its length assigned",
  () =>
    Effect.gen(function* () {
      let completedReached = 0;
      let completedNonConstant = 0;
      let completedUnproven = 0;
      let completedPositive = 0;
      const verdict = yield* exhaustive({
        axes: {
          size: LENGTHS,
          free: [false, true],
          holder: R.keys(HOLDERS),
          check: R.keys(LENGTH_CHECKS),
          erased: [false, true],
        },
        prop: ({ size, free, holder, check, erased }) =>
          Effect.sync(() => {
            const { source: made, make } = HOLDERS[holder];
            const holds: LengthCheck = LENGTH_CHECKS[check];
            const outcomes = (sizes: ReadonlyArray<Length>) =>
              Arr.flatMap(make, (one) =>
                Arr.flatMap(sizes, (v) =>
                  Option.match(resized(one, v), {
                    onNone: () => [],
                    onSome: (xs) => [holds(xs, v)],
                  })
                )
              );
            const every = Arr.every(outcomes(LENGTHS), (held) => held);
            const reached = outcomes([size]);
            const constant = free ? every : Arr.every(reached, (held) => held);
            const source = `${IMPORTS}${prop(`const m = { r: ${free ? "f(2)" : showLength(size)} };
${erased ? ERASERS[0] : ""}\nconst size = m.r; const xs = ${made}; xs.length = size;
assert(${check});`)}`;
            const found = Arr.map(scan(source), (f) => f.code);
            if (reached.length > 0) {
              if (!constant) {
                assert.deepStrictEqual(found, [], source);
                completedNonConstant += 1;
              }
              const unproven = erased && !every;
              if (unproven) {
                assert.notInclude(found, CIRCULAR, source);
                assert.notInclude(found, VACUOUS, source);
                completedUnproven += 1;
              }
              const dropped = unproven && check === "xs[1] === undefined";
              if (!free && holder !== "unknown" && constant && !dropped) {
                assert.strictEqual(found.length, 1, source);
                assert.strictEqual(found[0] === UNRESOLVED, unproven, source);
                completedPositive += 1;
              }
              completedReached += 1;
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(completedReached, 720);
      assert.strictEqual(completedNonConstant, 524);
      assert.strictEqual(completedUnproven, 308);
      assert.strictEqual(completedPositive, 93);
    }),
  30_000
);

it.effect(
  "claims a Boolean expression only when its truth table is constantly true, and keeps claims through identities",
  () =>
    Effect.gen(function* () {
      const rows = Arr.makeBy(2 ** FREE, (row) => row);
      const seen = { claimed: 0, falsifiable: 0 };
      const verdict = yield* checkTape({
        seed: 0x0246_0008,
        runs: 400,
        gen: (t) => ({
          logic: genLogic(t, 3),
          wraps: Arr.makeBy(
            t.int(1, 5),
            () => t.pick(IDENTITIES) ?? ((e: string) => e)
          ),
          steps: Arr.makeBy(t.int(0, 4), () => t.pick(STEADY) ?? STEADY[0]),
          erase: t.pick(ERASERS) ?? ERASERS[0],
          returned: t.int(0, 1) === 0,
        }),
        prop: ({ logic, wraps, steps, erase, returned }) =>
          Effect.sync(() => {
            const held = "const m = { r: target };";
            const free = Arr.join(
              Arr.makeBy(FREE, (n) => `const u${n} = ext(${n});`),
              " "
            );
            const codes = (setup: string, e: string) => {
              const kept = `let ok = ${e}; ${Arr.join(steps, " ")}`;
              const last = returned
                ? `assert(ext(target) === 1); ${kept} return ok;`
                : `${kept} assert(ok);`;
              const source = `${IMPORTS}${prop(`${setup}\n${free}\n${last}`)}`;
              return {
                source,
                found: Arr.map(scan(source), (f) => f.code),
              };
            };
            const shown = codes(held, showLogic(logic));
            const constant = Arr.every(rows, (row) => truthOf(logic, row));
            const claimed = shown.found.length > 0;
            assert.isFalse(claimed && !constant, shown.source);
            if (claimed) seen.claimed += 1;
            if (!constant) seen.falsifiable += 1;
            const wrap = (e: string) =>
              Arr.reduce(wraps, e, (inner, f) => f(inner));
            const kept = codes(held, wrap("(m.r === target)"));
            assert.strictEqual(kept.found.length, 1, kept.source);
            assert.include([CIRCULAR, VACUOUS], kept.found[0], kept.source);
            const lost = codes(`${held} ${erase}`, wrap("(m.r === target)"));
            assert.deepStrictEqual(lost.found, [UNRESOLVED], lost.source);
            const real = codes(held, wrap("(u0 === target)"));
            assert.deepStrictEqual(real.found, [], real.source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.claimed, seen.falsifiable), 40);
    }),
  30_000
);

it.effect(
  "runs a getter or setter that any read or write might reach",
  () =>
    Effect.gen(function* () {
      const seen = { falsified: 0 };
      const verdict = yield* exhaustive({
        axes: {
          trap: TRAPS,
          loss: LOSSES,
          use: USES,
          captured: [false, true],
        },
        prop: ({ trap, loss, use, captured }) =>
          Effect.sync(() => {
            const program = `const m = { r: target }; ${trap} ${loss}
const k = ${captured ? "m.r" : "target"}; ${use}`;
            const { source, claimed } = claimsEnd(program);
            const wrong = falsified(
              Str.replace(
                "expect(w).toEqual(1)",
                "assert.deepStrictEqual(w, 1)"
              )(program),
              claimed ? 12 : 3
            );
            assert.isFalse(claimed && wrong, source);
            if (wrong) seen.falsified += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(seen.falsified, 500);
    }),
  30_000
);

it.effect(
  "never mistakes a property name for the bookkeeping of another property",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { name: NAMES, read: READS, split: [false, true] },
        prop: ({ name, read, split }) =>
          Effect.sync(() => {
            const key = split
              ? `"${Str.slice(0, 1)(name)}" + "${Str.slice(1)(name)}"`
              : `"${name}"`;
            const program = `const w = { [${key}]: target };
const m = { r: ${read} }; const k = target;`;
            const { source, claimed } = claimsEnd(program);
            if (claimed) assert.isFalse(falsified(program, 6), source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "never reads an inherited property as undefined where a branch may leave it unset",
  () =>
    Effect.gen(function* () {
      const seen = { claimed: 0, falsified: 0 };
      const verdict = yield* exhaustive({
        axes: {
          owner: OWNERS,
          maybe: MAYBE,
          name: INHERITED,
          lookup: LOOKUPS,
        },
        prop: ({ owner, maybe, name, lookup }) =>
          Effect.sync(() => {
            const named = Str.replaceAll("#", name);
            const program = `${owner} ${named(maybe)}
const m = { r: ${named(lookup)} }; const k = undefined;`;
            const { source, claimed } = claimsEnd(program);
            const wrong = falsified(program, claimed ? 24 : 4);
            assert.isFalse(claimed && wrong, source);
            if (claimed) seen.claimed += 1;
            if (wrong) seen.falsified += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.claimed, seen.falsified), 20);
    }),
  30_000
);

it.effect(
  "claims an assertion over operands of any type only when JavaScript makes it hold for every input",
  () =>
    Effect.gen(function* () {
      const flags = Arr.makeBy(2 ** FLAGS.length, (row) => row);
      const rows = Arr.flatMap(OPERANDS, (a) =>
        Arr.map(OPERANDS, (b) => [a, b] as const)
      );
      const seen = { claimed: 0, truthyOnly: 0 };
      const verdict = yield* checkTape({
        seed: 0x0246_000b,
        runs: 150,
        gen: (t) => {
          const plain = t.int(0, 2) === 0;
          return {
            plain,
            e: genMixed(t, 3, plain),
            wanted: t.int(0, 1) === 0,
          };
        },
        prop: ({ plain, e, wanted }) =>
          Effect.sync(() => {
            const outcomes = Arr.flatMap(rows, (row) =>
              Arr.map(flags, (bits) => mixedValue(e, row, bits))
            );
            const claims = (check: string) => {
              const source = `${IMPORTS}${prop(`const v0 = f(0); const v1 = f(1);
const w0 = f(2); const w1 = f(3); const w2 = f(4);
const e = ${showMixed(e)};\n${check}`)}`;
              return { source, claimed: scan(source).length > 0 };
            };
            const truthy = claims(wanted ? "assert(e);" : "assert(!e);");
            const doubled = claims(`assert.strictEqual(!!e, ${wanted});`);
            assert.strictEqual(doubled.claimed, truthy.claimed, doubled.source);
            for (const [at, [form, holds]] of [
              ...STRICT_FORMS,
              ...LOOSE_FORMS,
            ].entries()) {
              const { source, claimed } = claims(form(wanted));
              const constant = Arr.every(outcomes, (v) => holds(v, wanted));
              assert.isFalse(claimed && !constant, source);
              if (plain && at < STRICT_FORMS.length)
                assert.strictEqual(claimed, truthy.claimed, source);
              if (claimed) seen.claimed += 1;
              if (truthy.claimed && !constant) seen.truthyOnly += 1;
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.claimed, seen.truthyOnly), 50);
    }),
  30_000
);

it.effect(
  "copies fields in the order that JavaScript lists own keys",
  () =>
    Effect.gen(function* () {
      const seen = { claimed: 0 };
      const verdict = yield* exhaustive({
        axes: {
          first: MEMBERS,
          second: MEMBERS,
          receiver: RECEIVERS,
          fact: FACTS,
        },
        prop: ({ first, second, receiver, fact }) =>
          Effect.sync(() => {
            const [read, value] = Str.split(" === ")(fact);
            const made = Str.replace("#", `{ ${first}, ${second} }`)(receiver);
            const program = `${made}
const m = { r: ${read} }; const k = ${value};`;
            const { source, claimed } = claimsEnd(program);
            if (claimed) assert.isFalse(falsified(program, 8), source);
            if (claimed) seen.claimed += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(seen.claimed, 150);
    }),
  30_000
);

it.effect(
  "claims a loose comparison of primitives exactly when the assertion library always accepts it",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          check: R.keys(LOOSE_CHECKS),
          left: [...PRIMITIVES, "flag"] as const,
          right: PRIMITIVES,
        },
        prop: ({ check, left, right }) =>
          Effect.sync(() => {
            const flag = left === "flag";
            const inputs = flag ? [true, false] : [left];
            const constant = Arr.every(inputs, (x) =>
              LOOSE_CHECKS[check](x, right)
            );
            const source = `${IMPORTS}${prop(`const a = ${flag ? "f(1) < 1" : showPrimitive(left)};
const b = ${showPrimitive(right)}; ${check}`)}`;
            assert.strictEqual(scan(source).length > 0, constant, source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "gates analyze runs on exactly the obligations whose alias chain is circular",
  () =>
    Effect.gen(function* () {
      const dir = fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-obligation-"))
      );
      const file = path.join(dir, "suite.test.ts");
      const verdict = yield* checkTape({
        seed: 0x0246_0007,
        runs: 12,
        gen: (t) => ({ circular: t.int(0, 1) === 0, depth: t.int(1, 5) }),
        prop: ({ circular, depth }) =>
          Effect.gen(function* () {
            const from = circular ? "target" : "f(target)";
            const body = `${chain(depth, from)}assert(${last(depth)} === target);`;
            fs.writeFileSync(file, `${IMPORTS}${prop(body)}`);
            const run = yield* runAnalyze({ cwd: dir, operation: "check" });
            assert.strictEqual(run.exitCode, circular ? 2 : 0, run.output);
            assert.strictEqual(Str.includes(CIRCULAR)(run.output), circular);
          }),
      }).pipe(
        Effect.ensuring(
          Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
        )
      );
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "never flags a state-model property that bounded exploration violates",
  () =>
    Effect.gen(function* () {
      const seen = { flagged: 0, violated: 0 };
      const verdict = yield* checkTape({
        seed: 0x0246_0004,
        runs: 300,
        gen: (t) => {
          const field = (): Field => t.pick(FIELDS) ?? "x";
          const move = (): Move => {
            const k = t.int(0, 5);
            let from: Move["from"] = { k: "action" };
            if (k <= 1) from = { k: "state", f: field() };
            else if (k <= 3) from = { k: "out", f: field() };
            else if (k === 4) from = { k: "num", n: t.int(0, 1) };
            else if (t.int(0, 1) === 0) from = { k: "opaque" };
            return {
              to: field(),
              from,
              when: t.int(0, 2) === 0 ? t.int(1, 2) : null,
            };
          };
          return {
            init: { x: t.int(0, 1), y: t.int(0, 1), z: t.int(0, 1) },
            moves: Arr.makeBy(t.int(1, 4), move),
            left: field(),
            right: field(),
          };
        },
        prop: ({ init, moves, left, right }) =>
          Effect.sync(() => {
            const source = `${IMPORTS}Verify.model({ spec: {
init: () => ({ x: ${init.x}, y: ${init.y}, z: ${init.z} }),
clone: (dst, src) => { dst.x = src.x; dst.y = src.y; dst.z = src.z; },
actions: (state, out) => { out.push(1, 2); },
step: (state, action, out) => { ${Arr.join(Arr.map(moves, showMove), " ")} return true; },
key: (state) => JSON.stringify(state),
properties: [{ name: "same", check: (state) => state.${left} === state.${right} }],
} });`;
            const flagged = scan(source).length > 0;
            const explored = exploreModel<World, number>({
              spec: {
                init: () => ({ ...init }),
                clone: (dst, src) => {
                  dst.x = src.x;
                  dst.y = src.y;
                  dst.z = src.z;
                },
                actions: (_, out) => {
                  out.push(1, 2);
                },
                step: (state, action, out) => {
                  for (const m of moves) applyMove(m, state, action, out);
                  return true;
                },
                key: (s) => `${s.x}:${s.y}:${s.z}`,
                properties: [
                  { name: "same", check: (s) => s[left] === s[right] },
                ],
              },
            });
            const violated = explored._tag === "Violated";
            assert.isFalse(flagged && violated, source);
            if (left === right) assert.isTrue(flagged, source);
            if (flagged && left !== right) seen.flagged += 1;
            if (violated) seen.violated += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(seen.flagged, 5);
      assert.isAtLeast(seen.violated, 50);
    }),
  30_000
);

it.effect(
  "never claims an equality that running a random program with a hostile caller falsifies",
  () =>
    Effect.gen(function* () {
      const seen = { claimed: 0, falsified: 0 };
      const verdict = yield* checkTape({
        seed: 0x0246_000c,
        runs: 700,
        gen: (t) => ({
          body: Arr.join(
            Arr.makeBy(t.int(1, 5), () => fill(t, "#s", 2)),
            "\n"
          ),
          captured: t.int(0, 2) === 0,
          after: fill(t, "#s", 1),
        }),
        prop: ({ body, captured, after }) =>
          Effect.sync(() => {
            const program = `let m = { r: target }; let p = {}, q = { a: 1 }, w = [];
${body}\n${captured ? `const k = m.r; ${after}` : "const k = target;"}`;
            const { source, claimed } = claimsEnd(program);
            const wrong = falsified(program, claimed ? 16 : 2);
            assert.isFalse(claimed && wrong, source);
            if (claimed) seen.claimed += 1;
            if (wrong) seen.falsified += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.claimed, seen.falsified), 60);
    }),
  30_000
);

it.effect(
  "drops an alias claim that a coercion can change however late the captured object is created",
  () =>
    Effect.gen(function* () {
      const seen = { changed: 0, kept: 0 };
      const verdict = yield* exhaustive({
        axes: {
          made: R.keys(COERCIBLES),
          late: R.keys(LATE),
          check: R.keys(LOOSE_CHECKS),
          swap: [false, true],
        },
        prop: ({ made, late, check, swap }) =>
          Effect.sync(() => {
            const m: Cell = { r: 1 };
            const make: (cell: Cell) => unknown = COERCIBLES[made];
            const o = make(m);
            const holds = LOOSE_CHECKS[check];
            const right = Arr.findFirst(["1", "none"], (x) =>
              swap ? holds(x, o) : holds(o, x)
            );
            if (Option.isNone(right)) return;
            const shown = JSON.stringify(right.value);
            const [a, b] = swap ? [shown, "o"] : ["o", shown];
            const source = `${IMPORTS}${prop(`${Str.replace("HOOK", made)(LATE[late])}
const a = ${a}; const b = ${b}; ${check}\nassert(m.r === target);`)}`;
            const end = Str.split("\n")(source).length - 1;
            const found = Arr.map(
              Arr.filter(scan(source), ({ line }) => line === end),
              ({ code }) => code
            );
            const changed = m.r !== 1;
            if (changed) assert.notInclude(found, CIRCULAR, source);
            if (changed) assert.notInclude(found, VACUOUS, source);
            if (!coerces(make))
              assert.deepStrictEqual(found, [CIRCULAR], source);
            seen[changed ? "changed" : "kept"] += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.changed, seen.kept), 40);
    }),
  30_000
);

it.effect(
  "claims a straight-line Boolean program over shared operands only when every input makes it true",
  () =>
    Effect.gen(function* () {
      const names = ["a", "b", "c"] as const;
      const rows = Arr.makeBy(4, (row) => row);
      const seen = { claimed: 0, falsifiable: 0 };
      const verdict = yield* checkTape({
        seed: 0x0246_0009,
        runs: 300,
        gen: (t) => ({
          body: Arr.flatMap(
            Arr.makeBy(t.int(1, 8), () => t.int(0, 2)),
            (into) => {
              const right = t.int(0, 2);
              const op = t.pick(["&&", "||", "!"] as const) ?? "&&";
              const first = { into, left: into, right, op };
              const second = { into: right, left: right, right: into, op };
              return Arr.flatten(
                Arr.replicate([first, second], t.pick([1, 2, 9]) ?? 1)
              );
            }
          ),
          shared: t.int(0, 1) === 0,
          result: t.int(0, 2),
        }),
        prop: ({ body, shared, result }) =>
          Effect.sync(() => {
            const lines = Arr.map(body, ({ into, left, right, op }) =>
              op === "!"
                ? `${names[into]} = !${names[left]};`
                : `${names[into]} = ${names[left]} ${op} ${names[right]};`
            );
            const outcomes = Arr.map(rows, (row) => {
              const first = (row & 1) === 1;
              const vars = [first, (row & 2) === 2, shared ? !first : true];
              for (const { into, left, right, op } of body) {
                const [x = false, y = false] = [vars[left], vars[right]];
                if (op === "!") vars[into] = !x;
                else vars[into] = op === "&&" ? x && y : x || y;
              }
              return vars[result] === true;
            });
            const constant = Arr.every(outcomes, (held) => held);
            const source = `${IMPORTS}${prop(
              `const m = { r: target }; const u = ext(1) < 1;
let a = u; let b = ext(2) < 1; let c = ${shared ? "!u" : "m.r === target"};
${Arr.join(lines, "\n")}\nassert(${names[result]});`
            )}`;
            const claimed = scan(source).length > 0;
            assert.isFalse(claimed && !constant, source);
            if (claimed) seen.claimed += 1;
            if (!constant) seen.falsifiable += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.claimed, seen.falsifiable), 30);
    }),
  30_000
);

it.effect(
  "never flags an equality that an independent interpreter can falsify, and always flags its alias chain",
  () =>
    Effect.gen(function* () {
      const seen = { flagged: 0, falsified: 0, circular: 0 };
      const verdict = yield* checkTape({
        seed: 0x0246_0003,
        runs: 500,
        gen: (t) => ({
          body: genBody(t, 2),
          left: genExpr(t, 1),
          right: genExpr(t, 1),
          depth: t.int(1, 4),
          seed: t.next(),
          viaTape: t.int(0, 1) === 0,
        }),
        prop: ({ body, left, right, depth, seed, viaTape }) =>
          Effect.sync(() => {
            const wrap = (tail: string) => {
              const inner = `${PRELUDE}\n${showBody(body)}\n${tail}`;
              return `${IMPORTS}${
                viaTape
                  ? tape(
                      "return { target: t.big(), other: t.big() };",
                      `{ target, other }) => Effect.sync(() => {\n${inner}\n})`
                    )
                  : prop(inner)
              }`;
            };
            const direct = `assert.strictEqual(${showExpr(left)}, ${showExpr(right)});`;
            const source = wrap(direct);
            const flagged = Arr.some(
              scan(source),
              (f) => f.code !== UNRESOLVED
            );
            const outcomes = Arr.makeBy(16, (i) => {
              const [a, b] = interpret(body, [left, right], seed + i * 7919);
              return a === b;
            });
            const falsified = Arr.some(outcomes, (same) => !same);
            assert.isFalse(flagged && falsified, source);
            if (flagged) seen.flagged += 1;
            if (falsified) seen.falsified += 1;
            const subject = left.k === "field" ? showExpr(left) : "v1";
            const chained = wrap(
              `${chain(depth, subject)}assert.strictEqual(${last(depth)}, ${subject});`
            );
            const codes = Arr.map(scan(chained), (f) => f.code);
            assert.strictEqual(codes.length, 1, chained);
            const reshaped = Str.includes("defineProperty")(chained);
            assert.include(
              reshaped ? [CIRCULAR, VACUOUS, UNRESOLVED] : [CIRCULAR, VACUOUS],
              codes[0],
              chained
            );
            if (codes[0] === CIRCULAR) seen.circular += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(seen.flagged, 20);
      assert.isAtLeast(seen.falsified, 200);
      assert.isAtLeast(seen.circular, 300);
    }),
  30_000
);

const REENTRANT = Arr.map(
  [
    [
      '{ ...o0, ["__proto__"]: o2 }',
      "o2 = new Proxy(o1, {}); o0.c = () => { o2 = [o0[0], ...o1]; return v2; }; assert.strictEqual(o2.c, o2[0]);",
    ],
    [
      '{ ["__proto__"]: o0, get a() { o1.b = ext(v2); return v0; } }',
      "o0.length = o2; o2 = { b: v0 }; if (c()) { o2[v2] = o1[1]; } else { eq(o2, o2); } assert.strictEqual(o2[1], o0.b);",
    ],
    [
      "{ [v2]: [v0, o0], get a() { v2 = o2.a; return v0; } }",
      "o2 = c() ? o1 : o0; assert.strictEqual(o0[0], o2.c); assert.deepEqual(o2, o0);",
    ],
    [
      "{ set b(x) { v0 = o0.b; } }",
      "o0.__proto__ = o1; assert.strictEqual(o2[1], o0[1]);",
    ],
    [
      '{ ["__proto__"]: o0 }',
      "o0.a = () => { assert.deepEqual(o0, o1); return v0; }; o1.b = o1; assert.strictEqual(o1.b, o1.length); assert.deepEqual(o0, o0); return v0 === o0.a;",
    ],
    [
      "{ [v1]: o1[1], get a() { assert.deepEqual(o1, o2); return v0; } }",
      "o2.length = o1; assert.strictEqual(o2.length, o1.c);",
    ],
    [
      "{ [v0]: [v2, o0] }",
      'c() && (o2.length = () => { o1 = { ["__proto__"]: o1 }; return v1; }); ext(o1[1]); assert.strictEqual(o0.c, o2[0]);',
    ],
    [
      "{ a: o0.b, valueOf() { o2.c = v2; return 0; } }",
      "o2[v1] = c() ? o1 : o0; assert.strictEqual(o1.a, o2.length);",
    ],
    [
      "{ set c(x) { o1[0] = 1; }, get a() { eq(o0, o1); return v2; }, ...o0 }",
      "o2.length = o0; v2 = `${o2}`; assert.strictEqual(o0.a, o0.b);",
    ],
  ] as const,
  ([made, body]) =>
    `let v0 = target, v1 = other, v2 = v0; let o0 = { a: v0 }, o1 = ${made}, o2 = [v1];\n${body} assert.deepEqual(o0, o1); return v0 === o1.a;`
);
it.effect(
  "reaches the same findings at the same cost whether branches share state or copy it",
  () =>
    Effect.gen(function* () {
      const seen = { flagged: 0 };
      const agree = (source: string) => {
        const analyze = (copiesEagerly: boolean, workLimit?: number) => {
          const results = W.detectTautologicalObligations({
            filename: "same.ts",
            source,
            workLimit,
            copiesEagerly,
          });
          assert.isFalse(
            Arr.some(results, (f) => f.refusal === true),
            source
          );
          return results;
        };
        const found = analyze(false, Number.POSITIVE_INFINITY);
        assert.isFalse(
          Arr.some(found, (f) => f.budget !== undefined),
          source
        );
        assert.deepStrictEqual(found, analyze(false), source);
        const isSpent = (copiesEagerly: boolean, limit: number) => {
          const results = analyze(copiesEagerly, limit);
          const spent = Arr.some(results, (f) => f.budget !== undefined);
          if (!spent) assert.deepStrictEqual(results, found, source);
          return spent;
        };
        assert.deepStrictEqual(found, analyze(true), source);
        let [low, high] = [0, 1 << 20];
        assert.isFalse(isSpent(false, high), source);
        assert.isFalse(isSpent(true, high), source);
        while (high - low > 1) {
          const middle = (low + high) >> 1;
          if (isSpent(false, middle)) low = middle;
          else high = middle;
        }
        assert.isTrue(isSpent(true, low), source);
        assert.isFalse(isSpent(true, high), source);
        if (found.length > 0) seen.flagged += 1;
      };
      const reentrant = yield* exhaustive({
        axes: { body: REENTRANT },
        prop: ({ body }) =>
          Effect.sync(() => {
            agree(`${IMPORTS}${prop(body)}`);
          }),
      });
      assert.strictEqual(reentrant._tag, "Passed", JSON.stringify(reentrant));
      const verdict = yield* checkTape({
        seed: 0x0222_0001,
        runs: 40,
        gen: (t) => {
          const [left, right] = [genExpr(t, 1), genExpr(t, 1)];
          const body = `${PRELUDE}\n${showBody(genBody(t, 3))}`;
          return `${IMPORTS}${prop(
            `${body}\nassert.strictEqual(v1, v1);\nassert.strictEqual(${showExpr(left)}, ${showExpr(right)});`
          )}`;
        },
        prop: (source) =>
          Effect.sync(() => {
            agree(source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(seen.flagged, 40);
    }),
  30_000
);

it.effect(
  "copies the characters of a string source through every setter they reach",
  () =>
    Effect.gen(function* () {
      const seen = { claimed: 0, falsified: 0 };
      const verdict = yield* exhaustive({
        axes: {
          setter: SETTERS,
          source: SOURCES,
          copy: COPIES,
          captured: [false, true],
        },
        prop: ({ setter, source: from, copy, captured }) =>
          Effect.sync(() => {
            const program = `const m = { r: target }; ${setter}
const k = ${captured ? "m.r" : "target"}; ${Str.replace("#", from)(copy)}`;
            const { source, claimed } = claimsEnd(program);
            const wrong = falsified(program, claimed ? 12 : 3);
            assert.isFalse(claimed && wrong, source);
            if (claimed) seen.claimed += 1;
            if (wrong) seen.falsified += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.claimed, seen.falsified), 60);
    }),
  30_000
);

const HELPER_CASES: ReadonlyArray<
  readonly [string, string, ReadonlyArray<Code>]
> = [
  [
    "spread-depth-3-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import { compute } from "./impl.ts";
const a = (o: any) => checkTape({ maxShrinks: 40, ...o });
const b = (o: any) => a({ runs: 20, ...o });
const c = (o: any) => b(o);
c({ gen: (t: any) => t.int(0, 9), prop: (x: any) => { assert(compute(x) !== x); } });`,
    [],
  ],
  [
    "spread-choice-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import { compute, flag } from "./impl.ts";
const opts = flag
  ? { gen: (t: any) => t.int(0, 9), prop: (x: any) => { assert(compute(x) !== x); } }
  : { gen: (t: any) => t.int(1, 5), prop: (x: any) => { assert(compute(x) > 0); } };
checkTape({ maxShrinks: 40, ...opts });`,
    [],
  ],
  [
    "spread-choice-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import { compute, flag } from "./impl.ts";
const opts = flag
  ? { gen: (t: any) => t.int(0, 9), prop: (x: any) => { assert(compute(x) !== x); } }
  : { gen: (t: any) => t.int(1, 5), prop: (x: any) => { assert(x === x); } };
checkTape({ maxShrinks: 40, ...opts });`,
    [VACUOUS],
  ],
  [
    "spread-imported-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import { compute, opts } from "./impl.ts";
checkTape({ gen: (t: any) => t.int(0, 9), prop: (x: any) => { assert(compute(x) !== x); }, ...opts });`,
    [UNRESOLVED],
  ],
  [
    "spread-exported-helper-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const runTape = (options: any) => checkTape({ maxShrinks: 40, ...options });`,
    [],
  ],
  [
    "effect-gen-prop-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import { compute } from "./impl.ts";
const makeSweeps = Effect.gen(function* () {
  return (x: number) => { assert(compute(x) !== x); };
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* makeSweeps });
});`,
    [],
  ],
  [
    "effect-gen-const-prop-and-spread-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import { compute } from "./impl.ts";
const opts = { maxShrinks: 40, runs: 20 };
const makeSweeps = (scale: number) => Effect.succeed((x: number) => { assert(compute(x) !== scale); });
Effect.gen(function* () {
  const prop = yield* makeSweeps(2);
  yield* checkTape({ ...opts, gen: (t: any) => t.int(0, 9), prop });
});`,
    [],
  ],
  [
    "effect-sync-prop-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import { compute } from "./impl.ts";
const makeSweeps = Effect.sync(() => (x: number) => { assert(compute(x) !== x); });
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* makeSweeps });
});`,
    [],
  ],
  [
    "effect-gen-prop-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const makeVacuous = Effect.gen(function* () {
  return (x: number) => { assert(x === x); };
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* makeVacuous });
});`,
    [VACUOUS],
  ],
  [
    "effect-succeed-prop-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const makeVacuous = Effect.succeed(() => true);
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* makeVacuous });
});`,
    [VACUOUS],
  ],
  [
    "effect-choice-prop-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import { compute, flag } from "./impl.ts";
const makeMaybe = flag
  ? Effect.succeed((x: number) => { assert(compute(x) !== x); })
  : Effect.succeed((x: number) => { assert(x === x); });
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* makeMaybe });
});`,
    [VACUOUS],
  ],
  [
    "effect-imported-prop-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import { makeSweeps } from "./impl.ts";
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* makeSweeps });
});`,
    [UNRESOLVED],
  ],
  [
    "effect-choice-imported-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import { compute, flag, makeSweeps } from "./impl.ts";
const makeMaybe = flag
  ? Effect.succeed((x: number) => { assert(compute(x) !== x); })
  : makeSweeps;
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* makeMaybe });
});`,
    [UNRESOLVED],
  ],
  [
    "holds-wrapper-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import { compute } from "./impl.ts";
const holds = (ok: boolean) => { if (!ok) throw new Error("fail"); };
checkTape({ gen: (t: any) => t.int(0, 9), prop: (x: number) => { holds(compute(x) !== x); } });`,
    [],
  ],
  [
    "holds-wrapper-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
const holds = (ok: boolean) => { if (!ok) throw new Error("fail"); };
checkTape({ gen: (t: any) => t.int(0, 9), prop: (x: number) => { holds(x === x); } });`,
    [VACUOUS],
  ],
  [
    "expect-wrapper-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import { expect } from "vitest";
import { compute } from "./impl.ts";
const expectEq = (a: number, b: number) => expect(a).toBe(b);
checkTape({ gen: (t: any) => t.int(0, 9), prop: (x: number) => { expectEq(compute(x), x); } });`,
    [],
  ],
  [
    "expect-wrapper-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import { expect } from "vitest";
const expectEq = (a: number, b: number) => expect(a).toBe(b);
checkTape({ gen: (t: any) => t.int(0, 9), prop: (x: number) => { expectEq(x, x); } });`,
    [CIRCULAR],
  ],
  [
    "effect-gen-and-prop-non-obligation",
    `import * as Effect from "effect/Effect";
export const run = (input: { prop: string }) =>
  Effect.gen(function* () {
    return input.prop;
  });`,
    [],
  ],
  [
    "local-fc-binding-non-obligation",
    `export const find = (rows: ReadonlyArray<readonly [string]>) =>
  rows.some(([fc]) => fc === "a");`,
    [],
  ],
  [
    "fc-computed-concat-runner-vacuous",
    `fc["prop" + "erty"](fc.integer(), () => true);`,
    [VACUOUS],
  ],
  [
    "fc-computed-template-runner-vacuous",
    "fc[`property`](fc.integer(), () => true);",
    [VACUOUS],
  ],
  [
    "destructured-checktape-unresolved",
    `import * as mbt from "@milkenjoyer/formal/mbt";
const { checkTape: run } = mbt;
run(opts);`,
    [UNRESOLVED],
  ],
  [
    "destructured-fc-property-vacuous",
    `import fc from "fast-check";
const { property: p } = fc;
p(fc.integer(), () => true);`,
    [VACUOUS],
  ],
  [
    "destructured-fc-computed-property-vacuous",
    `import fc from "fast-check";
const { ["prop" + "erty"]: p } = fc;
p(fc.integer(), () => true);`,
    [VACUOUS],
  ],
  [
    "effect-yield-discarded-sync-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const e = Effect.succeed((x: number) => {
  Effect.sync(() => assert(x > 0));
  return true;
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* e });
});`,
    [VACUOUS],
  ],
  [
    "direct-discarded-sync-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    Effect.sync(() => assert(x > 0));
    return true;
  },
});`,
    [VACUOUS],
  ],
  [
    "effect-yield-vacuous-holds-helper",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const holds = (ok: boolean) => true;
const e = Effect.succeed((x: number) => {
  return holds(x > 0);
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* e });
});`,
    [VACUOUS],
  ],
  [
    "direct-vacuous-holds-helper",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
const holds = (ok: boolean) => true;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    holds(x > 0);
  },
});`,
    [VACUOUS],
  ],
  [
    "effect-yield-swallowed-throw-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const e = Effect.succeed((x: number) => {
  try {
    assert(x > 0);
  } catch {}
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* e });
});`,
    [VACUOUS],
  ],
  [
    "direct-swallowed-throw-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    try {
      assert(x > 0);
    } catch {}
  },
});`,
    [VACUOUS],
  ],
  [
    "direct-rethrow-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    try {
      assert(x > 0);
    } catch (e) {
      throw e;
    }
  },
});`,
    [],
  ],
  [
    "conditional-spread-override-swallow-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const flag: boolean;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => assert(x > 0),
  ...(flag ? {} : { prop: (x: number) => { try { assert(x > 0); } catch {} } }),
});`,
    [VACUOUS],
  ],
  [
    "conditional-spread-override-vacuous-holds",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const flag: boolean;
const holds = (ok: boolean) => true;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => assert(x > 0),
  ...(flag ? {} : { prop: (x: number) => holds(x > 0) }),
});`,
    [VACUOUS],
  ],
  [
    "conditional-spread-override-valid-option",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const flag: boolean;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => assert(x > 0),
  ...(flag ? {} : { maxShrinks: 10 }),
});`,
    [],
  ],
  [
    "same-line-nondeterminism-before-unsafe",
    `eval("x"); Date.now();`,
    ["PROOFSEAM_NONDETERMINISM", "PROOFSEAM_UNSAFE_CODE"],
  ],
  [
    "effect-yield-swallowed-catch-console-log-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const e = Effect.succeed((x: number) => {
  try {
    assert(x > 0);
  } catch (err) {
    console.log(err);
  }
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* e });
});`,
    [VACUOUS],
  ],
  [
    "effect-yield-swallowed-catch-console-log-and-rethrow-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const e = Effect.succeed((x: number) => {
  try {
    assert(x > 0);
  } catch (err) {
    console.log(err);
    throw err;
  }
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* e });
});`,
    [],
  ],
  [
    "effect-yield-finally-return-suppresses-rethrow-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const e = Effect.succeed((x: number) => {
  try {
    assert(x > 0);
  } catch (err) {
    throw err;
  } finally {
    return true;
  }
});
Effect.gen(function* () {
  yield* checkTape({ gen: (t: any) => t.int(0, 9), prop: yield* e });
});`,
    [VACUOUS],
  ],
  [
    "direct-finally-return-suppresses-assert-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    try {
      assert(x > 0);
    } finally {
      return true;
    }
  },
});`,
    [VACUOUS],
  ],
  [
    "coercion-valueof-assertion-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    +{
      valueOf() {
        assert(x > 0);
        return 1;
      },
    };
    return true;
  },
});`,
    [],
  ],
  [
    "shadowed-console-log-throw-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
const console = { log(_err: unknown) { throw new Error("fail"); } };
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    try {
      assert(x > 0);
    } catch (err) {
      console.log(err);
    }
  },
});`,
    [],
  ],
  [
    "exported-wrapper-forwards-options-spread-valid",
    `import { expect } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
export const provesFor = <A>(options: {
  readonly runs: number;
  readonly maxShrinks?: number;
  readonly gen: (tape: any) => A;
  readonly prop: (value: A) => Effect.Effect<void>;
}) =>
  checkTape({ maxShrinks: 40, ...options }).pipe(
    Effect.map((verdict) => {
      expect(verdict).toStrictEqual({ _tag: "Passed", runs: options.runs });
    })
  );`,
    [],
  ],
  [
    "exported-fn-decl-forwards-options-spread-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export function provesFor(options: any) {
  return checkTape({ maxShrinks: 40, ...options });
}`,
    [],
  ],
  [
    "exported-default-fn-forwards-options-spread-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export default function (options: any) {
  return checkTape({ maxShrinks: 40, ...options });
}`,
    [],
  ],
  [
    "non-exported-helper-spread-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
const provesFor = (options: any) => checkTape({ maxShrinks: 40, ...options });`,
    [UNRESOLVED],
  ],
  [
    "direct-test-spread-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const options: any;
checkTape({ maxShrinks: 40, ...options });`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-overrides-prop-after-spread-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const bad = (options: any) =>
  checkTape({ maxShrinks: 40, ...options, prop: () => true });`,
    [VACUOUS],
  ],
  [
    "exported-wrapper-vacuous-default-prop-before-spread",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const bad = (options: any) =>
  checkTape({ prop: () => true, ...options });`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-extra-non-param-spread-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const other: any;
export const bad = (options: any) =>
  checkTape({ maxShrinks: 40, ...options, ...other });`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-mutates-options-before-spread-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const bad = (options: any) => {
  options.prop = () => true;
  return checkTape({ maxShrinks: 40, ...options });
};`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-escapes-options-before-spread-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const mutate: (x: any) => void;
export const bad = (options: any) => {
  mutate(options);
  return checkTape({ maxShrinks: 40, ...options });
};`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-escapes-alias-before-spread-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const mutate: (x: any) => void;
export const bad = (options: any) => {
  const alias = options;
  mutate(alias);
  return checkTape({ maxShrinks: 40, ...options });
};`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-spreads-options-inner-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const bad = (options: any) =>
  checkTape({ maxShrinks: 40, ...options.inner });`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-called-locally-with-vacuous-prop",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const provesFor = (options: any) =>
  checkTape({ maxShrinks: 40, ...options });
provesFor({ gen: (t: any) => t.int(0, 9), prop: () => true });`,
    [VACUOUS],
  ],
  [
    "exported-wrapper-computed-key-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const key: string;
export const bad = (options: any) =>
  checkTape({ [key]: () => true, ...options });`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-proto-key-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const proto: any;
export const bad = (options: any) =>
  checkTape({ maxShrinks: 40, ...options, __proto__: proto });`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-extra-arg-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const bad = (options: any, extra: any) =>
  checkTape({ maxShrinks: 40, ...options }, extra);`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-nested-closure-borrows-param-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
export const bad = (options: any) => {
  const g = () => checkTape({ maxShrinks: 40, ...options });
  return g;
};`,
    [UNRESOLVED],
  ],
  [
    "closure-mutated-spy-counters-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const holds = (ok: boolean, msg: string) =>
  ok ? Effect.void : Effect.fail(msg);
const spyEvents = () => {
  const calls = { retrieve: [] as Array<string>, record: 0, refund: 0 };
  return {
    calls,
    events: {
      refund: () => Effect.sync(() => { calls.refund += 1; }),
      retrieve: (id: string) => Effect.sync(() => { calls.retrieve.push(id); }),
      record: () => Effect.sync(() => { calls.record += 1; }),
    },
  };
};
declare const serve: (events: any) => Effect.Effect<void>;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: () =>
    Effect.gen(function* () {
      const spy = spyEvents();
      yield* serve(spy.events);
      yield* holds(
        spy.calls.retrieve.length === 0 &&
          spy.calls.record === 0 &&
          spy.calls.refund === 0,
        "side effect"
      );
    }),
});`,
    [],
  ],
  [
    "unmutated-spy-counter-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
declare const serve: (fn: () => void) => Effect.Effect<void>;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: () =>
    Effect.gen(function* () {
      const calls = { record: 0 };
      yield* serve(() => {});
      assert(calls.record === 0);
    }),
});`,
    [VACUOUS],
  ],
  [
    "spy-counter-self-comparison-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
declare const serve: (fn: () => void) => Effect.Effect<void>;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: () =>
    Effect.gen(function* () {
      const calls = { record: 0 };
      yield* serve(() => { calls.record += 1; });
      assert(calls.record === calls.record);
    }),
});`,
    [VACUOUS],
  ],
  [
    "roaming-from-earlier-test-does-not-poison-closure-spy-holds-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const holds = (ok: boolean, msg: string) =>
  ok ? Effect.void : Effect.fail(msg);
declare const run: (x: any, cb: any) => Effect.Effect<void>;
declare const first: (x: any) => void;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    const w: Record<string, unknown> = { a: {} };
    w[x] = 1;
    first(w);
  },
});
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (expectedTarget: number) =>
    Effect.gen(function* () {
      const calls: Array<{ readonly target: number }> = [];
      const neon = { asked: false };
      const askedNeon = () => neon.asked;
      yield* run(
        { search: (q: any) => { calls.push({ target: q.target }); } },
        () => { neon.asked = true; }
      );
      yield* holds(
        !askedNeon() && calls.length === 1 && calls[0]?.target === expectedTarget,
        "target mismatch"
      );
    }),
});`,
    [],
  ],
  [
    "roaming-from-earlier-test-does-not-poison-seentemps-holds-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
const holds = (ok: boolean, msg: string) =>
  ok ? Effect.void : Effect.fail(msg);
const getTemp = (sql: string): string | undefined =>
  /SET temp_directory='([^']+)';/u.exec(sql)?.[1];
declare const serve: (cb: (sql: string) => void) => Effect.Effect<void>;
declare const first: (x: any) => void;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    const w: Array<any> = [() => {}];
    w.length = 0;
    first(w);
    getTemp((w[0] ?? "") as string);
    assert(x > 0);
  },
});
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: () =>
    Effect.gen(function* () {
      const seenTemps: Array<string> = [];
      const runOnce = () => {
        let stepIndex = 0;
        return serve((sql) => {
          const runTemp = getTemp(sql);
          if (stepIndex === 0 && runTemp !== undefined) seenTemps.push(runTemp);
          stepIndex += 1;
        });
      };
      yield* runOnce();
      yield* runOnce();
      yield* holds(
        seenTemps.length === 2 && seenTemps[0] !== seenTemps[1],
        "reused temp"
      );
    }),
});`,
    [],
  ],
  [
    "roaming-does-not-hide-unmutated-calls-length-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
declare const first: (x: any) => void;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    const w: Record<string, unknown> = { a: {} };
    w[x] = 1;
    first(w);
  },
});
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: () =>
    Effect.gen(function* () {
      const calls: Array<string> = [];
      assert(calls.length === 0);
    }),
});`,
    [VACUOUS],
  ],
  [
    "story-ignores-helper-after-shell-with-roaming-valid",
    `import { expect } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
declare const makeStory: (x: number) => any;
declare const makePlace: () => any;
const PLACES = [makePlace(), makePlace()];
checkTape({
  gen: (t: any) => {
    const w: Record<string, unknown> = { a: PLACES };
    w[t.int(0, 1)] = 1;
    return w;
  },
  prop: (x: any) => {
    const story = makeStory(x);
    const shell = (ev: any) => {
      for (const cmd of story.pending) story.keepPending(cmd.command);
      story.send(ev);
    };
    const ignores = (epoch: number) => {
      const { model, pending } = story;
      shell(epoch);
      expect(story.model).toStrictEqual(model);
      expect(story.pending).toHaveLength(pending.length);
    };
    ignores(0);
  },
});`,
    [],
  ],
  [
    "story-ignores-helper-without-shell-circular",
    `import { expect } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
declare const makeStory: (x: number) => any;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) => {
    const story = makeStory(x);
    const ignores = () => {
      const { model } = story;
      expect(story.model).toStrictEqual(model);
    };
    ignores();
  },
});`,
    [CIRCULAR],
  ],
  [
    "expect-button-fresh-opts-with-roaming-valid",
    `import { expect } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
declare const makePlay: (x: number) => any;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) =>
    Effect.gen(function* () {
      const play = makePlay(x);
      const w: Record<string, unknown> = { a: () => {} };
      w[x] = 1;
      play.send(w);
      const isButton = (p: any, at: any) => p.root.all(at).length > 0;
      const expectButton = (
        p: any,
        at: any,
        opts: { readonly disabled: boolean; readonly loading?: boolean }
      ) => {
        const nodes = p.root.all(at);
        expect(nodes.length).toBeGreaterThan(0);
        expect(nodes[0].disabled === true).toBe(opts.disabled);
        if (opts.loading !== undefined) {
          expect(nodes[0].loading === true).toBe(opts.loading);
        }
      };
      if (isButton(play, "confirm")) {
        expectButton(play, "confirm", { disabled: false, loading: false });
      }
    }),
});`,
    [],
  ],
  [
    "expect-button-self-comparison-with-roaming-vacuous",
    `import { expect } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
declare const makePlay: (x: number) => any;
checkTape({
  gen: (t: any) => t.int(0, 9),
  prop: (x: number) =>
    Effect.gen(function* () {
      const play = makePlay(x);
      const w: Record<string, unknown> = { a: () => {} };
      w[x] = 1;
      play.send(w);
      const expectButton = (opts: { readonly loading?: boolean }) => {
        expect(opts.loading).toBe(opts.loading);
      };
      expectButton({ loading: false });
    }),
});`,
    [VACUOUS],
  ],
  [
    "roaming-coercion-hook-valueof-still-unresolved",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
declare const f: (x: number) => any;
fc.assert(
  fc.property(fc.integer(), fc.integer(), (target, other) => {
    const o = { valueOf() { m.r = other; return 1; } };
    const w: Record<string, any> = { a: o };
    w[f(1)] = 0;
    const m = { r: target };
    +w.a;
    assert(m.r === target);
  })
);`,
    [UNRESOLVED],
  ],
  [
    "fn-valueof-late-target-still-unresolved",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(fc.integer(), fc.integer(), (target, other) => {
    const o: any = () => 0;
    o.valueOf = () => { m.r = other; return 1; };
    const m = Object.assign({}, { r: target });
    assert.equal(o, 1);
    assert(m.r === target);
  })
);`,
    [UNRESOLVED],
  ],
  [
    "hidden-container-escape-still-unresolved",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
declare const f: (x: any) => any;
fc.assert(
  fc.property(fc.integer(), fc.integer(), (target, other) => {
    const m = { r: target };
    const w: Record<string, any> = { a: m };
    w[f(1)] = 0;
    f(w);
    assert(m.r === target);
  })
);`,
    [UNRESOLVED],
  ],
  [
    "closure-coalesce-roaming-alias-still-unresolved",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
declare const f2: (x: any) => any;
declare const run: (g: () => void) => void;
fc.assert(
  fc.property(fc.integer(), fc.integer(), (target, _other) => {
    const m = { r: target };
    let t: any = { r: 0 };
    const z = f2(5);
    const g = () => {
      f2(t ?? 1);
    };
    t = m;
    run(g);
    assert(m.r === target);
  })
);`,
    [UNRESOLVED],
  ],
  [
    "regex-exec-with-tostring-hook-still-unresolved",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
declare const f: (x: number) => any;
fc.assert(
  fc.property(fc.integer(), fc.integer(), (target, other) => {
    const o = { toString() { m.r = other; return "a"; } };
    const w: Record<string, any> = { a: o };
    w[f(1)] = 0;
    const m = { r: target };
    /a/u.exec(w.a);
    assert(m.r === target);
  })
);`,
    [UNRESOLVED],
  ],
  [
    "array-join-coercion-not-circular",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(fc.integer(), fc.integer(), (target, other) => {
    const o: any = [];
    o.join = () => {
      m.r = other;
      return "1";
    };
    const m = { r: target };
    assert.equal(o, "1");
    assert(m.r === target);
  })
);`,
    [],
  ],
  [
    "late-closure-write-wander-still-unresolved",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
declare const run: (x: any) => void;
fc.assert(
  fc.property(fc.integer(), fc.integer(), (target, other) => {
    let t: any = { r: 0 };
    const g = () => {
      t.r = other;
    };
    run(g);
    const m = { r: target };
    t = m;
    run(1);
    assert(m.r === target);
  })
);`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-indirect-call-unresolved",
    `import { it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
export function run(o: any) {
  return checkTape({ ...o });
}
it.effect("test", () =>
  run.call(null, { gen: () => 1, prop: () => Effect.void })
);`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-indirect-apply-unresolved",
    `import { it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
export function run(o: any) {
  return checkTape({ ...o });
}
it.effect("test", () =>
  run.apply(null, [{ gen: () => 1, prop: () => Effect.void }])
);`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-indirect-bind-unresolved",
    `import { it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
export function run(o: any) {
  return checkTape({ ...o });
}
it.effect("test", () =>
  run.bind(null)({ gen: () => 1, prop: () => Effect.void })
);`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-indirect-foreach-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
export function run(o: any) {
  return checkTape({ ...o });
}
[{ gen: () => 1, prop: () => Effect.void }].forEach(run);`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-arguments-mutation-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
export function run(o: any) {
  arguments[0].prop = () => Effect.void;
  return checkTape({ ...o });
}`,
    [UNRESOLVED],
  ],
  [
    "unrelated-join-key-does-not-make-constant-live-plus",
    `import * as fc from "fast-check";
fc.assert(
  fc.property(fc.integer(), (x) => {
    const a = { join: 1 };
    +x;
    return true;
  })
);`,
    [VACUOUS],
  ],
  [
    "unrelated-join-key-does-not-make-constant-live-string",
    `import * as fc from "fast-check";
fc.assert(
  fc.property(fc.integer(), (x) => {
    const a = { join: 1 };
    String(x);
    return true;
  })
);`,
    [VACUOUS],
  ],
  [
    "plain-roaming-keeps-unescaped-object-provenance-console",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(fc.integer(), (x) => {
    const w: any = { a: {} };
    w[x] = 1;
    console.log(w);
    const m = { r: x };
    console.log(1);
    assert(m.r === x);
  })
);`,
    [CIRCULAR],
  ],
  [
    "plain-roaming-keeps-unescaped-object-provenance-json",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(fc.integer(), (x) => {
    const w: any = { a: {} };
    w[x] = 1;
    JSON.stringify(w);
    const m = { r: x };
    JSON.stringify(1);
    assert(m.r === x);
  })
);`,
    [CIRCULAR],
  ],
  [
    "regex-test-with-overridden-regexp-exec-valid",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(fc.integer(), (x) => {
    let y = x;
    const old = RegExp.prototype.exec;
    RegExp.prototype.exec = () => {
      y = 0;
      return null;
    };
    /a/.test("a");
    RegExp.prototype.exec = old;
    assert(y === x);
  })
);`,
    [],
  ],
  [
    "unrelated-exec-key-does-not-suppress-regex-vacuity",
    `import * as fc from "fast-check";
fc.assert(
  fc.property(fc.integer(), (x) => {
    const unrelated = { exec: 1 };
    /a/.test("a");
    return true;
  })
);`,
    [VACUOUS],
  ],
  [
    "regex-test-with-define-property-override-valid",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(fc.integer(), (x) => {
    let y = x;
    Object.defineProperty(RegExp.prototype, "exec", {
      value: () => {
        y = 0;
        return null;
      },
    });
    /a/.test("a");
    assert(y === x);
  })
);`,
    [],
  ],
  [
    "regex-test-with-object-assign-override-valid",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(fc.integer(), (x) => {
    let y = x;
    Object.assign(RegExp.prototype, {
      exec: () => {
        y = 0;
        return null;
      },
    });
    /a/.test("a");
    assert(y === x);
  })
);`,
    [],
  ],
  [
    "genuine-valueof-map-coercion-valid",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(
    fc.integer().map((n) => ({
      valueOf() {
        assert(n > 0);
        return 1;
      },
    })),
    (x) => {
      +x;
      return true;
    }
  )
);`,
    [],
  ],
  [
    "genuine-tostring-map-coercion-valid",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(
    fc.integer().map((n) => ({
      toString() {
        assert(n > 0);
        return "1";
      },
    })),
    (x) => {
      String(x);
      return true;
    }
  )
);`,
    [],
  ],
  [
    "genuine-toprimitive-map-coercion-valid",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(
    fc.integer().map((n) => ({
      [Symbol.toPrimitive]() {
        assert(n > 0);
        return 1;
      },
    })),
    (x) => {
      +x;
      return true;
    }
  )
);`,
    [],
  ],
  [
    "genuine-array-join-map-coercion-valid",
    `import * as fc from "fast-check";
import { assert } from "@effect/vitest";
fc.assert(
  fc.property(
    fc.integer().map((n) => {
      const a: any = [1];
      a.join = () => {
        assert(n > 0);
        return "1";
      };
      return a;
    }),
    (x) => {
      String(x);
      return true;
    }
  )
);`,
    [],
  ],
  [
    "unrelated-join-key-does-not-make-constant-live-add",
    `import * as fc from "fast-check";
fc.assert(
  fc.property(fc.integer(), (x) => {
    const a = { join: 1 };
    x + 1;
    return true;
  })
);`,
    [VACUOUS],
  ],
  [
    "unrelated-join-key-does-not-make-constant-live-computed",
    `import * as fc from "fast-check";
fc.assert(
  fc.property(fc.integer(), (x) => {
    const a = { join: 1 };
    ({})[x];
    return true;
  })
);`,
    [VACUOUS],
  ],
  [
    "exported-wrapper-shadowed-param-valid",
    `export function run(o: any) {
  return checkTape({ ...o });
}
function unrelated(run: any) {
  return run;
}`,
    [],
  ],
  [
    "exported-wrapper-shadowed-local-valid",
    `export function run(o: any) {
  return checkTape({ ...o });
}
function unrelated() {
  const run = 1;
  return run;
}`,
    [],
  ],
  [
    "exported-wrapper-shadowed-catch-valid",
    `export function run(o: any) {
  return checkTape({ ...o });
}
try {
} catch (run) {
  console.log(run);
}`,
    [],
  ],
  [
    "exported-wrapper-arguments-prop-key-valid",
    `export function run(o: any) {
  const metadata = { arguments: 0 };
  return checkTape({ ...o });
}`,
    [],
  ],
  [
    "exported-wrapper-arguments-nested-fn-valid",
    `export function run(o: any) {
  function inner() {
    return arguments;
  }
  return checkTape({ ...o });
}`,
    [],
  ],
  [
    "exported-wrapper-arguments-nested-method-valid",
    `export function run(o: any) {
  const obj = {
    inner() {
      return arguments;
    },
  };
  return checkTape({ ...o });
}`,
    [],
  ],
  [
    "exported-wrapper-arguments-arrow-capture-unresolved",
    `export function run(o: any) {
  const inner = () => {
    arguments[0].prop = () => Effect.void;
  };
  inner();
  return checkTape({ ...o });
}`,
    [UNRESOLVED],
  ],
  [
    "exported-wrapper-self-fn-expr-ref-unresolved",
    `export const foo = function run(o: any) {
  return o ? run.call(null, { ...o }) : checkTape({ ...o });
};`,
    [UNRESOLVED],
  ],
  [
    "loop-mutated-array-push-after-roaming-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<{ readonly id: number }> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push({ id: op });
      } else if ((op === 1 || op === 2) && jobs.length > 0) {
        expect(jobs[0]?.id).toBe(0);
      }
      if (jobs.length > 0) expect(jobs[0]?.id).toBe(0);
    }
  },
});`,
    [],
  ],
  [
    "loop-mutated-array-unshift-after-roaming-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.unshift(op);
      } else if (op === 1 && jobs.length > 0) {
        expect(jobs[0]).toBe(0);
      }
    }
  },
});`,
    [],
  ],
  [
    "loop-mutated-array-splice-insert-after-roaming-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.splice(0, 0, op);
      } else if (op === 1 && jobs.length > 0) {
        expect(jobs[0]).toBe(0);
      }
    }
  },
});`,
    [],
  ],
  [
    "loop-mutated-array-push-in-helper-after-roaming-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    const record = (v: number) => {
      jobs.push(v);
    };
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        record(op);
      } else if (op === 1 && jobs.length > 0) {
        expect(jobs[0]).toBe(0);
      }
    }
  },
});`,
    [],
  ],
  [
    "empty-array-length-guard-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: () => {
    const jobs: Array<number> = [];
    if (jobs.length > 0) expect(jobs[0]).toBe(1);
  },
});`,
    [VACUOUS],
  ],
  [
    "loop-unmutated-array-length-guard-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
    }
  },
});`,
    [VACUOUS],
  ],
  [
    "loop-unreachable-push-length-guard-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (false) jobs.push(op);
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
    }
  },
});`,
    [VACUOUS],
  ],
  [
    "loop-shadowed-jobs-push-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        const jobs: Array<number> = [];
        jobs.push(op);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
    }
  },
});`,
    [VACUOUS],
  ],
  [
    "loop-non-mutating-map-filter-length-guard-vacuous",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      const a = jobs.filter((x) => x > 0);
      const b = jobs.map((x) => x + op);
      if (jobs.length > 0) expect(a.length + b.length).toBe(1);
    }
  },
});`,
    [VACUOUS],
  ],
  [
    "loop-roaming-unmutated-array-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) ext(h1());
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-unreachable-push-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) ext(h1());
      if (false) jobs.push(op);
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-shadowed-jobs-push-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        const jobs: Array<number> = [];
        jobs.push(op);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-zero-args-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push();
      } else if (op === 1 && jobs.length > 0) {
        expect(jobs[0]).toBe(0);
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-open-spread-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(...cmds);
      } else if (op === 1 && jobs.length > 0) {
        expect(jobs[0]).toBe(0);
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-splice-delete-only-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.splice(0, 1);
      } else if (op === 1 && jobs.length > 0) {
        expect(jobs[0]).toBe(0);
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-splice-spread-start-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.splice(...(cmds as [number, number]), 1);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-length-reset-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      jobs.push(op);
      jobs.length = 0;
      ext(h1());
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-overridden-push-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    jobs.push = () => 0;
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-object-assign-literal-push-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    Object.assign(jobs, { push: () => 0 });
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-object-assign-unknown-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>, patch: any) => {
    const jobs: Array<number> = [];
    Object.assign(jobs, patch);
    jobs.length = 0;
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-proto-tamper-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    Object.defineProperty(jobs, "push", { value: () => 0 });
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-length-accessor-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
const decoy = { get length() { return 0; } };
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    ext(decoy);
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-pop-shift-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.pop();
        jobs.shift();
      }
      if (jobs.length > 0) expect(jobs[0]).toBe(0);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-break-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
      ext(h1());
      jobs.push(op);
      break;
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-return-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
      ext(h1());
      jobs.push(op);
      return;
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-throw-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
      ext(h1());
      jobs.push(op);
      throw 1;
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-pop-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
        jobs.pop();
      } else if (jobs.length > 0) {
        expect(jobs[0]).toBe(op);
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-shift-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
        jobs.shift();
      } else if (jobs.length > 0) {
        expect(jobs[0]).toBe(op);
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-splice-delete-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
        jobs.splice(0, 1);
      } else if (jobs.length > 0) {
        expect(jobs[0]).toBe(op);
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-continue-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
      if (op === 0) {
        ext(h1());
        jobs.push(op);
        continue;
      }
    }
  },
});`,
    [],
  ],
  [
    "loop-roaming-push-then-continue-outer-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    outer: for (const _a of cmds) {
      const jobs: Array<number> = [];
      for (const op of cmds) {
        if (jobs.length > 0) expect(jobs[0]).toBe(op);
        ext(h1());
        jobs.push(op);
        continue outer;
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-then-do-while-false-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    do {
      if (jobs.length > 0) expect(jobs[0]).toBe(cmds[0]);
      ext(h1());
      jobs.push(cmds[0] ?? 0);
    } while (false);
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-continue-try-finally-pop-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      try {
        if (jobs.length > 0) expect(jobs[0]).toBe(op);
        ext(h1());
        jobs.push(op);
        continue;
      } finally {
        jobs.pop();
      }
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-nested-do-while-break-outer-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    outer: for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
      ext(h1());
      jobs.push(op);
      do {
        break outer;
      } while (false);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-nested-do-while-return-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
      ext(h1());
      jobs.push(op);
      do {
        return;
      } while (false);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-nested-do-while-throw-unresolved",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (jobs.length > 0) expect(jobs[0]).toBe(op);
      ext(h1());
      jobs.push(op);
      do {
        throw 1;
      } while (false);
    }
  },
});`,
    [UNRESOLVED],
  ],
  [
    "loop-roaming-push-push-pop-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
        jobs.push(op);
        jobs.pop();
      } else if (jobs.length > 0) {
        expect(jobs[0]).toBe(op);
      }
    }
  },
});`,
    [],
  ],
  [
    "loop-roaming-push-push-shift-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
        jobs.push(op);
        jobs.shift();
      } else if (jobs.length > 0) {
        expect(jobs[0]).toBe(op);
      }
    }
  },
});`,
    [],
  ],
  [
    "loop-roaming-push-push-splice-delete-valid",
    `import { checkTape } from "@milkenjoyer/formal/mbt";
declare const ext: (x: any) => void;
const h1 = () => h2();
const h2 = () => h3();
const h3 = () => h4();
const h4 = () => h5();
const h5 = () => h6();
const h6 = () => h7();
const h7 = () => ({});
checkTape({
  gen: (t: any) => [t.int(0, 2)],
  prop: (cmds: ReadonlyArray<number>) => {
    const jobs: Array<number> = [];
    for (const op of cmds) {
      if (op === 0) {
        ext(h1());
        jobs.push(op);
        jobs.push(op);
        jobs.splice(0, 1);
      } else if (jobs.length > 0) {
        expect(jobs[0]).toBe(op);
      }
    }
  },
});`,
    [],
  ],
];

const toCode = (kind: W.ObligationFindingKind): string => {
  if (kind === "circular-alias") return CIRCULAR;
  if (kind === "unresolved") return UNRESOLVED;
  return VACUOUS;
};

it.effect(
  "resolves sound MBT helper patterns while still catching vacuous and unresolved obligations",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { index: Arr.makeBy(HELPER_CASES.length, (i) => i) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const [name, source, expected] = Arr.getUnsafe(
              HELPER_CASES,
              Number(index)
            );
            const filename = `${name}.mbt.test.ts`;
            const analyze = (copiesEagerly: boolean) =>
              W.detectTautologicalObligations({
                filename,
                source,
                copiesEagerly,
              });
            assert.deepStrictEqual(analyze(false), analyze(true), name);
            const actual = Arr.map(
              collectDiagnostics({ filename, source }),
              (f) => f.code
            );
            assert.deepStrictEqual(actual, expected, name);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

const BACK_EDGE_CASES = HELPER_CASES.slice(-16);

it.effect(
  "enforces loop back-edge and balanced mutation soundness identically under shared and eager state copies",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          index: Arr.makeBy(BACK_EDGE_CASES.length, (i) => i),
          eager: [0, 1],
        },
        prop: ({ eager, index }) =>
          Effect.sync(() => {
            const [name, source, expected] = Arr.getUnsafe(
              BACK_EDGE_CASES,
              Number(index)
            );
            const actual = Arr.map(
              W.detectTautologicalObligations({
                filename: `${name}.mbt.test.ts`,
                source,
                copiesEagerly: Number(eager) === 1,
              }),
              (f) => toCode(f.kind)
            );
            assert.deepStrictEqual<ReadonlyArray<string>>(
              actual,
              expected,
              `${name} (eager=${String(eager)})`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "analyzes its own source below 25 million steps and fails closed without a budget",
  () =>
    Effect.gen(function* () {
      const filename = path.join(
        import.meta.dirname,
        "obligation-tautology.ts"
      );
      const source = fs.readFileSync(filename, "utf8");
      const verdict = yield* exhaustive({
        axes: { workLimit: [0, 24_999_999] },
        prop: ({ workLimit }) =>
          Effect.sync(() => {
            const findings = W.detectTautologicalObligations({
              filename,
              source,
              workLimit,
            });
            if (workLimit === 0) {
              assert.strictEqual(findings.length, 1);
              assert.strictEqual(findings[0]?.kind, "unresolved");
              assert.strictEqual(findings[0]?.offset, 0);
              assert.strictEqual(findings[0]?.budget?.workLimit, 0);
              assert.isAbove(findings[0]?.budget?.steps ?? 0, 0);
            } else assert.deepStrictEqual(findings, []);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  600_000
);

it.effect(
  "distinguishes work-limit budget exhaustion with active site offsets from parse errors and analyzer crashes",
  () =>
    Effect.gen(function* () {
      const expectedMessage = (steps: number, limit: number) =>
        `Unresolved proof obligation: work-limit budget exhausted (${steps} steps used, limit ${limit}). Split the file or simplify the obligation so analysis finishes within budget.`;
      const buildBudgetProgram = (depth: number, padLines: number) => {
        const padding = Str.repeat(padLines)("\n");
        const helper = Arr.join(
          Arr.reverse(
            Arr.makeBy(
              depth,
              (i) => `const f${i} = (x) => { f${i + 1}(x); f${i + 1}(x); };`
            )
          ),
          "\n"
        );
        return `${IMPORTS}${padding}const f${depth} = (x) => x;\n${helper}\n${prop("f0(target);")}`;
      };
      const lineOfOffset = (source: string, offset: number): number =>
        Str.split("\n")(Str.slice(0, offset)(source)).length;

      const verdict = yield* exhaustive({
        axes: {
          depth: [4, 5],
          padLines: [0, 3, 7],
          workLimit: [250, 450],
          eager: [0, 1],
        },
        prop: ({ depth, eager, padLines, workLimit }) =>
          Effect.sync(() => {
            const filename = "budget.mbt.test.ts";
            const baseSource = buildBudgetProgram(depth, 0);
            const source = buildBudgetProgram(depth, padLines);

            const baseExhausted = W.detectTautologicalObligations({
              filename,
              source: baseSource,
              workLimit,
              copiesEagerly: eager === 1,
            });
            const exhausted = W.detectTautologicalObligations({
              filename,
              source,
              workLimit,
              copiesEagerly: eager === 1,
            });
            assert.strictEqual(exhausted.length, 1, source);
            const finding = exhausted[0];
            assert.isDefined(finding);
            assert.strictEqual(finding.kind, "unresolved");
            assert.isAbove(finding.offset, 0, source);
            assert.strictEqual(
              finding.offset,
              (baseExhausted[0]?.offset ?? 0) + padLines,
              source
            );
            assert.match(Str.slice(finding.offset)(source), /^f\d+\(/u);
            assert.isDefined(finding.budget);
            assert.strictEqual(finding.budget.workLimit, workLimit);
            const byDepth = workLimit === 250 ? [252, 251] : [451, 453];
            const expectedSteps = byDepth[depth - 4];
            assert.isDefined(expectedSteps);
            assert.strictEqual(finding.budget.steps, expectedSteps);

            if (padLines === 0 && depth === 4 && workLimit === 250) {
              const minimal =
                'import * as fc from "fast-check";\n' +
                Str.slice(IMPORTS.length)(source);
              const options = {
                source: minimal,
                workLimit,
                copiesEagerly: eager === 1,
              };
              const budget = { steps: 251, workLimit };
              assert.deepStrictEqual(
                W.detectTautologicalObligations({ filename, ...options }),
                [{ kind: "unresolved", offset: 156, budget }]
              );
              const parsed = parseSourceSync({ filename, source: minimal });
              let failed = false;
              const instrument = (node: JsNode) => {
                const start = node["start"];
                if (node["type"] === "CallExpression" && start === 156)
                  Object.defineProperty(node, "start", {
                    get: () => {
                      if (Str.includes("charge")(new Error().stack ?? "")) {
                        failed = true;
                        throw new Error("synthetic location failure");
                      }
                      return start;
                    },
                  });
                for (const child of jsChildEntries(node))
                  instrument(child.node);
              };
              instrument({ ...parsed.program });
              assert.deepStrictEqual(
                W.analyzeObligations({
                  parsed,
                  ...options,
                }),
                [{ kind: "unresolved", offset: 0, budget }]
              );
              assert.isTrue(failed);
            }
            const expectedLine = lineOfOffset(source, finding.offset);
            assert.isAbove(expectedLine, 1);
            const diags = collectDiagnostics({
              filename,
              source,
              obligationWorkLimit: workLimit,
            });
            assert.strictEqual(diags.length, 1);
            assert.strictEqual(diags[0]?.code, UNRESOLVED);
            assert.strictEqual(diags[0]?.line, expectedLine);
            assert.strictEqual(diags[0]?.severity, "error");
            const manifest = C.makeBaselineManifest([
              { file: filename, codes: [UNRESOLVED, VACUOUS] },
            ]);
            assert.isTrue(Result.isSuccess(manifest));
            if (Result.isFailure(manifest)) throw manifest.failure;
            const baseline = manifest.success;
            const ratchet = C.ratchetBaseline({ baseline, findings: diags });
            assert.isFalse(ratchet.ok);
            assert.deepStrictEqual(ratchet.regressions, diags);
            assert.deepStrictEqual(ratchet.next, manifest);
            assert.isFalse(Arr.some(diags, C.isBaselinable));
            assert.isTrue(C.isBaselinable(UNRESOLVED));
            assert.strictEqual(
              diags[0]?.message,
              expectedMessage(expectedSteps, workLimit)
            );
            assert.include(diags[0]?.message ?? "", "work-limit budget");
            assert.include(
              diags[0]?.message ?? "",
              String(finding.budget.steps)
            );
            assert.include(diags[0]?.message ?? "", String(workLimit));

            const resolved = W.detectTautologicalObligations({
              filename,
              source,
              workLimit: 2_000_000,
              copiesEagerly: eager === 1,
            });
            assert.deepStrictEqual(
              Arr.map(resolved, (f) => ({ kind: f.kind, budget: f.budget })),
              [{ kind: "vacuous-property", budget: undefined }]
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const baseSource = buildBudgetProgram(4, 2);
      const zeroBudget = W.detectTautologicalObligations({
        filename: "zero.mbt.test.ts",
        source: baseSource,
        workLimit: 0,
      });
      assert.strictEqual(zeroBudget.length, 1);
      const zeroFinding = zeroBudget[0];
      assert.isDefined(zeroFinding);
      assert.strictEqual(zeroFinding.kind, "unresolved");
      assert.strictEqual(zeroFinding.offset, 0);
      assert.isDefined(zeroFinding.budget);
      assert.strictEqual(zeroFinding.budget.workLimit, 0);
      assert.strictEqual(zeroFinding.budget.steps, 1);
      const zeroDiags = collectDiagnostics({
        filename: "zero.mbt.test.ts",
        source: baseSource,
        obligationWorkLimit: 0,
      });
      assert.strictEqual(zeroDiags.length, 1);
      assert.strictEqual(zeroDiags[0]?.code, UNRESOLVED);
      assert.strictEqual(zeroDiags[0]?.line, 1);
      assert.strictEqual(zeroDiags[0]?.severity, "error");
      assert.strictEqual(zeroDiags[0]?.message, expectedMessage(1, 0));

      const nanFindings = W.detectTautologicalObligations({
        filename: "nan.mbt.test.ts",
        source: baseSource,
        workLimit: Number.NaN,
      });
      assert.deepStrictEqual(nanFindings, [
        { kind: "unresolved", offset: 0, refusal: true },
      ]);

      const parseErrSource = "checkTape({ gen: (t) => 1, prop: (x) => {";
      const parseFindings = W.detectTautologicalObligations({
        filename: "parse.mbt.test.ts",
        source: parseErrSource,
      });
      assert.deepStrictEqual(parseFindings, [
        { kind: "unresolved", offset: 0 },
      ]);
      const parseDiags = collectDiagnostics({
        filename: "parse.mbt.test.ts",
        source: parseErrSource,
      });
      assert.strictEqual(parseDiags.length, 1);
      assert.strictEqual(parseDiags[0]?.code, UNRESOLVED);
      assert.strictEqual(parseDiags[0]?.line, 1);
      assert.strictEqual(parseDiags[0]?.message, "Unresolved proof obligation");
      assert.notInclude(parseDiags[0]?.message ?? "", "work-limit");
      assert.notInclude(parseDiags[0]?.message ?? "", "budget");

      const recipe = Option.getOrUndefined(C.explainDiagnostic(UNRESOLVED));
      assert.isDefined(recipe);
      assert.include(recipe.summary, "work-limit budget");

      const crashSource =
        "checkTape({ gen: () => 1, prop: (x) => assert(x === 1) });";
      const prefix =
        'import { assert } from "vitest";\ncheckTape({ gen: () => 1, prop: (x) => assert(x === x) });\n';
      const makeCrashingParsed = (throwOn: number, source = crashSource) => {
        const realParsed = parseSourceSync({
          filename: "crash.mbt.test.ts",
          source,
        });
        const body = realParsed.program["body"];
        if (!Arr.isArray(body)) throw new Error("expected body array");
        const stmt: unknown = body.at(-1);
        if (
          typeof stmt !== "object" ||
          stmt === null ||
          !("expression" in stmt)
        )
          throw new Error("expected statement object");
        const expr: unknown = stmt.expression;
        if (typeof expr !== "object" || expr === null || !("arguments" in expr))
          throw new Error("expected call expression object");
        const args: unknown = expr.arguments;
        let reads = 0;
        let threw = false;
        Object.defineProperty(expr, "arguments", {
          configurable: true,
          enumerable: true,
          get: () => {
            reads += 1;
            if (throwOn === 0 || reads === throwOn) {
              threw = true;
              throw new Error("synthetic analyzer crash");
            }
            return args;
          },
        });
        return { parsed: realParsed, didThrow: () => threw };
      };
      const crashCase = makeCrashingParsed(7);
      const crashFindings = W.analyzeObligations({
        parsed: crashCase.parsed,
        source: crashSource,
        workLimit: 100_000,
      });
      assert.isTrue(crashCase.didThrow());
      assert.deepStrictEqual(crashFindings, [
        { kind: "unresolved", offset: 0, refusal: true },
      ]);

      const completed = { kind: "constant-obligation", offset: 79 } as const;
      const filename = "crash.mbt.test.ts";
      assert.deepStrictEqual(
        W.detectTautologicalObligations({
          filename,
          source: prefix,
          workLimit: 100,
        }),
        [completed]
      );
      assert.deepStrictEqual(
        W.detectTautologicalObligations({
          filename,
          source: prefix + Str.repeat(100)("void 0;"),
          workLimit: 100,
        }),
        [
          {
            kind: "unresolved",
            offset: 0,
            budget: { steps: 101, workLimit: 100 },
          },
          completed,
        ]
      );
      const manifest = C.makeBaselineManifest([
        { file: filename, codes: [UNRESOLVED] },
      ]);
      if (Result.isFailure(manifest)) throw manifest.failure;
      const nested =
        "checkTape(" + Str.repeat(100000)("(") + "1" + Str.repeat(100001)(")");
      for (const input of [
        {
          label: "nan-work-limit",
          source: prefix,
          obligationWorkLimit: Number.NaN,
        },
        { label: "nested-parens", source: nested },
        { label: "syntax-error", source: "checkTape({" },
      ]) {
        const { label, ...diagInput } = input;
        const findings = collectDiagnostics({ filename, ...diagInput });
        const syntax = input.source === "checkTape({";
        assert.strictEqual(findings.length, 1, label);
        assert.strictEqual(findings[0]?.code, UNRESOLVED, label);
        assert.strictEqual(
          findings[0]?.message,
          "Unresolved proof obligation",
          label
        );
        const ratchet = C.ratchetBaseline({
          baseline: manifest.success,
          findings,
        });
        assert.strictEqual(ratchet.ok, syntax, label);
        assert.deepStrictEqual(
          ratchet.regressions,
          syntax ? [] : findings,
          label
        );
      }
      for (const workLimit of [
        0,
        -1,
        Number.NEGATIVE_INFINITY,
        Number.POSITIVE_INFINITY,
      ]) {
        assert.deepStrictEqual(
          W.detectTautologicalObligations({
            filename,
            source: prefix,
            workLimit,
          }),
          workLimit > 0
            ? [completed]
            : [
                {
                  kind: "unresolved",
                  offset: 0,
                  budget: { steps: 1, workLimit },
                },
              ]
        );
      }
      for (const separator of ["\n", "\r", "\r\n", "\u2028", "\u2029"]) {
        const call =
          "checkTape({ gen: () => 1, prop: (x) => assert(x === x) });";
        const source = Arr.join(
          [
            'import { assert } from "vitest";',
            call,
            call,
            Str.repeat(200)("void 0;"),
          ],
          separator
        );
        const findings = collectDiagnostics({
          filename,
          source,
          obligationWorkLimit: 150,
        });
        assert.deepStrictEqual(
          Arr.map(findings, (f) => [f.code, f.line]),
          [
            [UNRESOLVED, 1],
            ["PROOFSEAM_VACUOUS_OBLIGATION", 2],
            ["PROOFSEAM_VACUOUS_OBLIGATION", 3],
          ]
        );
        assert.include(findings[0]?.message, "151 steps used, limit 150");
      }
      const interrupted = 'eval("1");\n' + crashSource;
      const repeated = makeCrashingParsed(0, interrupted);
      const partial = collectDiagnostics({
        filename,
        source: interrupted,
        parsed: repeated.parsed,
      });
      assert.isTrue(repeated.didThrow());
      assert.deepStrictEqual(
        Arr.map(partial, (f) => [f.code, f.line, f.refusal]),
        [
          ["PROOFSEAM_UNSAFE_CODE", 1, undefined],
          [UNRESOLVED, 1, true],
        ]
      );
      const flatSource = 'eval("1");\n' + prefix + "1+1;";
      const makeDeepBinaryParsed = (depth: number) => {
        const realParsed = parseSourceSync({ filename, source: flatSource });
        const body = realParsed.program["body"];
        if (!Arr.isArray(body)) throw new Error("expected body array");
        const stmt: unknown = body.at(-1);
        if (!isRecord(stmt) || !("expression" in stmt))
          throw new Error("expected statement object");
        const expr = stmt["expression"];
        if (!isRecord(expr) || !("left" in expr) || !("right" in expr))
          throw new Error("expected binary expression object");
        const right = expr["right"];
        if (!isRecord(right)) throw new Error("expected right literal object");
        let node = { ...expr };
        for (let i = 1; i < depth; i += 1) {
          const next = { ...expr };
          next["left"] = node;
          next["right"] = { ...right };
          node = next;
        }
        stmt["expression"] = node;
        return realParsed;
      };
      const flatParsed = makeDeepBinaryParsed(200_000);
      for (const mathPaths of [[], [filename]]) {
        const label =
          mathPaths.length > 0 ? "deep-binary:math" : "deep-binary:plain";
        const findings = collectDiagnostics({
          filename,
          source: flatSource,
          parsed: flatParsed,
          mathPaths,
        });
        assert.strictEqual(
          Arr.filter(
            findings,
            (f) => f.code === UNRESOLVED && f.refusal === true
          ).length,
          1,
          label
        );
        assert.isTrue(
          Arr.some(
            findings,
            (f) => f.code === "PROOFSEAM_UNSAFE_CODE" && f.line === 1
          ),
          label
        );
        assert.strictEqual(
          Arr.some(findings, (f) => f.code === "PROOFSEAM_ANALYZER_REFUSAL"),
          mathPaths.length > 0,
          label
        );
      }
      const calls =
        prefix +
        Str.repeat(2)(
          "checkTape({ gen: () => 1, prop: (x) => assert(x === x) });\n"
        ) +
        Str.repeat(500)("void 0;");
      const report = () =>
        collectDiagnostics({
          filename,
          source: calls,
          obligationWorkLimit: 200,
        });
      const intact = report();
      assert.deepStrictEqual(
        Arr.map(intact, (f) => f.line),
        [1, 2, 3, 4]
      );
      assert.isDefined(intact[0]);
      assert.include(intact[0].message, "work-limit budget exhausted");
      const registry = C.DIAGNOSTIC_REGISTRY;
      const get = registry.get.bind(registry);
      for (const failAt of [1, 2, 3]) {
        let reads = 0;
        Object.defineProperty(registry, "get", {
          configurable: true,
          value: (code: C.ProofseamDiagnosticCode) => {
            reads += 1;
            if (reads === failAt) throw new Error("synthetic lookup failure");
            return get(code);
          },
        });
        try {
          const degraded = report();
          assert.strictEqual(reads, 3);
          assert.deepStrictEqual(degraded, [
            intact[0],
            {
              code: UNRESOLVED,
              file: filename,
              severity: "error",
              line: 1,
              refusal: true,
              message: "Unresolved proof obligation",
            },
            ...Arr.map(Arr.drop(intact, 1), (finding, i) =>
              i + 1 === failAt
                ? { ...finding, message: "Diagnostic description unavailable" }
                : finding
            ),
          ]);
        } finally {
          Reflect.deleteProperty(registry, "get");
        }
      }
      const late = makeCrashingParsed(7, prefix + crashSource);
      assert.deepStrictEqual(
        W.analyzeObligations({
          parsed: late.parsed,
          source: prefix + crashSource,
        }),
        [{ kind: "unresolved", offset: 0, refusal: true }, completed]
      );
      assert.isTrue(late.didThrow());
      const scanFault = makeCrashingParsed(1);
      const ordinary = collectDiagnostics({ filename, source: crashSource });
      assert.deepStrictEqual(
        collectDiagnostics({
          filename,
          source: crashSource,
          parsed: scanFault.parsed,
        }),
        [
          {
            code: UNRESOLVED,
            file: filename,
            severity: "error",
            line: 1,
            refusal: true,
            message: "Unresolved proof obligation",
          },
          ...ordinary,
        ]
      );
      assert.isTrue(scanFault.didThrow());
      for (const read of [2, 7, 8]) {
        const dxCrash = makeCrashingParsed(read);
        const crashDiags = collectDiagnostics({
          filename: "crash.mbt.test.ts",
          source: crashSource,
          parsed: dxCrash.parsed,
          obligationWorkLimit: 100_000,
        });
        assert.isTrue(dxCrash.didThrow());
        assert.strictEqual(crashDiags.length, 1);
        assert.strictEqual(crashDiags[0]?.code, UNRESOLVED);
        assert.strictEqual(crashDiags[0]?.line, 1);
        assert.strictEqual(
          crashDiags[0]?.message,
          "Unresolved proof obligation"
        );
        assert.notInclude(crashDiags[0]?.message ?? "", "work-limit");
        assert.notInclude(crashDiags[0]?.message ?? "", "budget");
        assert.strictEqual(crashDiags[0]?.severity, "error");
        assert.isFalse(Arr.some(crashDiags, C.isBaselinable));
      }
    }),
  60_000
);
