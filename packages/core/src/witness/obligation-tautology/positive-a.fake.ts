import {
  type Case,
  CIRCULAR,
  type Code,
  prop,
  sharedOps,
  UNRESOLVED,
  VACUOUS,
} from "./shared.fake.ts";

const { steps } = sharedOps;

export const POSITIVE_A: ReadonlyArray<readonly [Code, Case]> = [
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
];
