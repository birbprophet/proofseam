import { type Case, prop, sharedOps } from "./shared.fake.ts";

const { steps } = sharedOps;

export const LOST: ReadonlyArray<string> = [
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

export const NEGATIVE_A: ReadonlyArray<Case> = [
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
];
