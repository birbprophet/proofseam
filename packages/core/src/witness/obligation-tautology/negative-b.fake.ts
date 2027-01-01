import { type Case, last, model, prop, sharedOps } from "./shared.fake.ts";

const { chain, tape } = sharedOps;

export const NEGATIVE_B: ReadonlyArray<Case> = [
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
