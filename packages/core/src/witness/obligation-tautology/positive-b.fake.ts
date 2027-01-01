import * as Arr from "effect/Array";

import {
  type Case,
  CIRCULAR,
  type Code,
  last,
  MANY_BRANCHES,
  prop,
  sharedOps,
  UNRESOLVED,
  VACUOUS,
} from "./shared.fake.ts";

const { chain } = sharedOps;

export const POSITIVE_B: ReadonlyArray<readonly [Code, Case]> = [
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
];
