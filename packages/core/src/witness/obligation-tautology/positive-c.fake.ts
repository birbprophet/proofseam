import * as Arr from "effect/Array";

import {
  type Case,
  CIRCULAR,
  type Code,
  last,
  model,
  prop,
  sharedOps,
  UNRESOLVED,
  VACUOUS,
} from "./shared.fake.ts";

const { chain, tape } = sharedOps;

export const POSITIVE_C: ReadonlyArray<readonly [Code, Case]> = [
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
