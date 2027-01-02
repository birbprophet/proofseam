import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { parseJsSync } from "../js-parse.ts";
import {
  collectAliases,
  hasNondeterminismPotential,
} from "../nondeterminism.ts";
import { ndOps } from "./fixtures.fake.ts";

const { assertMarked, linesOf } = ndOps;

const ALTERNATIVES: ReadonlyArray<(a: string, b: string) => string> = [
  (a, b) => `c ? ${a} : ${b}`,
  (a, b) => `${a} ?? ${b}`,
  (a, b) => `${a} || ${b}`,
  (a, b) => `${a} && ${b}`,
  (a, b) => `c ? (${a} ?? ${b}) : (${b} || ${a})`,
];
const HELD = ["stub", "Math", "Date", "crypto"] as const;
const DEPTHS = [1, 2, 4, 40];

const FOLD_SOURCES = [
  ["Date", "now"],
  ["Math", "random"],
  ["performance", "now"],
  ["performance", "timeOrigin"],
  ["process", "hrtime"],
  ["crypto", "randomUUID"],
  ["crypto", "getRandomValues"],
  ["crypto", "randomInt"],
  ["crypto", "randomFillSync"],
  ["crypto", "randomFill"],
  ["crypto", "generateKeySync"],
] as const;

const INDIRECT_DATES = [
  "Date",
  "globalThis.Date",
  'globalThis["Da" + "te"]',
  "D",
] as const;
const DATE_HELPERS = ["bind", "call", "apply"] as const;

const TRACKED_RECEIVERS = [
  ["", "Math"],
  ["", "Date"],
  ["", "crypto"],
  ["", "performance"],
  ["", "process"],
  ["", "globalThis"],
  ["", "window"],
  ["", "self"],
  ["", "global"],
  ["", "Reflect"],
  ["const m = Math;", "m"],
  ['const c = require("node:crypto");', "c"],
] as const;

export const testEquivalentAlternatives = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        form: [0, 1, 2, 3, 4],
        left: HELD,
        right: HELD,
        reassigned: [false, true] as const,
        reversed: [false, true] as const,
      },
      prop: ({ form, left, right, reassigned, reversed }) =>
        Effect.sync(() => {
          const roots = Arr.filter(
            Arr.dedupe([left, right]),
            (root) => root !== "stub"
          );
          for (const depth of DEPTHS) {
            const steps = Arr.makeBy(depth, (i) => {
              if (i === 0 && reassigned)
                return `var a1 = ${left}; a1 = ${right};`;
              const [a, b] = i === 0 ? [left, right] : [`a${i}`, `a${i}`];
              return `var a${i + 1} = ${ALTERNATIVES[form]?.(a, b) ?? ""};`;
            });
            const lines = reversed ? Arr.reverse(steps) : steps;
            const source = Arr.join(lines, "\n");
            const used = `${source}\na${depth}.random();\nnew a${depth}();`;
            const parsed = parseJsSync({
              filename: "src/app.ts",
              source: used,
            });
            const aliases = collectAliases(parsed.program);
            for (const name of Arr.makeBy(depth, (i) => `a${i + 1}`))
              assert.sameDeepMembers(
                [...(aliases.get(name) ?? [])],
                Arr.map(roots, (root) => [root]),
                `${name} at depth ${depth}`
              );
            assert.deepStrictEqual(linesOf(used, "src/app.ts", parsed), [
              ...(Arr.contains(roots, "Math") ? [depth + 1] : []),
              ...(Arr.contains(roots, "Date") ? [depth + 2] : []),
            ]);
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

export const testConstantFolding = () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x259_0010,
      runs: 1_500,
      gen: (t) => ({
        pair: t.pick(FOLD_SOURCES) ?? FOLD_SOURCES[0],
        form: t.int(0, 9),
        cutBase: t.int(1, 3),
        cutKey: t.int(1, 5),
      }),
      prop: ({ pair: [base, key], form, cutBase, cutKey }) =>
        Effect.sync(() => {
          const bSplit = Math.min(cutBase, base.length - 1);
          const kSplit = Math.min(cutKey, key.length - 1);
          const bA = Str.slice(0, bSplit)(base);
          const bB = Str.slice(bSplit)(base);
          const kA = Str.slice(0, kSplit)(key);
          const kB = Str.slice(kSplit)(key);
          if (form === 0) {
            assertMarked(`@${base}["${kA}" + "${kB}"]();`);
          } else if (form === 1) {
            assertMarked(`@${base}[\`\${"${kA}"}\${"${kB}"}\`]();`);
          } else if (form === 2) {
            assertMarked(`const k = "${key}";\n@${base}[k]();`);
          } else if (form === 3) {
            assertMarked(
              `const p = "${kA}";\nconst k = p + "${kB}";\n@${base}[k]();`
            );
          } else if (form === 4) {
            assertMarked(
              `const p = "${kA}";\nconst k = \`\${p}${kB}\`;\n@${base}[k]();`
            );
          } else if (form === 5) {
            assertMarked(
              `const g = globalThis;\nconst d = g["${bA}" + "${bB}"];\n@d["${kA}" + "${kB}"]();`
            );
          } else if (form === 6) {
            assertMarked(
              `const k = ("${kA}" + "${kB}") as const;\nconst { [k]: @fn } = ${base};\nfn();`
            );
          } else if (form === 7) {
            assertMarked(
              `const mod = require("node:" + "crypto");\n@mod.randomInt(8);`
            );
          } else if (form === 8) {
            assert.deepStrictEqual(linesOf('Math["m" + "ax"](1, 2);'), []);
            assert.deepStrictEqual(linesOf('Math[`${"m"}${"ax"}`](1, 2);'), []);
            assert.deepStrictEqual(
              linesOf('const p = "m";\nconst k = p + "ax";\nMath[k](1, 2);'),
              []
            );
            assert.deepStrictEqual(
              linesOf('const p = "m";\nconst k = `${p}ax`;\nMath[k](1, 2);'),
              []
            );
          } else {
            assertMarked(
              `const k = "max";\nfunction f(k: string) {\n  return @Math[k]();\n}`
            );
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

export const testIndirectDateReads = () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x259_0011,
      runs: 1_500,
      gen: (t) => ({
        date: t.pick(INDIRECT_DATES) ?? "Date",
        helper: t.pick(DATE_HELPERS) ?? "bind",
        form: t.int(0, 7),
      }),
      prop: ({ date, helper, form }) =>
        Effect.sync(() => {
          const prefix = "const D = Date;\n";
          if (form === 0) {
            assertMarked(`${prefix}@${date}.${helper}(null);`);
          } else if (form === 1) {
            const split = 2;
            assertMarked(
              `${prefix}@${date}["${Str.slice(0, split)(helper)}" + "${Str.slice(split)(helper)}"](null);`
            );
          } else if (form === 2) {
            assertMarked(`${prefix}@Reflect.construct(${date}, []);`);
          } else if (form === 3) {
            assertMarked(`${prefix}@Reflect.construct(${date}, [...parts]);`);
          } else if (form === 4) {
            assertMarked(`${prefix}@Reflect.construct(${date}, dynArgs);`);
          } else if (form === 5) {
            assertMarked(`${prefix}@Reflect.apply(${date}, null, []);`);
          } else if (form === 6) {
            assert.deepStrictEqual(
              linesOf(`${prefix}Reflect.construct(${date}, [0]);`),
              []
            );
          } else {
            assert.deepStrictEqual(
              linesOf(
                "Reflect.construct(Object, []);\nReflect.apply(Object, null, []);"
              ),
              []
            );
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

export const testUnresolvedComputedAccess = () =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed: 0x259_0012,
      runs: 1_500,
      gen: (t) => ({
        receiver: t.pick(TRACKED_RECEIVERS) ?? TRACKED_RECEIVERS[0],
        form: t.int(0, 6),
      }),
      prop: ({ receiver: [setup, recv], form }) =>
        Effect.sync(() => {
          const head = setup === "" ? "" : `${setup}\n`;
          if (form === 0) {
            assertMarked(`${head}@${recv}[dynKey]();`);
          } else if (form === 1) {
            assertMarked(`${head}const v = @${recv}[getKey()];`);
          } else if (form === 2) {
            assertMarked(`${head}const { @[dynKey]: v } = ${recv};`);
          } else if (form === 3) {
            assert.deepStrictEqual(linesOf(`${head}${recv}[0];`), []);
          } else if (form === 4) {
            assert.deepStrictEqual(
              linesOf(`${head}${recv}[dynKey] = stub;`),
              []
            );
          } else if (form === 5) {
            assert.deepStrictEqual(
              linesOf(
                "other[dynKey]();\nprocess.argv[dynKey];\nconst { [dynKey]: v } = other;"
              ),
              []
            );
          } else {
            assertMarked(`${head}let k = "max";\n@${recv}[k]();`);
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.isTrue(hasNondeterminismPotential(new Set(), true));
    assert.isTrue(hasNondeterminismPotential(new Set(["Reflect"])));
    assert.isTrue(hasNondeterminismPotential(new Set(["globalThis"])));
    assert.isTrue(hasNondeterminismPotential(new Set(["window"])));
    assert.isTrue(hasNondeterminismPotential(new Set(["self"])));
    assert.isTrue(hasNondeterminismPotential(new Set(["global"])));
    assert.isTrue(
      hasNondeterminismPotential(new Set(["performance", "timeOrigin"]))
    );
    for (const api of [
      "randomInt",
      "randomFillSync",
      "randomFill",
      "generateKeySync",
    ])
      assert.isTrue(hasNondeterminismPotential(new Set(["crypto", api])), api);
    assert.isFalse(hasNondeterminismPotential(new Set(["foo", "bar"])));
  });
