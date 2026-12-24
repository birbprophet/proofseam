import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import { collectDiagnostics } from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { parseJsSync } from "../../src/witness/js-parse.ts";
import { collectAliases } from "../../src/witness/nondeterminism.ts";

const TIMEOUT = 60_000;
const linesOf = (source: string, filename = "src/app.ts") =>
  Arr.flatMap(collectDiagnostics({ source, filename }), (f) =>
    f.code === "PROOFSEAM_NONDETERMINISM" ? [f.line ?? 0] : []
  );
const padded = (pad: number, code: string) =>
  `${Str.repeat(pad)("const pad = 1;\n")}${code}`;

const SOURCES = [
  "Date.now",
  "Math.random",
  "performance.now",
  "process.hrtime",
  "crypto.randomUUID",
  "crypto.getRandomValues",
] as const;
const ROOTS = [
  "",
  "globalThis.",
  "window.",
  "self.",
  "global.",
  "globalThis.self.",
  "globalThis?.",
  'globalThis["window"].',
] as const;
const WRAPS: ReadonlyArray<(base: string) => string> = [
  (b) => `(${b})`,
  (b) => `(${b} as any)`,
  (b) => `(${b} satisfies object)`,
  (b) => `(${b})!`,
  (b) => `(0, ${b})`,
  (b) => `(await ${b})`,
  (b) => `(flag ? other : ${b})`,
  (b) => `(flag ? ${b} : other)`,
  (b) => `(other ?? ${b})`,
  (b) => `(${b} || other)`,
  (b) => `(held = ${b})`,
];
const HOPS: ReadonlyArray<(name: string, base: string) => string> = [
  (n, b) => `const ${n} = ${b};`,
  (n, b) => `let ${n} = stub; ${n} = ${b};`,
  (n, b) => `const { ...${n} } = ${b};`,
  (n, b) => `let ${n}; (${n} as any) = ${b};`,
  (n, b) => `const f${n} = (${n} = ${b}) => ${n};`,
];
const ACQUIRE: ReadonlyArray<(base: string, key: string) => string> = [
  (b, k) => `${b}.${k}();`,
  (b, k) => `${b}?.${k}?.();`,
  (b, k) => `${b}["${k}"]();`,
  (b, k) => `${b}[\`${k}\`]();`,
  (b, k) => `${b}[("${k}" as const)]();`,
  (b, k) => `(0, ${b}.${k})();`,
  (b, k) => `xs.map(${b}.${k});`,
  (b, k) => `const r = ${b}.${k}; r();`,
  (b, k) => `const { ${k} } = ${b}; ${k}();`,
  (b, k) => `const { ${k}: r } = ${b}; r();`,
  (b, k) => `const { "${k}": r } = ${b}; r();`,
  (b, k) => `const { ["${k}"]: r } = ${b}; r();`,
  (b, k) => `const { ${k} = stub } = ${b}; ${k}();`,
  (b, k) => `const f = ({ ${k} } = ${b}) => ${k}();`,
  (b, k) => `let r; ({ ${k}: r } = ${b});`,
  (b, k) => `const o = {}; ({ ${k}: o.r } = ${b});`,
  (b, k) => `let r; ({ ${k}: (r as any) } = ${b});`,
];

it.effect(
  "finds a source through any mix of spellings, wrappers, and aliases, only on the line that obtains it",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x259_0004,
        runs: 6_000,
        gen: (t) => ({
          source: t.pick(SOURCES) ?? "Date.now",
          root: t.pick(ROOTS) ?? "",
          wraps: Arr.makeBy(t.int(0, 3), () => t.int(0, WRAPS.length - 1)),
          hops: Arr.makeBy(t.int(0, 3), () => t.int(0, HOPS.length - 1)),
          acquire: t.int(0, ACQUIRE.length - 1),
          reversed: t.int(0, 1) === 1,
          pad: t.int(0, 3),
        }),
        prop: ({ source, root, wraps, hops, acquire, reversed, pad }) =>
          Effect.sync(() => {
            const [base, key] = Str.split(".")(source);
            const wrapped = Arr.reduce(
              wraps,
              `${root}${base}`,
              (inner, w) => WRAPS[w]?.(inner) ?? inner
            );
            const setup = Arr.map(
              hops,
              (h, i) =>
                HOPS[h]?.(`m${i + 1}`, i === 0 ? wrapped : `m${i}`) ?? ""
            );
            const held = hops.length === 0 ? wrapped : `m${hops.length}`;
            const code = padded(
              pad,
              Arr.join(
                [
                  ...(reversed ? Arr.reverse(setup) : setup),
                  ACQUIRE[acquire]?.(held, key ?? "") ?? "",
                ],
                "\n"
              )
            );
            assert.deepStrictEqual(
              linesOf(code),
              [pad + hops.length + 1],
              code
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const DATES = [
  "Date",
  "globalThis.Date",
  "(Date)",
  'globalThis["Date"]',
  "D",
] as const;

it.effect(
  "reports a date exactly when it is called as a function or may be built without a value",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x259_0005,
        runs: 2_000,
        gen: (t) => ({
          date: t.pick(DATES) ?? "Date",
          built: t.int(0, 3) > 0,
          args: Arr.makeBy(t.int(0, 3), (i) => ({
            spread: t.int(0, 1) === 1,
            text: t.pick(["0", '"2025-01-01"', "epochMs"]) ?? `${i}`,
          })),
          bare: t.int(0, 1) === 1,
        }),
        prop: ({ date, built, args, bare }) =>
          Effect.sync(() => {
            const list = Arr.join(
              Arr.map(args, (a) => (a.spread ? `...parts` : a.text)),
              ", "
            );
            const call = built && bare && args.length === 0 ? "" : `(${list})`;
            const code = `const D = Date;\nconst value = ${built ? "new " : ""}${date}${call};`;
            const mayReadClock = !built || Arr.every(args, (a) => a.spread);
            assert.deepStrictEqual(
              linesOf(code),
              mayReadClock ? [2] : [],
              code
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const MODULES = {
  crypto: ["randomUUID", "getRandomValues"],
  perf_hooks: ["performance.now"],
  process: ["hrtime"],
} as const;
type Load = (
  module: string,
  path: string
) => readonly [string, number] | undefined;
const LOADS = {
  namespace: (m, k) => [`import * as K from "${m}";\nK.${k}();`, 2],
  default: (m, k) => [`import K from "${m}";\nK.${k}();`, 2],
  namespaceDefault: (m, k) => [
    `import * as K from "${m}";\nK.default.${k}();`,
    2,
  ],
  namedDefault: (m, k) => [
    `import { default as K } from "${m}";\nK.${k}();`,
    2,
  ],
  commonjs: (m, k) => [`const K = require("${m}");\nK.${k}();`, 2],
  importEquals: (m, k) => [`import K = require("${m}");\nK.${k}();`, 2],
  qualified: (m, k) => [
    `import K = require("${m}");\nimport r = K.${k};\nr();`,
    2,
  ],
  dynamic: (m, k) => [`const K = await import("${m}");\nK.${k}();`, 2],
  named: (m, k) => {
    const [head, tail] = Str.split(".")(k);
    return tail === undefined
      ? [`import { ${head} as r } from "${m}";\nr();`, 1]
      : [`import { ${head} as r } from "${m}";\nr.${tail}();`, 2];
  },
  stringNamed: (m, k) => {
    const [head, tail] = Str.split(".")(k);
    return tail === undefined
      ? [`import { "${head}" as r } from "${m}";\nr();`, 1]
      : undefined;
  },
  reexported: (m, k) =>
    Str.includes(".")(k) ? undefined : [`export { ${k} } from "${m}";`, 1],
} satisfies Readonly<Record<string, Load>>;

it.effect(
  "follows Node modules through every import form",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          module: ["crypto", "perf_hooks", "process"] as const,
          prefix: ["", "node:"] as const,
          load: Rec.keys(LOADS),
        },
        prop: ({ module, prefix, load }) =>
          Effect.sync(() => {
            const loader: Load = LOADS[load];
            for (const path of MODULES[module]) {
              const built = loader(`${prefix}${module}`, path);
              if (built === undefined) continue;
              assert.deepStrictEqual(linesOf(built[0]), [built[1]], built[0]);
              const unrelated = loader(`./${module}.ts`, path);
              if (module !== "perf_hooks" || unrelated === undefined) {
                assert.deepStrictEqual(linesOf(unrelated?.[0] ?? ""), []);
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.deepStrictEqual(
        linesOf(
          'import { webcrypto as w } from "node:crypto";\nw.randomUUID();\nglobalThis.crypto.webcrypto.getRandomValues(b);'
        ),
        [2, 3]
      );
    }),
  TIMEOUT
);

const QUIET = [
  "clock.now();",
  "Math.max(1, 2);",
  "const { max, floor } = Math; max(1, floor(2));",
  "const { now } = clock; now();",
  "const o = { now() { return 1; }, random: 2 }; o.now();",
  "performance.mark(name);",
  "process.argv.length;",
  "crypto.subtle.digest(name, bytes);",
  "Math[key]();",
  "Date.parse(text); Date.UTC(2025, 1);",
  "value instanceof Date;",
  "Math[random]();",
  "const { [random]: r } = Math;",
  "const { [key]: r } = Math;",
  'import { createHash, randomBytes, randomInt } from "node:crypto"; randomBytes(8);',
  'import type { randomUUID } from "node:crypto";',
  'import { type randomUUID } from "node:crypto";',
  'export type { randomUUID } from "node:crypto";',
  'export { type randomUUID } from "node:crypto";',
  "type Now = typeof Date.now;",
  'const text = "Date.now() Math.random()";',
] as const;
const LOUD = [
  "Date.now();",
  "const { random } = Math;",
  "new Date();",
  "performance.now();",
  "crypto.randomUUID();",
  "process.hrtime.bigint();",
] as const;

it.effect(
  "reports exactly the nondeterministic lines of a mixed file",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x259_0001,
        runs: 1_500,
        gen: (t) =>
          Arr.makeBy(t.int(1, 12), () => {
            const loud = t.int(0, 2) === 0;
            return {
              loud,
              code: loud
                ? (t.pick(LOUD) ?? LOUD[0])
                : (t.pick(QUIET) ?? QUIET[0]),
            };
          }),
        prop: (rows) =>
          Effect.sync(() => {
            const source = Arr.join(
              Arr.map(rows, (r) => `{ ${r.code} }`),
              "\n"
            );
            const topLevel = Arr.join(
              Arr.map(rows, (r) => r.code),
              "\n"
            );
            const wanted = Arr.flatMap(rows, (r, i) => (r.loud ? [i + 1] : []));
            const usesModules = Arr.some(rows, (r) =>
              /^(?:import|export)/u.test(r.code)
            );
            const text = usesModules ? topLevel : source;
            assert.deepStrictEqual(linesOf(text, "a.mts"), wanted, text);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const WRITES: ReadonlyArray<(target: string) => string> = [
  (t) => `${t} = stub;`,
  (t) => `(${t} as any) = stub;`,
  (t) => `({ a: ${t} } = stub);`,
  (t) => `({ a: ${t} = 1 } = stub);`,
  (t) => `({ ...${t} } = stub);`,
  (t) => `[${t}] = stub;`,
  (t) => `[, [...${t}]] = stub;`,
  (t) => `for (${t} of stubs) use();`,
  (t) => `for (${t} in stubs) use();`,
];
const READS: ReadonlyArray<(target: string) => string> = [
  (t) => `held = ${t};`,
  (t) => `${t} = ${t};`,
  (t) => `${t} += stub;`,
  (t) => `${t} ??= stub;`,
  (t) => `${t} &&= stub;`,
  (t) => `${t}++;`,
  (t) => `held[${t}()] = stub;`,
  (t) => `({ [${t}()]: held } = stub);`,
  (t) => `({ a: held = ${t}() } = stub);`,
  (t) => `for (held of ${t}()) use();`,
];

it.effect(
  "separates overwriting a source from reading it",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x259_0007,
        runs: 2_000,
        gen: (t) =>
          Arr.makeBy(t.int(1, 6), () => {
            const read = t.int(0, 1) === 1;
            return {
              read,
              form: t.int(0, (read ? READS : WRITES).length - 1),
              target: `${t.pick(ROOTS.slice(0, 6)) ?? ""}${t.pick(SOURCES) ?? "Date.now"}`,
            };
          }),
        prop: (rows) =>
          Effect.sync(() => {
            const code = Arr.join(
              Arr.map(
                rows,
                (r) => (r.read ? READS : WRITES)[r.form]?.(r.target) ?? ""
              ),
              "\n"
            );
            assert.deepStrictEqual(
              linesOf(code),
              Arr.flatMap(rows, (r, i) => (r.read ? [i + 1] : [])),
              code
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const ALTERNATIVES: ReadonlyArray<(a: string, b: string) => string> = [
  (a, b) => `c ? ${a} : ${b}`,
  (a, b) => `${a} ?? ${b}`,
  (a, b) => `${a} || ${b}`,
  (a, b) => `${a} && ${b}`,
  (a, b) => `c ? (${a} ?? ${b}) : (${b} || ${a})`,
];
const HELD = ["stub", "Math", "Date", "crypto"] as const;
const DEPTHS = [1, 2, 4, 40];

it.effect(
  "holds each reachable global once however many equivalent alternatives lead to it",
  () =>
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
              const aliases = collectAliases(
                parseJsSync({ filename: "a.ts", source }).program
              );
              for (const name of Arr.makeBy(depth, (i) => `a${i + 1}`))
                assert.sameDeepMembers(
                  [...(aliases.get(name) ?? [])],
                  Arr.map(roots, (root) => [root]),
                  `${name} at depth ${depth}`
                );
              const used = `${source}\na${depth}.random();\nnew a${depth}();`;
              assert.deepStrictEqual(linesOf(used), [
                ...(Arr.contains(roots, "Math") ? [depth + 1] : []),
                ...(Arr.contains(roots, "Date") ? [depth + 2] : []),
              ]);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
