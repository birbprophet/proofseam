import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import { collectDiagnostics } from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { it } from "../split-suite.fake.ts";
import { parseJsSync } from "./js-parse.ts";
import {
  collectAliases,
  hasNondeterminismPotential,
} from "./nondeterminism.ts";

const TIMEOUT = 60_000;
const linesOf = (source: string, filename = "src/app.ts") =>
  Arr.flatMap(collectDiagnostics({ source, filename }), (f) =>
    f.code === "PROOFSEAM_NONDETERMINISM" ? [f.line ?? 0] : []
  );
const padded = (pad: number, code: string) =>
  `${Str.repeat(pad)("const pad = 1;\n")}${code}`;

const breakLines = (code: string, breaks: ReadonlyArray<boolean>) => {
  const [head, ...rest] = Str.split(/(?<=[=({:?,|]) /u)(code);
  return Arr.reduce(
    rest,
    head,
    (done, part, i) =>
      `${done}${breaks[i % breaks.length] === true ? "\n" : " "}${part}`
  );
};
const markedLines = (code: string) =>
  Arr.flatMap(Str.split("\n")(code), (line, i) =>
    Str.includes("@")(line) ? [i + 1] : []
  );
const assertMarked = (marked: string) => {
  const code = Str.replaceAll("@", "")(marked);
  assert.deepStrictEqual(linesOf(code), markedLines(marked), code);
};

const SOURCES = [
  "Date.now",
  "Math.random",
  "performance.now",
  "performance.timeOrigin",
  "process.hrtime",
  "crypto.randomUUID",
  "crypto.getRandomValues",
  "crypto.randomInt",
  "crypto.randomFillSync",
  "crypto.randomFill",
  "crypto.generateKeySync",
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
  (b) => `(o.held ??= ${b})`,
  (b) => `(o.held ||= ${b})`,
  (b) => `(o.held &&= ${b})`,
  (b) => `(kept = ${b}, kept ??= stub)`,
  (b) => `(kept = ${b}, kept ||= stub)`,
  (b) => `(kept = ${b}, kept &&= stub)`,
  (b) => `(kept = ${b}, o.held ??= (kept ||= stub))`,
];
const CARRY: ReadonlyArray<(name: string, base: string) => string> = [
  (n, b) => `const ${n} = ${b};`,
  (n, b) => `let ${n} = stub; ${n} = ${b};`,
  (n, b) => `let ${n}; (${n} as any) = ${b};`,
  (n, b) => `const f${n} = (${n} = ${b}) => ${n};`,
  (n, b) => `let s${n} = ${b}; const ${n} = (s${n} ??= stub);`,
  (n, b) => `let s${n} = ${b}; const ${n} = (s${n} ||= stub);`,
  (n, b) => `let s${n} = ${b}; const ${n} = (s${n} &&= stub);`,
  (n, b) => `let s${n}; const ${n} = (s${n} ??= ${b});`,
];
const HOPS = [...CARRY, (n: string, b: string) => `const { ...${n} } = ${b};`];
const ACQUIRE: ReadonlyArray<(base: string, key: string) => string> = [
  (b, k) => `@${b}.${k}();`,
  (b, k) => `@${b}?.${k}?.();`,
  (b, k) => `@${b}["${k}"]();`,
  (b, k) => `@${b}[\`${k}\`]();`,
  (b, k) => `@${b}[("${k}" as const)]();`,
  (b, k) => `(0, @${b}.${k})();`,
  (b, k) => `xs.map(@${b}.${k});`,
  (b, k) => `const r = @${b}.${k}; r();`,
  (b, k) => `const { @${k} } = ${b}; ${k}();`,
  (b, k) => `const { ${k}: @r } = ${b}; r();`,
  (b, k) => `const { "${k}": @r } = ${b}; r();`,
  (b, k) => `const { ["${k}"]: @r } = ${b}; r();`,
  (b, k) => `const { @${k} = stub } = ${b}; ${k}();`,
  (b, k) => `const f = ({ @${k} } = ${b}) => ${k}();`,
  (b, k) => `let r; ({ ${k}: @r } = ${b});`,
  (b, k) => `const o = {}; ({ ${k}: @o.r } = ${b});`,
  (b, k) => `let r; ({ ${k}: @( r as any) } = ${b});`,
  (b, k) => `let r; r = @${b}.${k};`,
  (b, k) => `let r = stub, q = (r = @${b}.${k}); q();`,
  (b, k) => `const f = (r = @${b}.${k}) => r();`,
  (b, k) => `const { r = @${b}.${k} } = stub; r();`,
  (b, k) => `let r; ({ ${k}: @( r as any) = stub } = ${b});`,
];

it.effect(
  "follows Node modules through every import form",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          module: ["crypto", "perf_hooks", "process"] as const,
          prefix: ["", "node:"] as const,
          load: Rec.keys(LOADS),
          broken: [false, true] as const,
        },
        prop: ({ module, prefix, load, broken }) =>
          Effect.sync(() => {
            const loader: Load = LOADS[load];
            assert.isNotEmpty(MODULES[module], module);
            for (const path of MODULES[module]) {
              const built = loader(`${prefix}${module}`, path);
              if (
                module === "perf_hooks" &&
                (load === "stringNamed" || load === "reexported")
              ) {
                assert.isUndefined(built);
                continue;
              }
              assert.isDefined(built, load);
              assertMarked(breakLines(built, [broken]));
              const unrelated = loader(`./${module}.ts`, path);
              if (module !== "perf_hooks" || unrelated === undefined) {
                assert.deepStrictEqual(
                  linesOf(Str.replaceAll("@", "")(unrelated ?? "")),
                  []
                );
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

const DATES = [
  "Date",
  "globalThis.Date",
  "(Date)",
  'globalThis["Date"]',
  "D",
] as const;

it.effect(
  "ignores a type-only or ambient import and follows the same import at run time",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          form: Arr.range(0, ERASABLE.length - 1),
          unrelated: Arr.range(0, UNRELATED.length - 1),
          erased: [false, true] as const,
          broken: [false, true] as const,
        },
        prop: ({ form, unrelated, erased, broken }) =>
          Effect.sync(() => {
            const [mark, write] = ERASABLE[form] ?? ["", () => ""];
            const use = erased
              ? (UNRELATED[unrelated] ?? "")
              : "@K.performance.now();";
            assertMarked(
              `${write(erased ? mark : "")}\n${breakLines(use, [broken])}`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const MODULES = {
  crypto: [
    "randomUUID",
    "getRandomValues",
    "randomInt",
    "randomFillSync",
    "randomFill",
    "generateKeySync",
  ],
  perf_hooks: ["performance.now", "performance.timeOrigin"],
  process: ["hrtime"],
} as const;
type Load = (module: string, path: string) => string | undefined;
const LOADS = {
  namespace: (m, k) => `import * as K from "${m}";\n@K.${k}();`,
  default: (m, k) => `import K from "${m}";\n@K.${k}();`,
  namespaceDefault: (m, k) => `import * as K from "${m}";\n@K.default.${k}();`,
  namedDefault: (m, k) => `import { default as K } from "${m}";\n@K.${k}();`,
  commonjs: (m, k) => `const K = require("${m}");\n@K.${k}();`,
  importEquals: (m, k) => `import K = require("${m}");\n@K.${k}();`,
  qualified: (m, k) => `import K = require("${m}");\nimport @r = K.${k};\nr();`,
  dynamic: (m, k) => `const K = await import("${m}");\n@K.${k}();`,
  named: (m, k) => {
    const [head, tail] = Str.split(".")(k);
    return tail === undefined
      ? `import { ${head} as @r } from "${m}";\nr();`
      : `import { ${head} as r } from "${m}";\n@r.${tail}();`;
  },
  stringNamed: (m, k) => {
    const [head, tail] = Str.split(".")(k);
    return tail === undefined
      ? `import { "${head}" as @r } from "${m}";\nr();`
      : undefined;
  },
  reexported: (m, k) =>
    Str.includes(".")(k)
      ? undefined
      : `export { other, @${k}, last } from "${m}";`,
} satisfies Readonly<Record<string, Load>>;

it.effect(
  "ignores a local function that only shares the loader's name",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x259_0009,
        runs: 6_000,
        gen: (t) => {
          const kind = t.pick(HEAD_KINDS) ?? "open";
          return {
            kind,
            head: t.pick(Arr.fromIterable<string>(HEADS[kind])) ?? "",
            layers: Arr.makeBy(t.int(0, 3), () => {
              const hides = t.int(0, 3) === 0;
              return {
                hides,
                form: t.int(0, (hides ? HIDING : OPEN).length - 1),
              };
            }),
            rebound: t.int(0, 4) === 0,
          };
        },
        prop: ({ kind, head, layers, rebound }) =>
          Effect.sync(() => {
            const tracked = rebound || kind === "loader";
            const uses = (visible: boolean) =>
              visible || tracked ? `@${USE}` : USE;
            const after = kind === "open" || kind === "loader";
            const layered = Arr.reduce(
              layers,
              uses(after && !Arr.some(layers, (layer) => layer.hides)),
              (inner, { hides, form }) =>
                (hides ? HIDING : OPEN)[form]?.(inner) ?? inner
            );
            const declared = Str.replace(
              / LOAD/u,
              tracked ? ` @${LOAD}` : ` ${LOAD}`
            )(Str.replace("@LOAD", `@${LOAD}`)(head));
            assertMarked(
              Arr.join(
                [
                  uses(kind !== "hidden"),
                  declared,
                  uses(after),
                  layered,
                  uses(after),
                  rebound
                    ? "{ const require = module.createRequire(url); }"
                    : "",
                ],
                "\n"
              )
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const ERASABLE: ReadonlyArray<readonly [string, (mark: string) => string]> = [
  ["type ", (t) => `import ${t}K = require("node:perf_hooks");`],
  ["type ", (t) => `export import ${t}K = require("node:perf_hooks");`],
  ["type ", (t) => `import ${t}K = globalThis;`],
  ["type ", (t) => `import ${t}K from "node:perf_hooks";`],
  ["type ", (t) => `import ${t}* as K from "node:perf_hooks";`],
  ["type ", (t) => `import ${t}{ default as K } from "node:perf_hooks";`],
  ["type ", (t) => `import { ${t}default as K } from "node:perf_hooks";`],
  ["declare ", (t) => `${t}module N { import K = require("perf_hooks"); }`],
  ["declare ", (t) => `export ${t}namespace N { import K = globalThis; }`],
  ["declare ", (t) => `${t}namespace N { const K = globalThis; }`],
];
const UNRELATED: ReadonlyArray<string> = [
  "function read(K: Clock) { return K.performance.now(); }",
  "const read = ({ K }: Clock) => K.performance.now();",
  "{ const K = stub; K.performance.now(); }",
  "for (const K of stubs) K.performance.now();",
  "class C { read(K = stub) { return K.performance.now(); } }",
];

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

const LOADERS = [
  ["", "require"],
  ["", "module.require"],
  ["", "globalThis.process.getBuiltinModule"],
  ["const { require: first } = module;", "first"],
  ['import { getBuiltinModule as first } from "process";', "first"],
  [
    'import { createRequire as make } from "node:module";',
    "make(import.meta.url)",
  ],
  ['import M = require("module");', "M.createRequire(import.meta.url)"],
  [
    'import { Module } from "node:module"; const require = Module.createRequire(import.meta.url);',
    "require",
  ],
  [
    'const { createRequire: make } = process.getBuiltinModule("module");',
    "make(import.meta.url)",
  ],
  [
    'import { createRequire } from "module"; const require = createRequire(import.meta.url);',
    "require",
  ],
] as const;
const LOADED: ReadonlyArray<
  (call: string, head: string, rest: string) => string
> = [
  (c, h, r) => `const K = ${c}; const v = K.${h}; @v${r}();`,
  (c, h, r) => `const { ${h}: v } = ${c}; @v${r}();`,
  (c, h, r) => `let K; K = ${c}; @K.${h}${r}();`,
  (c, h, r) => `@${c}.${h}${r}();`,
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
          breaks: Arr.makeBy(7, () => t.int(0, 2) === 0),
        }),
        prop: ({ source, root, wraps, hops, acquire, reversed, pad, breaks }) =>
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
            assertMarked(
              padded(
                pad,
                breakLines(
                  Arr.join(
                    [
                      ...(reversed ? Arr.reverse(setup) : setup),
                      ACQUIRE[acquire]?.(held, key ?? "") ?? "",
                    ],
                    "\n"
                  ),
                  breaks
                )
              )
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.deepStrictEqual(linesOf('Math[("max")](1, 2);'), []);
      assert.deepStrictEqual(linesOf("Math[`max`](1, 2);"), []);
    }),
  TIMEOUT
);

const HIDING: ReadonlyArray<(use: string) => string> = [
  (u) => `function f(require) {\n${u}\n}`,
  (u) => `held = ({ a: [require = 1] }) => {\n${u}\n};`,
  (u) => `held = function (...require) {\n${u}\n};`,
  (u) => `held = function require() {\n${u}\n};`,
  (u) => `held = class require { m() {\n${u}\n} };`,
  (u) => `held = class { constructor(private require: any) {\n${u}\n} };`,
  (u) => `held = class { static {\nvar require = stub;\n${u}\n} };`,
  (u) => `function f() {\n${u}\nif (flag) { var require = stub; }\n}`,
  (u) => `function f() {\nfor (var require of stubs) use();\n${u}\n}`,
  (u) => `held = function () {\n${u}\nvar require = stub;\n};`,
  (u) => `held = () => {\n${u}\nvar [require] = stubs;\n};`,
  (u) => `{\n${u}\nconst require = stub;\n}`,
  (u) => `namespace N {\n${u}\nconst require = stub;\n}`,
  (u) => `namespace N {\n${u}\nif (flag) { var require = stub; }\n}`,
  (u) => `held = class { static {\n${u}\nconst require = stub;\n} };`,
  (u) => `{\n${u}\nfunction require() {}\n}`,
  (u) => `{\nclass require {}\n${u}\n}`,
  (u) => `try {} catch (require) {\n${u}\n}`,
  (u) => `for (let require = 0; flag; ) {\n${u}\n}`,
  (u) => `for (const require of stubs) {\n${u}\n}`,
  (u) => `for (const { require } in stubs) {\n${u}\n}`,
  (u) => `switch (flag) { case 1: let require = 1; default:\n${u}\n}`,
];
const OPEN: ReadonlyArray<(use: string) => string> = [
  (u) => `{\n${u}\n}`,
  (u) => `function f(other, { require: o }) {\n${u}\n}`,
  (u) => `function f() {\nfunction g() { var require = stub; }\n${u}\n}`,
  (u) => `function f() {\n{ const require = stub; }\n${u}\n}`,
  (u) => `function f() {\nclass C { static { var require = stub; } }\n${u}\n}`,
  (u) => `function f(a = () => {\n${u}\n}) { var require = stub; }`,
  (u) => `held = () => (a = () => {\n${u}\n}) => { var require = stub; };`,
  (u) => `{\ndeclare const require: any;\n${u}\n}`,
  (u) => `namespace N {\ndeclare var require: any;\n${u}\n}`,
  (u) => `switch ((() => {\n${u}\n})()) { case 1: let require = 1; default: }`,
];
const HEADS = {
  open: [
    "",
    "var require;",
    "var other = stub, require;",
    "if (flag) { var require = stub; }",
    "var require = patch(require);",
    "for (var require = 0; flag; ) use();",
    "for (var require of stubs) use();",
    "declare const require: any;",
    "declare class require {}",
    "declare function require(id: string): any;",
    'import type require from "./x.ts";',
    'import { type require } from "./x.ts";',
    "import type require = stub.load;",
  ],
  replaced: [
    "var require = stub;",
    "var require = (id) => stub(id);",
    "var { require } = stub;",
    "var [require] = [stub], last = 1;",
    "var other = @LOAD, require = stub;",
    "var require = stub, other = LOAD;",
    "export var require = stub;",
  ],
  hidden: [
    'import require from "./x.ts";',
    'import { load as require } from "./x.ts";',
    "import require = stub.load;",
    "export const require = stub;",
    "export default function require() {}",
    "class require {}",
  ],
  loader: [
    "var require = globalThis.require;",
    "var require = module.createRequire(url);",
    "var require = require || stub;",
    "var require = flag ? stub : module.require;",
    "var { require } = module;",
  ],
} as const;
const HEAD_KINDS = ["open", "open", "replaced", "hidden", "loader"] as const;
const LOAD = 'require("node:crypto").randomUUID()';
const USE = `${LOAD};`;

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

const QUIET = [
  "clock.now();",
  "Math.max(1, 2);",
  "const { max, floor } = Math; max(1, floor(2));",
  "const { now } = clock; now();",
  "const { random } = (Math = stub);",
  "const o = { now() { return 1; }, random: 2 }; o.now();",
  "performance.mark(name);",
  "process.argv.length;",
  "crypto.subtle.digest(name, bytes);",
  'Math["max"](1, 2);',
  'Math["m" + "ax"](1, 2);',
  "Math[0];",
  "Date.parse(text); Date.UTC(2025, 1);",
  "value instanceof Date;",
  'import { createHash, createHmac, randomBytes } from "node:crypto"; createHash("sha256"); randomBytes(8);',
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
  "performance.timeOrigin;",
  "crypto.randomUUID();",
  "crypto.randomInt(8);",
  "process.hrtime.bigint();",
  "Math[max]();",
  "const { [key]: r } = Math;",
  "Reflect.construct(Date, []);",
  "Date.bind(null);",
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
  "follows a module loader through any chain of aliases",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x259_0008,
        runs: 4_000,
        gen: (t) => ({
          loader: t.pick(LOADERS) ?? LOADERS[0],
          wraps: Arr.makeBy(t.int(0, 2), () => t.int(0, WRAPS.length - 1)),
          hops: Arr.makeBy(t.int(0, 4), () => t.int(0, CARRY.length - 1)),
          reversed: t.int(0, 1) === 1,
          related: t.int(0, 3) > 0,
          prefix: t.pick(["", "node:"]) ?? "",
          loaded: t.int(0, LOADED.length - 1),
          breaks: Arr.makeBy(7, () => t.int(0, 2) === 0),
        }),
        prop: ({
          loader: [setup, start],
          wraps,
          hops,
          reversed,
          related,
          prefix,
          loaded,
          breaks,
        }) =>
          Effect.sync(() => {
            const wrapped = Arr.reduce(
              wraps,
              String(start),
              (inner, w) => WRAPS[w]?.(inner) ?? inner
            );
            const steps = Arr.map(
              hops,
              (h, i) =>
                CARRY[h]?.(`l${i + 1}`, i === 0 ? wrapped : `l${i}`) ?? ""
            );
            const held = hops.length === 0 ? wrapped : `l${hops.length}`;
            const specifier = related
              ? `${prefix}perf_hooks`
              : "./perf_hooks.ts";
            const code = breakLines(
              Arr.join(
                [
                  setup,
                  ...(reversed ? Arr.reverse(steps) : steps),
                  LOADED[loaded]?.(
                    `${held}("${specifier}")`,
                    "performance",
                    ".now"
                  ) ?? "",
                ],
                "\n"
              ),
              breaks
            );
            assertMarked(related ? code : Str.replaceAll("@", "")(code));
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

it.effect(
  "folds constant expressions and local const strings for dynamic member access and module loads",
  () =>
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
              assert.deepStrictEqual(
                linesOf('Math[`${"m"}${"ax"}`](1, 2);'),
                []
              );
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
    }),
  TIMEOUT
);

const INDIRECT_DATES = [
  "Date",
  "globalThis.Date",
  'globalThis["Da" + "te"]',
  "D",
] as const;
const DATE_HELPERS = ["bind", "call", "apply"] as const;

it.effect(
  "detects indirect wall-clock reads via Reflect and Date invocation helpers",
  () =>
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
    }),
  TIMEOUT
);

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

it.effect(
  "fails closed on unresolved computed property accesses on tracked globals and modules",
  () =>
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
        assert.isTrue(
          hasNondeterminismPotential(new Set(["crypto", api])),
          api
        );
      assert.isFalse(hasNondeterminismPotential(new Set(["foo", "bar"])));
    }),
  TIMEOUT
);
