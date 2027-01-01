import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { CARRY, ndOps, WRAPS } from "./fixtures.fake.ts";

const { assertMarked, breakLines, linesOf } = ndOps;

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

export const testNodeModuleImports = () =>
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
  });

export const testTypeOnlyAndAmbientImports = () =>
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
  });

export const testShadowedLoaderName = () =>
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
  });

export const testModuleLoaderAliasChains = () =>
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
            (h, i) => CARRY[h]?.(`l${i + 1}`, i === 0 ? wrapped : `l${i}`) ?? ""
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
  });
