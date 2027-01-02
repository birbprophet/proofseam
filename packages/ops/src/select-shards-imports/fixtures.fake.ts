import * as Arr from "effect/Array";
import * as R from "effect/Record";

export const EMPTY_TRIGGERS = new Set<string>();
export const BREAKS = Arr.makeBy(40, () => ({
  file: "docs/a.md",
  find: "a",
  replace: "b",
}));

export const WITNESS = "packages/ops/src/fixtures/witness";
export const PRODUCTION = "packages/core/src/witness";

export const HIDDEN_IMPORTS: ReadonlyArray<(specifier: string) => string> = [
  (s) => `const policyWithLoader = { require: require("${s}") };`,
  (s) => `const of = 12; const n = of / [await import("${s}")].length / 2;`,
  (s) =>
    `const async = 1; const n = async / [await import("${s}")].length / 2;`,
  (s) => `let get = 4; const n = get++ / [await import("${s}")].length / 2;`,
  (s) => `const from = 2; const n = from / 2; const q = "/"; import("${s}");`,
  (s) => `const o = {}; if (o) /"/u.test("a"); import("${s}"); const q = '"';`,
  (s) => `const f = () => { return\n/'/u.test("'") || import("${s}"); };`,
  (s) => `const f = async () => { await /* " */ import /* ( */ ("${s}"); };`,
];

export const IMPORT_FORMS: ReadonlyArray<
  (specifier: string, id: number) => string
> = [
  (s, id) => `import { a as a${id} } from "${s}";`,
  (s, id) => `import type {\n  A${id},\n  B${id},\n} from '${s}';`,
  (s, id) => `import d${id}, * as ns${id} from "${s}";`,
  (s) => `import "${s}";`,
  (s, id) => `export { a as b${id}, type C${id} } from "${s}";`,
  (s, id) => `export type { A as E${id} } from "${s}";`,
  (s) => `export * from "${s}";`,
  (s, id) => `export * as out${id} from "${s}";`,
  (s, id) => `type T${id} = import("${s}").T;`,
  (s, id) => `const later${id} = () => import("${s}");`,
  (s, id) => `const later${id} = \`\${await import(\`${s}\`)}\`;`,
  (s, id) => `const later${id} = () => require("${s}");`,
  (s, id) => `const later${id} = require /* ( */ ?. /* " */ ("${s}");`,
  ...Arr.map(HIDDEN_IMPORTS, (form) => (s: string) => `{ ${form(s)} }`),
];

export const DECOYS = [
  "const policy = { seamDependencies: { require: false } };",
  "const options = { enabled: true, /* key */ require: false };",
  '// import "./missing.ts";',
  '/* export * from "./missing.ts"; */',
  'const t = `import "./missing.ts"; ${[`export * from "./missing.ts"`].length}`;',
  "const q = 'import \"./missing.ts\"';",
  'const r = /[/"`]import "\\.\\/missing\\.ts"/u;',
  'const o = { import: "./missing.ts" }; o.import;',
  'const u = "import(\'./missing.ts\')"; // import("./missing.ts")',
  'const v = /import("\\.\\/missing\\.ts")/u;',
  'const w = "requ\\u0069re(1)"; const x = /[\\u0041-\\u{5a}]\\\\u0061/u;',
  "const y = `\\u0069mport`; const \\u540d = String.raw`\\u0061`;",
  "const local = 1; export { local }; export const half = (4 / 2) / 1;",
  'interface Edge { readonly kind: "import" | "require" | "dynamic-import"; }',
  'export type Reason = "ok" | "unresolved-import" | \'export-edge\' | `dynamic-import`;',
  'type Commented = /* import "./missing.ts" */ "dynamic-import";',
] as const;

const MALFORMED_SOURCES = [
  "export const value = ;",
  'import { a b } from "./leaf.ts";',
  'import { a, , b } from "./leaf.ts";',
  'import {} {} from "./leaf.ts";',
  'import a b from "./leaf.ts";',
  'import * from "./leaf.ts";',
  'export * as from "./leaf.ts";',
  'export { a b } from "./leaf.ts";',
  'import type { , } from "./leaf.ts";',
] as const;

export const ERASED_IMPORTS: ReadonlyArray<string> = [
  'import type { T } from "./le\\u0061f.ts";',
  "import type { T } from './le\\x61f.ts';",
  'import type { T } from "./le\\\naf.ts";',
  'import type T from /* " */ "./leaf.ts";',
  'import type // don\'t\n * as T from "./leaf.ts";',
  'import type { /* don\'t; */ from, type as as } from "./leaf.ts";',
  'import type { \\u0061 as b, "b-c" as c, 名前 } from "./leaf.ts"',
  'import { type T } from "./le\\u0061f.ts";',
  'export type { T } from "./le\\u0061f.ts";',
  'export type { "a;b" as T } from "./leaf.ts";',
  'export type /* = */ * from "./le\\u0061f.ts";',
  'export type * as T from "./leaf.ts";',
  'type T = import(/* " */ "./le\\u0061f.ts").T;',
  'let a: typeof import("./leaf.ts", { with: { "resolution-mode": "require" } });',
  'type Tmpl = `dynamic-import-${import("./leaf.ts").T}`;',
  'declare module "x" { import { T } from "./leaf.ts"; }',
  'type A = 1; export type { A }\nimport type { T } from "./leaf.ts";',
  'const later = import(/* a */ "./le\\u0061f.ts" /* b */);',
];

export const ROOT_DECOYS = [
  "effect/invalid name",
  "@proofseam/unknown",
  "#internal",
  ".hidden",
  "caf\u00e9/leaf",
] as const;

export const BAD_SOURCES = [
  ...Arr.flatMap([".", ".."], (specifier) => [
    `import "${specifier}";`,
    `export type * from "${specifier}";`,
    `const later = require("${specifier}");`,
  ]),
  ...Arr.map(ROOT_DECOYS, (specifier) => `import "${specifier}";`),
  'import "./leaf.ts" "./leaf.ts";',
  "const a = 1 const b = 2;",
  "export const value;",
  ...MALFORMED_SOURCES,
  'import { a } from "./missing.ts";',
  'export * from "./missing.ts";',
  'export { a } from "./missing.ts";',
  'import "./missing.ts";',
  'const later = import("./missing.ts");',
  'import a from "@proofseam/unknown";',
  'import a from "#internal";',
  'import a from "@proofseam/core/source/missing";',
  'export * from "../../src/witness/missing.ts";',
  'import a from "/packages/ops/src/fixtures/witness/leaf.ts";',
  'import a from "../../../../../../leaf.ts";',
  'import a = require("./leaf.ts");',
  'const flag = 1; const a = await import(/* first */ flag ? "./hop1.ts" : /* second */ "./leaf.ts");',
  'const flag = 1; const a = await import(// "./leaf.ts")\n flag ? "./hop1.ts" : "./leaf.ts");',
  'const flag = 1; const a = await import(/* "./leaf.ts") */ flag);',
  'type T = import(/* "./leaf.ts") */ typeof name).T;',
  'import type { T } from "./miss\\u0069ng.ts";',
  'export type { T } from "./miss\\u0069ng.ts";',
  'export type * from "./miss\\u0069ng.ts";',
  'import { type T } from "./miss\\u0069ng.ts";',
  'type T = import("./miss\\u0069ng.ts").T;',
  'declare module "x" { import a = require("./leaf.ts"); }',
  'declare module "x" { import { T } from "./miss\\u0069ng.ts"; }',
  "const later = import(name);",
  "const policy = { seamDependencies: { require: require(name) } };",
  "const loader = enabled ? require : fallback;",
  "const later = require(name);",
  "const later = require?.(name);",
  'const later = require?.("./leaf.ts" + name);',
  'const later = require?.call(null, "./leaf.ts");',
  'const later = require.call(null, "./leaf.ts");',
  'const later = (0, require)("./leaf.ts");',
  'const load = require; load("./leaf.ts");',
  'const later = require?.["call"](null, "./leaf.ts");',
  'import { createRequire as make } from "node:module"; make(import.meta.url)("./leaf.ts");',
  'import { createRequire } from "node:module"; const req = createRequire(import.meta.url); req("./leaf.ts");',
  'import { createRequire } from "node:module"; const req = createRequire(import.meta.url); req("@proofseam/core");',
  'import { createRequire } from "node:module"; const req = createRequire(import.meta.url); req(name);',
  'import { createRequire } from "node:module"; const req = createRequire(import.meta.url); const leak = req;',
  'import { createRequire } from "node:module"; export const req = createRequire(import.meta.url); req("effect");',
  'import { createRequire } from "node:module"; export /* */ const req = createRequire(import.meta.url); req("effect");',
  'import { createRequire } from "node:module"; export //\nconst req = createRequire(import.meta.url); req("effect");',
  'import { createRequire } from "node:module"; const \u00e9 = createRequire(import.meta.url); \u00e9("effect");',
  'import { createRequire } from "node:module"; const req = createRequire(import.meta.url); req("module");',
  'import { createRequire } from "node:module"; const req = createRequire(import.meta.url); req("node:module");',
  'import { createRequire } from "node:module"; createRequire(import.meta.url)("node:module");',
  'import { createRequire } from "node:module"; let req = createRequire(import.meta.url); req("effect");',
  'import { createRequire } from "node:module"; const req = createRequire("/"); req("effect");',
  'import { createRequire } from "node:module"; createRequire(import.meta.url)("./leaf.ts");',
  'import { createRequire } from "./leaf.ts"; const req = createRequire(import.meta.url); req("effect");',
  'const later = require("./opaque");',
  'import "./le%61f.ts";',
  'import "./linked.js";',
  'import "./linked";',
  'require(".\\\\leaf.js");',
  'require("..\\\\witness\\\\leaf.js");',
  'import type { T } from ".\\\\leaf.js";',
  'import "FILE:///leaf.js";',
  'import " ./leaf.js";',
  'require("effect/../../leaf.js");',
  ...Arr.map(
    [
      "",
      "/leaf.js",
      "invalid name",
      "\\u0000leaf.js",
      "./leaf.js",
      "../leaf.js",
      "a/",
      "a/..",
      "a\\n",
    ],
    (subpath) => `import "effect/${subpath}";`
  ),
  'requ\\u0069re("./leaf.ts");',
  'const load = requ\\u0069re; load("./leaf.ts");',
  'const load = \\u{72}equire; load("./leaf.ts");',
  'import { create\\u0052equire as make } from "node:module"; make("/")("./leaf.ts");',
  ...Arr.flatMap(["?raw", "#part", "?", "%20", "\\\\x"], (tail) => [
    `import "./leaf.ts${tail}";`,
    `const later = require("./leaf.ts${tail}");`,
    `import type { T } from "@proofseam/core/helpers/leaf.ts${tail}";`,
  ]),
  'const later = require?.("./opaque.txt");',
  'import a from "./opaque.css";',
  "const of = 1; const n = of / [await import(name)].length / 2;",
  'const later = import("./leaf.ts" + name);',
  "const later = import(`./${name}.ts`);",
  "import { a } from",
  "export * from leaf;",
  "const s = 'open",
  "const t = `open",
  "const t = `${open`;",
  "const r = /open",
  "/* open",
  "const o = { a: [1) };",
  "const o = {",
] as const;

export const GOOD_TARGETS = [
  ["./leaf.ts", [`${WITNESS}/leaf.ts`]],
  ["./le\\u0061f.ts", [`${WITNESS}/leaf.ts`]],
  ["./leaf", [`${WITNESS}/leaf.ts`]],
  ["./leaf.js", [`${WITNESS}/leaf.ts`]],
  ["./nested", [`${WITNESS}/nested/index.ts`]],
  ["../witness/data.json", [`${WITNESS}/data.json`]],
  ["@proofseam/core/witness", [`${WITNESS}/nested/index.ts`]],
  ["@proofseam/core/witness/leaf", [`${WITNESS}/leaf.ts`]],
  ["@proofseam/core/source/leaf", []],
  ["../../../../core/src/witness/leaf.ts", []],
  [
    "../../../../core/src/witness/aid.fake.ts",
    [`${PRODUCTION}/aid.fake.ts`, `${PRODUCTION}/leaf.mbt.test.ts`],
  ],
  ["./", [`${WITNESS}/index.ts`]],
  ["../", ["packages/ops/src/fixtures/index.ts"]],
  ["effect/Array", []],
  ["@effect/platform-node/NodeServices", []],
  ["effect/.hidden/a..b", []],
  ["node:fs", []],
] as const;

const TWIN_ENDINGS = {
  js: [".js", ".jsx", ".ts", ".tsx", ".d.ts"],
  mjs: [".mjs", ".mts", ".d.mts"],
  cjs: [".cjs", ".cts", ".d.cts"],
} as const;
const EVERY_ENDING = [...R.values(TWIN_ENDINGS).flat(), ".json"];

export const TWIN_IMPORTS: ReadonlyArray<
  readonly [source: string, files: ReadonlyArray<string>]
> = [
  ...Arr.flatMap(R.toEntries(TWIN_ENDINGS), ([ending, twins]) =>
    Arr.map(
      [
        `import { a } from "./twin.${ending}";`,
        `import type { T } from "./tw\\u0069n.${ending}";`,
        `export type * from "./twin.${ending}";`,
        `const a = await import("@proofseam/core/helpers/twin.${ending}");`,
      ],
      (source) => [source, Arr.map(twins, (twin) => `twin${twin}`)] as const
    )
  ),
  [
    'import type { T } from "./twin";',
    Arr.map(EVERY_ENDING, (ending) => `twin${ending}`),
  ],
  [
    'import { a } from "./folder";',
    Arr.map(EVERY_ENDING, (ending) => `folder/index${ending}`),
  ],
  ['import a from "./page.css";', ["page.d.css.ts"]],
];

export const FIXTURE_TSCONFIG = JSON.stringify({
  compilerOptions: {
    paths: {
      "@proofseam/core/*": ["./packages/core/absent/*.ts"],
      "@proofseam/core/witness": [`./${WITNESS}/nested/index.ts`],
      "@proofseam/core/witness/*": [`./${WITNESS}/*.ts`],
      "@proofseam/core/helpers/*": [`./${WITNESS}/*`],
      "@proofseam/core/source/*": [`./${PRODUCTION}/*.ts`],
    },
  },
});
