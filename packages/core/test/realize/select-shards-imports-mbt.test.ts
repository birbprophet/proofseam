import { execFileSync, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { parse } from "@babel/parser";
import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as P from "effect/Predicate";
import * as R from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  type FormalSuite,
  type SourceTree,
  buildSelectOutput,
  closeFormalSuites,
  closeTriggers,
  helperFiles,
  loadFormalSuites,
  parseFormalSuites,
  readModules,
  selectPlan,
} from "../../../../.github/scripts/select-shards.ts";

const REPO_ROOT = path.resolve(import.meta.dirname, "../../../..");
const readPath = execFileSync("bash", ["-c", 'printf %s "$PATH"'], {
  encoding: "utf8",
});
const EMPTY_TRIGGERS = new Set<string>();
const SUITES = loadFormalSuites(path.join(REPO_ROOT, "specs.json"));
const BREAKS = Arr.makeBy(40, () => ({
  file: "docs/a.md",
  find: "a",
  replace: "b",
}));
const TEST_TIMEOUT_MS = 60_000;

const withTempRoot = <A>(fn: (root: string) => A): A => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "select-imports-mbt-"));
  try {
    return fn(root);
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
};

const WITNESS = "packages/core/test/witness";
const PRODUCTION = "packages/core/src/witness";
const HIDDEN_IMPORTS: ReadonlyArray<(specifier: string) => string> = [
  (s) => `const of = 12; const n = of / [await import("${s}")].length / 2;`,
  (s) =>
    `const async = 1; const n = async / [await import("${s}")].length / 2;`,
  (s) => `let get = 4; const n = get++ / [await import("${s}")].length / 2;`,
  (s) => `const from = 2; const n = from / 2; const q = "/"; import("${s}");`,
  (s) => `const o = {}; if (o) /"/u.test("a"); import("${s}"); const q = '"';`,
  (s) => `const f = () => { return\n/'/u.test("'") || import("${s}"); };`,
  (s) => `const f = async () => { await /* " */ import /* ( */ ("${s}"); };`,
];
const IMPORT_FORMS: ReadonlyArray<(specifier: string, id: number) => string> = [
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
const DECOYS = [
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
const UNLOADABLE_SOURCES = [
  "export const value = ;",
  'import { a b } from "./second.ts";',
] as const;
const ERASED_IMPORTS: ReadonlyArray<string> = [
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
  'declare module "x" { import { T } from "./leaf.ts"; }',
  'type A = 1; export type { A }\nimport type { T } from "./leaf.ts";',
  'const later = import(/* a */ "./le\\u0061f.ts" /* b */);',
];
const BAD_SOURCES = [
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
  'import a from "/packages/core/test/witness/leaf.ts";',
  'import a from "../../../../../leaf.ts";',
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
  "const later = require(name);",
  "const later = require?.(name);",
  'const later = require?.("./leaf.ts" + name);',
  'const later = require?.call(null, "./leaf.ts");',
  'const later = require.call(null, "./leaf.ts");',
  'const later = (0, require)("./leaf.ts");',
  'const load = require; load("./leaf.ts");',
  'const later = require?.["call"](null, "./leaf.ts");',
  'import { createRequire as make } from "node:module"; make(import.meta.url)("./leaf.ts");',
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
const GOOD_TARGETS = [
  ["./leaf.ts", [`${WITNESS}/leaf.ts`]],
  ["./le\\u0061f.ts", [`${WITNESS}/leaf.ts`]],
  ["./leaf", [`${WITNESS}/leaf.ts`]],
  ["./leaf.js", [`${WITNESS}/leaf.ts`]],
  ["./nested", [`${WITNESS}/nested/index.ts`]],
  ["../witness/data.json", [`${WITNESS}/data.json`]],
  ["@proofseam/core/witness", [`${WITNESS}/nested/index.ts`]],
  ["@proofseam/core/witness/leaf", [`${WITNESS}/leaf.ts`]],
  ["@proofseam/core/source/leaf", []],
  ["../../src/witness/leaf.ts", []],
  ["effect/Array", []],
  ["node:fs", []],
] as const;
const TWIN_ENDINGS = {
  js: [".js", ".jsx", ".ts", ".tsx", ".d.ts"],
  mjs: [".mjs", ".mts", ".d.mts"],
  cjs: [".cjs", ".cts", ".d.cts"],
} as const;
const EVERY_ENDING = [...R.values(TWIN_ENDINGS).flat(), ".json"];
const TWIN_IMPORTS: ReadonlyArray<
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
const FIXTURE_TSCONFIG = JSON.stringify({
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

const decodeMatrix = S.decodeUnknownSync(
  S.fromJsonString(
    S.Array(
      S.Struct({
        formal: S.Boolean,
        formal_scoped: S.optionalKey(S.Boolean),
        formal_slots: S.optionalKey(S.String),
        formal_total: S.optionalKey(S.Number),
      })
    )
  )
);

const closeAll = (
  cases: ReadonlyArray<{
    readonly suites: ReadonlyArray<FormalSuite>;
    readonly tree: SourceTree;
  }>
): ReadonlyArray<() => ReadonlyArray<FormalSuite>> => {
  const modules = readModules(
    Arr.flatMap(cases, ({ tree }, index) =>
      Arr.map(
        helperFiles(tree),
        ([file, source]) => [`${index}/${file}`, source] as const
      )
    )
  );
  return Arr.map(
    cases,
    ({ suites, tree }, index) =>
      () =>
        closeFormalSuites({
          suites,
          tree,
          modules: new Map(
            Arr.flatMap([...modules], ([key, parsed]) =>
              Str.startsWith(`${index}/`)(key)
                ? [[Str.slice(`${index}/`.length)(key), parsed] as const]
                : []
            )
          ),
        })
  );
};

const presentIn = (
  suites: ReadonlyArray<FormalSuite> | undefined,
  tree: SourceTree
): ReadonlyArray<string> =>
  Arr.filter([...(suites?.[0]?.closure ?? [])], (file) => tree.files.has(file));

const treeOf = (
  sources: Readonly<Record<string, string>>,
  symlinks: ReadonlyArray<string> = []
): SourceTree => {
  const all = new Map([
    ["tsconfig.json", FIXTURE_TSCONFIG],
    ...R.toEntries(sources),
  ]);
  return {
    files: new Set(all.keys()),
    symlinks: new Set(symlinks),
    read: (file) => {
      const source = all.get(file);
      assert.isDefined(source, file);
      return source;
    },
  };
};

const repoTree = (): SourceTree => {
  const files = new Set<string>(
    Arr.filter(fs.readdirSync(REPO_ROOT), (name) => Str.includes(".")(name))
  );
  const visit = (dir: string): void => {
    for (const entry of fs.readdirSync(path.join(REPO_ROOT, dir), {
      withFileTypes: true,
    })) {
      const file = `${dir}/${entry.name}`;
      if (entry.isFile()) files.add(file);
      else if (
        entry.isDirectory() &&
        !Arr.contains(["node_modules", "dist"], entry.name)
      )
        visit(file);
    }
  };
  for (const dir of [".github", "apps", "packages"]) visit(dir);
  return {
    files,
    symlinks: new Set(),
    read: (file) => fs.readFileSync(path.join(REPO_ROOT, file), "utf8"),
  };
};

const babelSpecifiers = (file: string, source: string): Array<string> => {
  const found = new Set<string>();
  const visit = (node: unknown): void => {
    if (Arr.isArray(node)) {
      for (const child of node) visit(child);
      return;
    }
    if (!P.isObject(node)) return;
    const type = P.hasProperty(node, "type") ? node.type : undefined;
    const key = type === "TSImportType" ? "argument" : "source";
    const request = P.hasProperty(node, key) ? node[key] : undefined;
    if (
      typeof type === "string" &&
      /^(?:Import|Export|TSImportType)/u.test(type) &&
      P.hasProperty(request, "value") &&
      typeof request.value === "string"
    )
      found.add(request.value);
    for (const child of R.values({ ...node })) visit(child);
  };
  visit(
    parse(source, {
      sourceType: "module",
      createImportExpressions: true,
      plugins: Str.endsWith("x")(file) ? ["typescript", "jsx"] : ["typescript"],
    }).program
  );
  return [...found].sort();
};

const slotsOf = (
  file: string,
  suites: ReadonlyArray<FormalSuite>
): ReadonlyArray<string> => {
  const plan = selectPlan({
    files: [file],
    triggers: closeTriggers({ triggers: EMPTY_TRIGGERS, suites: suites }),
  });
  assert.include(plan.ids, "formal", file);
  const out = buildSelectOutput({ ...plan, suites, changed: [file] });
  const ordered = Arr.sort(
    suites,
    Order.combine(
      Order.mapInput(Order.flip(Order.Number), (s: FormalSuite) => s.breaks),
      Order.mapInput(Order.String, (s: FormalSuite) => s.path)
    )
  );
  const entries = Arr.filter(out.matrix, (entry) => entry.formal);
  const pool =
    entries[0]?.formal_scoped === true
      ? Arr.filter(ordered, ({ inputs }) => inputs.has(file))
      : ordered;
  return Arr.flatMap(entries, (entry) => {
    assert.strictEqual(entry.formal_total, pool.length, file);
    return Arr.map(
      Str.split(" ")(entry.formal_slots ?? ""),
      (slot) => pool[Number(slot) - 1]?.path ?? slot
    );
  }).sort();
};

it.effect(
  "selects a suite for exactly the files its generated import graph reaches",
  () =>
    Effect.gen(function* () {
      const suiteFile = (index: number): string =>
        `${WITNESS}/n${index}.mbt.test.ts`;
      const plan = ({
        size,
        edges,
        aliased,
        decoy,
        covered,
        production,
        broken,
      }: {
        readonly size: number;
        readonly edges: ReadonlyArray<number>;
        readonly aliased: boolean;
        readonly decoy: number;
        readonly covered: number;
        readonly production: number;
        readonly broken: number;
      }) => {
        const nodeFile = (index: number): string => {
          if (index < 2) return suiteFile(index);
          const dir = index === production ? PRODUCTION : WITNESS;
          return `${dir}/n${index}.ts`;
        };
        const nodes = Arr.makeBy(size, (index) => index);
        const specifierOf = (from: number, to: number): string => {
          const file = nodeFile(to);
          if (aliased) {
            const scope = to === production ? "source" : "witness";
            return `@proofseam/core/${scope}/${path.posix.basename(file, ".ts")}`;
          }
          const dir = path.posix.dirname(nodeFile(from));
          const relative = path.posix.relative(dir, file);
          return Str.startsWith(".")(relative) ? relative : `./${relative}`;
        };
        const sources = R.fromEntries(
          Arr.map(nodes, (from) => [
            nodeFile(from),
            Arr.join(
              [
                DECOYS[(decoy + from) % DECOYS.length] ?? "",
                ...Arr.map(nodes, (to) => {
                  const form = IMPORT_FORMS[(edges[from * size + to] ?? 0) - 1];
                  return form === undefined
                    ? ""
                    : form(specifierOf(from, to), to);
                }),
                from === broken ? 'export * from "./missing.ts";' : "",
              ],
              "\n"
            ),
          ])
        );
        const reach = (roots: ReadonlyArray<number>) => {
          let seen = new Set(roots);
          for (const _ of nodes)
            seen = new Set([
              ...seen,
              ...Arr.filter(
                nodes,
                (to) =>
                  to !== production &&
                  Arr.some(
                    nodes,
                    (from) =>
                      from !== production &&
                      seen.has(from) &&
                      (edges[from * size + to] ?? 0) > 0
                  )
              ),
            ]);
          return seen;
        };
        const reached: ReadonlyArray<ReadonlySet<number>> = [
          reach([0, covered]),
          reach([1]),
        ];
        const suites = parseFormalSuites({
          mbt: {
            [nodeFile(0)]: { covers: [nodeFile(covered)] },
            [nodeFile(1)]: { covers: ["docs/a.md"], breaks: BREAKS },
          },
        });
        return {
          nodes,
          nodeFile,
          reached,
          suites,
          tree: treeOf(sources),
          fails:
            broken !== production &&
            Arr.some(reached, (set) => set.has(broken)),
        };
      };
      const verdict = yield* checkTape({
        seed: 0x246_0002,
        runs: 10,
        gen: (t) =>
          Arr.makeBy(20, () => {
            const size = t.int(3, 8);
            return {
              size,
              edges: Arr.makeBy(size * size, () =>
                t.int(0, 3) === 0 ? t.int(1, IMPORT_FORMS.length) : 0
              ),
              aliased: t.int(0, 1) === 1,
              decoy: t.int(0, DECOYS.length - 1),
              covered: t.int(2, size - 1),
              production: t.int(0, 1) === 1 ? t.int(2, size - 1) : -1,
              broken: t.int(0, 2) === 0 ? t.int(0, size - 1) : -1,
            };
          }),
        prop: (graphs) =>
          Effect.sync(() => {
            const plans = Arr.map(graphs, plan);
            const closers = closeAll(plans);
            for (const [
              index,
              { nodes, nodeFile, reached, fails },
            ] of plans.entries()) {
              const close = closers[index];
              assert.isDefined(close);
              if (fails) {
                assert.throws(close, /unresolved local import/u);
                continue;
              }
              const closed = close();
              for (const node of nodes) {
                const file = nodeFile(node);
                const expected = Arr.filter(
                  [0, 1],
                  (suite) => reached[suite]?.has(node) === true
                );
                if (expected.length > 0)
                  assert.deepStrictEqual(
                    slotsOf(file, closed),
                    Arr.map(expected, nodeFile),
                    file
                  );
                else
                  assert.isFalse(
                    closeTriggers({
                      triggers: EMPTY_TRIGGERS,
                      suites: closed,
                    }).has(file),
                    file
                  );
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const suitePath = `${WITNESS}/root.mbt.test.ts`;
      const caseOf = (source: string, hops = 0) => ({
        suites: parseFormalSuites({
          mbt: { [suitePath]: { covers: [suitePath] } },
        }),
        tree: treeOf(
          {
            [suitePath]: hops === 0 ? source : 'import "./hop1.ts";',
            [`${WITNESS}/hop1.ts`]:
              hops === 1 ? source : 'export * from "./hop2.ts";',
            [`${WITNESS}/hop2.ts`]: source,
            [`${WITNESS}/leaf.ts`]: "export {};",
            [`${PRODUCTION}/leaf.ts`]: 'export * from "./missing.ts";',
            [`${WITNESS}/data.json`]: "{ not code",
            [`${WITNESS}/le%61f.ts`]: "export {};",
            [`${WITNESS}/linked.ts`]: "export {};",
            ...R.fromEntries(
              Arr.map(["", ".txt", ".css"], (ending) => [
                `${WITNESS}/opaque${ending}`,
                'module.exports = require("./leaf.js");',
              ])
            ),
            [`${WITNESS}/nested/index.ts`]: "export {};",
          },
          [`${WITNESS}/linked.js`, "docs"]
        ),
      });
      const badCases = Arr.flatMap(BAD_SOURCES, (source) =>
        Arr.map([0, 1, 2], (hops) => ({ source, hops }))
      );
      const badClosers = closeAll(
        Arr.map(badCases, ({ source, hops }) => caseOf(source, hops))
      );
      const badVerdict = yield* exhaustive({
        axes: { index: Arr.range(0, badCases.length - 1) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const close = badClosers[index];
            assert.isDefined(close);
            assert.throws(close, undefined, undefined, badCases[index]?.source);
          }),
      });
      assert.strictEqual(badVerdict._tag, "Passed", JSON.stringify(badVerdict));
      const goodCases = [
        ...Arr.map(GOOD_TARGETS, ([specifier, files]) => ({
          source: `import "${specifier}";`,
          files: [...files],
        })),
        ...Arr.map(HIDDEN_IMPORTS, (form) => ({
          source: form("./leaf.ts"),
          files: [`${WITNESS}/leaf.ts`],
        })),
        ...Arr.map(ERASED_IMPORTS, (source) => ({
          source,
          files: [`${WITNESS}/leaf.ts`],
        })),
        ...Arr.map(
          [...DECOYS, "type A = 1; export type { A };", "export type B = {};"],
          (source) => ({ source, files: [] })
        ),
      ];
      const goodClosers = closeAll(
        Arr.map(goodCases, ({ source }) => caseOf(source))
      );
      const goodVerdict = yield* exhaustive({
        axes: { index: Arr.range(0, goodCases.length - 1) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const { source, files } = goodCases[index] ?? {};
            assert.deepStrictEqual(
              presentIn(goodClosers[index]?.(), caseOf(source ?? "").tree),
              [suitePath, ...(files ?? [])],
              source
            );
          }),
      });
      assert.strictEqual(
        goodVerdict._tag,
        "Passed",
        JSON.stringify(goodVerdict)
      );
      const twinFiles = Arr.dedupe(
        Arr.flatMap(TWIN_IMPORTS, ([, files]) => files)
      );
      const twinCases = Arr.flatMap(TWIN_IMPORTS, ([source, files]) =>
        Arr.map([twinFiles, ...Arr.map(files, Arr.of)], (present) => ({
          source,
          present,
          watched: Arr.map(files, (file) => `${WITNESS}/${file}`),
          expected: Arr.map(
            Arr.filter(present, (file) => Arr.contains(files, file)),
            (file) => `${WITNESS}/${file}`
          ).sort(),
        }))
      );
      const twinTree = (source: string, present: ReadonlyArray<string>) => ({
        ...caseOf(source),
        tree: treeOf({
          [suitePath]: source,
          ...R.fromEntries(
            Arr.map(
              present,
              (file) => [`${WITNESS}/${file}`, "export {};"] as const
            )
          ),
        }),
      });
      const twinClosers = closeAll(
        Arr.map(twinCases, ({ source, present }) => twinTree(source, present))
      );
      const twinVerdict = yield* exhaustive({
        axes: { index: Arr.range(0, twinCases.length - 1) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const twin = twinCases[index];
            assert.isDefined(twin);
            const { source, present, watched, expected } = twin;
            const closed = twinClosers[index]?.() ?? [];
            assert.isAbove(expected.length, 0, source);
            assert.deepStrictEqual(
              Arr.filter(
                presentIn(closed, twinTree(source, present).tree),
                (file) => file !== suitePath
              ).sort(),
              expected,
              source
            );
            for (const file of watched)
              assert.deepStrictEqual(slotsOf(file, closed), [suitePath], file);
          }),
      });
      assert.strictEqual(
        twinVerdict._tag,
        "Passed",
        JSON.stringify(twinVerdict)
      );
      const [closePackage] = closeAll([
        twinTree('import "./folder";', [
          "folder/index.ts",
          "folder/package.json",
        ]),
      ]);
      assert.isDefined(closePackage);
      assert.throws(closePackage, /unsupported package import/u);
      assert.throws(
        () =>
          closeFormalSuites({
            suites: parseFormalSuites({
              mbt: { [suitePath]: { covers: [`${WITNESS}/gone.ts`] } },
            }),
            tree: treeOf({ [suitePath]: "" }),
          }),
        /missing source file/u
      );
      for (const covered of ["docs/a.md", `${WITNESS}/linked.js`])
        assert.throws(
          () =>
            closeFormalSuites({
              ...caseOf("export {};"),
              suites: parseFormalSuites({
                mbt: { [suitePath]: { covers: [covered] } },
              }),
            }),
          /unsupported symbolic link/u
        );
    }),
  TEST_TIMEOUT_MS
);

it.effect(
  "closes every repository suite and selects it for undeclared harness edits",
  () =>
    Effect.gen(function* () {
      const tree = repoTree();
      const modules = readModules(helperFiles(tree));
      const closed = closeFormalSuites({ suites: SUITES, tree, modules });
      assert.strictEqual(closed.length, SUITES.length);
      const reached = Arr.filter(
        [...closeTriggers({ triggers: EMPTY_TRIGGERS, suites: closed })],
        (file) => /\.[cm]?[jt]sx?$/u.test(file) && tree.files.has(file)
      );
      const verdict = yield* exhaustive({
        axes: { file: reached },
        prop: ({ file }) =>
          Effect.sync(() => {
            const source = tree.read(file);
            const parsed = modules.get(file);
            if (parsed !== undefined) {
              assert.strictEqual(parsed.error, "", file);
              assert.deepStrictEqual(
                [...parsed.specifiers].sort(),
                babelSpecifiers(file, source),
                file
              );
            }
            const plan = selectPlan({
              files: [file],
              triggers: new Set([file]),
            });
            if (!plan.fullFormal)
              assert.deepStrictEqual(
                slotsOf(file, closed),
                Arr.map(
                  Arr.filter(
                    closed,
                    ({ closure }) => closure?.has(file) === true
                  ),
                  (suite) => suite.path
                ).sort(),
                file
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const isProduction = (file: string): boolean =>
        /^packages\/[^/]+\/src\//u.test(file);
      for (const { path: suite, inputs, closure = inputs } of closed)
        assert.deepStrictEqual(
          Arr.filter([...closure], isProduction),
          Arr.filter([...inputs], isProduction),
          suite
        );
      for (const file of [
        "packages/core/src/verifier/sandbox.ts",
        "packages/core/src/verifier/index.ts",
      ]) {
        const declared = Arr.map(
          Arr.filter(SUITES, ({ inputs }) => inputs.has(file)),
          (suite) => suite.path
        ).sort();
        assert.isAbove(declared.length, 0, file);
        assert.isBelow(declared.length, SUITES.length / 4, file);
        assert.deepStrictEqual(slotsOf(file, closed), declared, file);
      }

      const harnesses = Arr.filter(reached, (file) =>
        /^packages\/[^/]+\/test\/.*-harness\.ts$/u.test(file)
      );
      assert.isAbove(harnesses.length, 3);
      for (const harness of harnesses) {
        const undeclared = closeFormalSuites({
          suites: Arr.map(SUITES, (suite) => ({
            ...suite,
            inputs: new Set(
              Arr.filter([...suite.inputs], (file) => file !== harness)
            ),
          })),
          tree,
          modules,
        });
        const declared = Arr.map(
          Arr.filter(SUITES, ({ inputs }) => inputs.has(harness)),
          (suite) => suite.path
        ).sort();
        assert.isAbove(declared.length, 0, harness);
        assert.includeMembers(
          Arr.map(
            Arr.filter(
              undeclared,
              ({ closure }) => closure?.has(harness) === true
            ),
            (suite) => suite.path
          ),
          declared,
          harness
        );
        const { fullFormal } = selectPlan({
          files: [harness],
          triggers: EMPTY_TRIGGERS,
        });
        if (!fullFormal)
          assert.deepStrictEqual(
            slotsOf(harness, undeclared),
            declared,
            harness
          );
      }
    }),
  TEST_TIMEOUT_MS
);

it.effect(
  "selects suites from committed helper edits in full and blobless sparse clones",
  () =>
    Effect.gen(function* () {
      const suite = (name: string): string => `${WITNESS}/${name}.mbt.test.ts`;
      const script = ".github/scripts/select-shards.ts";
      const sources = {
        "tsconfig.json": FIXTURE_TSCONFIG,
        "docs/a.md": "a",
        "docs/b.md": "b",
        [script]: fs.readFileSync(path.join(REPO_ROOT, script), "utf8"),
        [suite("wide")]: "export {};",
        [suite("deep")]: 'import { a } from "./direct.ts";',
        [suite("alias")]: 'import "@proofseam/core/witness/aliased";',
        [`${WITNESS}/direct.ts`]: 'export * from "./second.ts";',
        [`${WITNESS}/second.ts`]: 'import "./cycle.ts"; export const a = 1;',
        [`${WITNESS}/cycle.ts`]: 'import "./second.ts"; import "./plain.js";',
        [`${WITNESS}/plain.js`]: HIDDEN_IMPORTS[0]?.("./hidden.js") ?? "",
        [`${WITNESS}/hidden.js`]: "export {};",
        [`${WITNESS}/plain.ts`]: "export {};",
        [`${WITNESS}/plain.js?raw`]: 'module.exports = require("./far.js");',
        [`${WITNESS}/far.js`]: "export {};",
        [`${WITNESS}/deep.js`]: "export {};",
        [`${WITNESS}/actual.js`]: 'require("./deep.js");',
        [`${WITNESS}/linked.ts`]: "export {};",
        [`${WITNESS}/opaque`]: 'module.exports = require("./hidden.js");',
        [`${WITNESS}/aliased.ts`]: "export {};",
        "specs.json": JSON.stringify({
          mbt: {
            [suite("wide")]: {
              covers: ["docs/a.md"],
              breaks: Arr.take(BREAKS, 3),
            },
            [suite("deep")]: {
              covers: [suite("deep")],
              breaks: Arr.map(Arr.take(BREAKS, 2), (edit) => ({
                ...edit,
                file: suite("deep"),
              })),
            },
            [suite("alias")]: { covers: [suite("alias")] },
          },
        }),
      };
      const unscoped = (slots: string) => ({ scoped: false, slots, total: 3 });
      const cases = [
        [`${WITNESS}/direct.ts`, " ", unscoped("2")],
        [`${WITNESS}/second.ts`, " ", unscoped("2")],
        [`${WITNESS}/cycle.ts`, " ", unscoped("2")],
        [`${WITNESS}/aliased.ts`, " ", unscoped("3")],
        [`${WITNESS}/cycle.ts`, 'import "./missing.ts";', unscoped("1 2 3")],
        ...Arr.map(
          UNLOADABLE_SOURCES,
          (source) =>
            [`${WITNESS}/cycle.ts`, source, unscoped("1 2 3")] as const
        ),
        [`${WITNESS}/plain.js`, " ", unscoped("2")],
        [`${WITNESS}/hidden.js`, " ", unscoped("2")],
        [`${WITNESS}/plain.js`, undefined, unscoped("2")],
        [`${WITNESS}/plain.ts`, undefined, unscoped("2")],
        [
          `${WITNESS}/plain.js`,
          'const helper = require("./opaque");',
          unscoped("1 2 3"),
        ],
        [
          `${WITNESS}/far.js`,
          " ",
          unscoped("1 2 3"),
          'require("./plain.js?raw");',
        ],
        [
          `${WITNESS}/deep.js`,
          " ",
          unscoped("1 2 3"),
          'require("./linked.js");',
        ],
        [`${WITNESS}/hidden.js`, undefined, unscoped("1 2 3")],
        [
          `${WITNESS}/plain.js`,
          "export interface Bad { value: number }",
          unscoped("1 2 3"),
        ],
        ["docs/a.md", " ", { scoped: true, slots: "1", total: 1 }],
        ["docs/b.md", " ", undefined],
      ] as const;
      const verdict = yield* exhaustive({
        axes: { blobless: [false, true] },
        prop: ({ blobless }) =>
          Effect.sync(() => {
            withTempRoot((root) => {
              const env = {
                PATH: readPath,
                HOME: root,
                GIT_CONFIG_GLOBAL: "/dev/null",
                GIT_CONFIG_NOSYSTEM: "1",
                GIT_AUTHOR_NAME: "t",
                GIT_AUTHOR_EMAIL: "t@example.com",
                GIT_COMMITTER_NAME: "t",
                GIT_COMMITTER_EMAIL: "t@example.com",
              };
              const origin = path.join(root, "origin");
              const git = (
                cwd: string,
                ...args: ReadonlyArray<string>
              ): string =>
                Str.trim(
                  execFileSync("git", [...args], {
                    cwd,
                    env,
                    encoding: "utf8",
                    stdio: ["ignore", "pipe", "pipe"],
                  })
                );
              fs.mkdirSync(origin);
              git(origin, "init", "-q", "-b", "main");
              git(origin, "config", "uploadpack.allowFilter", "true");
              for (const [file, source] of R.toEntries(sources)) {
                fs.mkdirSync(path.join(origin, path.dirname(file)), {
                  recursive: true,
                });
                fs.writeFileSync(path.join(origin, file), source);
              }
              fs.symlinkSync(
                "actual.js",
                path.join(origin, `${WITNESS}/linked.js`)
              );
              git(origin, "add", "-A");
              git(origin, "commit", "-q", "-m", "base");
              const base = git(origin, "rev-parse", "HEAD");
              const select = (input: {
                readonly cwd: string;
                readonly label: string;
                readonly from: string;
              }) => {
                const { cwd, label, from } = input;
                const result = spawnSync(process.execPath, [script], {
                  cwd,
                  env: {
                    ...env,
                    EVENT_NAME: "pull_request",
                    BASE: from,
                    GIT_NO_LAZY_FETCH: "1",
                  },
                  encoding: "utf8",
                });
                assert.strictEqual(
                  result.status,
                  0,
                  `${label}: ${result.stderr}`
                );
                const matrix = /^matrix=(.*)$/mu.exec(result.stdout)?.[1] ?? "";
                const formal = Arr.filter(
                  decodeMatrix(matrix),
                  (entry) => entry.formal
                );
                assert.isAtMost(formal.length, 1, label);
                return {
                  fallback: Str.includes("selecting every shard")(
                    result.stderr
                  ),
                  formal: Arr.map(formal, (entry) => ({
                    scoped: entry.formal_scoped,
                    slots: entry.formal_slots,
                    total: entry.formal_total,
                  }))[0],
                };
              };
              for (const [
                index,
                [file, extra, formal, setup],
              ] of cases.entries()) {
                if (blobless && index !== 1 && index !== 5) continue;
                git(origin, "reset", "-q", "--hard", base);
                if (setup !== undefined) {
                  fs.appendFileSync(
                    path.join(origin, `${WITNESS}/aliased.ts`),
                    `\n${setup}\n`
                  );
                  git(origin, "commit", "-q", "-a", "-m", "setup");
                }
                const from = git(origin, "rev-parse", "HEAD");
                if (extra === undefined) fs.rmSync(path.join(origin, file));
                else fs.appendFileSync(path.join(origin, file), `\n${extra}\n`);
                git(origin, "commit", "-q", "-a", "-m", "edit");
                const clone = path.join(root, `clone-${index}`);
                if (blobless) {
                  git(
                    root,
                    "clone",
                    "-q",
                    "--filter=blob:none",
                    "--no-checkout",
                    `file://${origin}`,
                    clone
                  );
                  git(
                    clone,
                    "sparse-checkout",
                    "set",
                    "--no-cone",
                    "specs.json",
                    script
                  );
                  git(clone, "checkout", "-q", "main");
                  assert.isFalse(
                    fs.existsSync(path.join(clone, "tsconfig.json"))
                  );
                }
                assert.deepStrictEqual(
                  select({ cwd: blobless ? clone : origin, label: file, from }),
                  { fallback: formal?.slots === "1 2 3", formal },
                  file
                );
              }
            });
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TEST_TIMEOUT_MS
);
