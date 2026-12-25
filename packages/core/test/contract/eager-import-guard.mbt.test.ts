import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { auditImports } from "../../scripts/eager-import-guard/analyze.ts";
import { checkEagerImports } from "../../scripts/eager-import-guard/check.ts";
import { settle } from "../../scripts/eager-import-guard/debt.ts";
import { exhaustive } from "../exhaustive.ts";

const TIMEOUT = 60_000;
const ROOT = path.resolve(import.meta.dirname, "../../../..");
const SCRIPT = "packages/core/scripts/eager-import-guard.ts";
const HEAD = `import * as fs from "node:fs";
import def, { readFileSync } from "node:fs";
import { spawnSync as launch } from "node:child_process";
import * as http from "node:http";
import { homedir } from "node:os";
import { Parser } from "web-tree-sitter";
import * as E from "effect/Effect";
import * as Fx from "effect";
import * as A from "effect/Array";
import * as L from "effect/Layer";
import * as S from "effect/Schema";
import { dual } from "effect/Function";
`;

const reasonsOf = (
  files: Readonly<Record<string, string>>
): ReadonlyArray<string> =>
  Arr.map(
    auditImports(new Map(Rec.toEntries(files))),
    ({ file, reason }) => `${file}: ${reason}`
  );
const RUNNERS = new Set(["runtime", "piped", "package"]);
const reasons = (source: string) => reasonsOf({ "src/a.ts": HEAD + source });

const SINKS = {
  read: ['readFileSync("x")', "readFileSync"],
  namespace: ['fs.writeFileSync("x", "")', "fs.writeFileSync"],
  default: ['def.rmSync("x")', "def.rmSync"],
  computed: ['fs["readFileSync"]("x")', "fs.readFileSync"],
  dynamic: ['fs["read" + "FileSync"]("x")', "fs.*"],
  spawn: ['launch("x")', "launch"],
  network: ['http.get("x")', "http.get"],
  fetch: ['fetch("x")', "fetch"],
  environment: ["homedir()", "homedir"],
  wasm: ["Parser.init()", "Parser.init"],
  compile: ["new WebAssembly.Module(b)", "WebAssembly.Module"],
  bun: ['Bun.file("x")', "Bun.file"],
  global: ['globalThis.fetch("x")', "globalThis.fetch"],
  code: ['eval("1")', "eval"],
  loader: ['require("fs")', "require"],
  hidden: ['process.getBuiltinModule("fs")', "process.getBuiltinModule"],
  timer: ["setTimeout(f, 1)", "setTimeout"],
} as const;

const EAGER = {
  statement: "@;",
  exported: "export const a = @;",
  default: "export default @;",
  arrow: "(() => @)();",
  generator: "function* g() { @; } [...g()];",
  asynchronous: "const f = async () => { await 1; @; }; f();",
  hoisted: "f(); function f() { @; }",
  optional: "const f = () => @; f?.();",
  bound: "const f = () => @; f.call(null);",
  curried: "const mk = () => () => @; mk()();",
  kept: "const mk = () => () => @; const f = mk(); f();",
  field: "class X { static a = @; }",
  block: "class X { static { @; } }",
  constructed: "class X { constructor() { @; } } new X();",
  instance: "class X { a = @; } new X();",
  inherited: "class B { a = @; } class X extends B {} new X();",
  heritage: "class X extends (@, Object) {}",
  key: "const o = { [String(@)]: 1 };",
  getter: "const o = { get a() { return @; } }; o.a;",
  coerced: "`${{ toString() { return String(@); } }}`;",
  iterated: "const o = { [Symbol.iterator]: () => @ }; [...o];",
  tagged: "const t = () => @; t`x`;",
  template: "`${@}`;",
  callback: "[1].map(() => @);",
  library: "A.map([1], () => @);",
  microtask: "Promise.resolve().then(() => @);",
  method: "const o = { a: () => o.b(), b: () => @ }; o.a();",
  frozen: "const o = Object.freeze({ a: () => @ }); o.a();",
  dual: "const f = dual(2, () => @); f(1, 2);",
  assigned: "let f; f = () => @; f();",
  attached: "const o = {}; o.f = () => @; o.f();",
  aliased: "const o = {}; const p = o; p.f = () => @; o.f();",
  handed: "const f = (o) => { o.f = () => @; }; const o = {}; f(o); o.f();",
  upgraded: "const mk = () => () => @; [mk(), mk()()];",
  returned: "const mk = () => ({ f: () => @ }); mk().f();",
  stored: 'const m = new Map(); m.set("a", () => @); m.get("a")();',
  parameter: "const f = (a = @) => a; f();",
  destructured: "const { a = @ } = {};",
  thrown: "try { throw () => @; } catch (e) { e(); }",
  looped: "for (const f of [() => @]) f();",
  branch: "if (true) { @; }",
  enumerated: "enum N { A = @ }",
  namespaced: "namespace N { @; }",
  runtime: "E.runSync(E.sync(() => @));",
  piped: "E.sync(() => @).pipe(E.runSync);",
  package: "Fx.Effect.runSync(E.sync(() => @));",
  schema: 'S.decodeSync(S.String.check(S.makeFilter(() => @)))("x");',
  argument: "E.sync(@);",
  cached: "E.runSync(E.cached(E.succeed(@)));",
} as const;

const LAZY = {
  arrow: "export const f = () => @;",
  declared: "export function f() { @; }",
  sync: "export const a = E.sync(() => @);",
  gen: "export const a = E.gen(function* () { @; });",
  fn: 'export const f = E.fn("x")(function* () { @; });',
  mapped: "export const a = E.void.pipe(E.map(() => @), E.asVoid);",
  layer: "export const a = L.effect(1, E.sync(() => @));",
  memo: "export const a = E.runSync(E.cached(E.sync(() => @)));",
  dual: "export const f = dual(2, () => @);",
  frozen: "export const o = Object.freeze({ a: () => @ });",
  method: "export const o = { a() { return @; } };",
  instance: "export class X { a = @; b() { return @; } }",
  curried: "const mk = () => () => @; export const f = mk();",
  stored: 'const m = new Map(); m.set("a", () => @);',
  lazy: "let a; export const f = () => (a ??= @);",
} as const;

it.effect(
  "refuses every sink in every position that importing runs and allows it once deferred",
  () =>
    Effect.gen(function* () {
      const positions = [
        ...Arr.map(Rec.toEntries(EAGER), ([name, shape]) => ({
          name,
          shape,
          eager: true,
        })),
        ...Arr.map(Rec.toEntries(LAZY), ([name, shape]) => ({
          name,
          shape,
          eager: false,
        })),
      ];
      const verdict = yield* exhaustive({
        axes: { sink: Rec.keys(SINKS), position: positions },
        prop: ({ sink, position }) =>
          Effect.sync(() => {
            const [call, label] = SINKS[sink];
            const source = Str.replaceAll("@", call)(position.shape);
            const problems = reasons(source);
            const refusal = RUNNERS.has(position.name)
              ? /runs an effect through/u
              : `src/a.ts: uses ${label} during module evaluation`;
            if (position.eager)
              assert.isTrue(
                Arr.some(problems, (problem) =>
                  typeof refusal === "string"
                    ? problem === refusal
                    : refusal.test(problem)
                ),
                `${source}\n${Arr.join(problems, "\n")}`
              );
            else assert.deepStrictEqual(problems, [], source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const REFUSED = [
  "await 1;",
  "for await (const x of []) x;",
  'import("node:fs");',
  'process.env["X"] = "1";',
  "delete process.env.X;",
  "Object.assign(process.env, {});",
  "const p = process; p.env.X = 1;",
  "const { env } = process;",
  "process.exitCode = 1;",
  "fs.x = 1;",
  "Array.prototype.x = 1;",
  '(() => {}).constructor("x")();',
  'import.meta.require("fs");',
  "const { runSync } = E; runSync(E.void);",
  "const run = E.runSync; run(E.void);",
  "E.runPromise(E.void);",
  "E.runSync(E.cached(E.void), 1);",
  "const o = { cached: (x) => x }; E.runSync(o.cached(E.void));",
  'import * as Console from "effect/Console"; Console.log("x");',
  "const cached = (x) => x; E.runSync(cached(E.void));",
  "const f = readFileSync; f();",
  "const { readFileSync: f } = fs; f();",
  "[1].map(readFileSync);",
  "{ const readFileSync = 1; } readFileSync();",
  "const f = (fetch) => fetch; f(1); fetch();",
  "declare const Bun: { x: 1 }; Bun.x;",
  "unknownGlobal;",
  "export const = ;",
  'import "node:fs";',
  'import { x } from "unreviewed";',
  'import { type x } from "unreviewed";',
  'import { x } from "./gone.ts";',
  'export * from "./gone.ts";',
  'import x = require("fs");',
] as const;
const ACCEPTED = [
  "export const a = fs.constants.O_RDONLY;",
  "export const a = `${process.platform}-${process.arch}`;",
  "export const a = import.meta.url;",
  "export const read = readFileSync;",
  'export const a = typeof Bun === "undefined";',
  "export type T = typeof readFileSync;",
  "{ const fetch = () => 1; fetch(); }",
  "const f = (process) => process.env; f({});",
  "export const a = A.map([1], (n) => n + 1);",
  'export const later = () => import("node:fs");',
  "const o = { a: 1 }; o.a = 2; delete o.a;",
] as const;

const SAMPLES: ReadonlyArray<{
  readonly source: string;
  readonly refused: boolean;
}> = [
  ...Arr.map(REFUSED, (source) => ({ source, refused: true })),
  ...Arr.map(ACCEPTED, (source) => ({ source, refused: false })),
];

it.effect(
  "separates module evaluation effects from the pure code beside them",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          sample: SAMPLES,
        },
        prop: ({ sample }) =>
          Effect.sync(() => {
            const problems = reasons(sample.source);
            if (sample.refused) assert.isNotEmpty(problems, sample.source);
            else assert.deepStrictEqual(problems, [], sample.source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isNotEmpty(auditImports(new Map()));
    }),
  TIMEOUT
);

const EXPORTS = {
  named: ["export const f = () => @;", "f"],
  renamed: ["const g = () => @; export { g as f };", "f"],
  default: ["export default () => @;", "default"],
  function: ["export default function g() { @; }", "default"],
} as const;
const BRIDGES = {
  direct: (name: string) => ({ from: "./leaf.ts", name, files: {} }),
  named: (name: string) => ({
    from: "./hop.ts",
    name: "h",
    files: { "src/hop.ts": `export { ${name} as h } from "./leaf.ts";` },
  }),
  star: (name: string) => ({
    from: "./hop.ts",
    name,
    files: {
      "src/hop.ts": `export * from "./leaf.ts"; export { default } from "./leaf.ts";`,
    },
  }),
  imported: (name: string) => ({
    from: "./hop.ts",
    name: "h",
    files: {
      "src/hop.ts": `import { ${name} as g } from "./leaf.ts"; export const h = g;`,
    },
  }),
  cyclic: (name: string) => ({
    from: "./hop.ts",
    name: "h",
    files: {
      "src/hop.ts": `import "effect"; export * from "./a.ts"; export { ${name} as h } from "./leaf.ts";`,
    },
  }),
} as const;
const USES = {
  named: (from: string, name: string) =>
    `import { ${name} as f } from "${from}"; f();`,
  namespace: (from: string, name: string) =>
    `import * as ns from "${from}"; ns.${name}();`,
  spread: (from: string) => `import * as ns from "${from}"; [ns].map(String);`,
  computed: (from: string) => `import * as ns from "${from}"; ns[String(1)]();`,
  idle: (from: string, name: string) =>
    `import { ${name} as f } from "${from}"; export const g = () => f();`,
} as const;

it.effect(
  "follows a call through imports and re-exports to the module that performs it",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          exported: Rec.keys(EXPORTS),
          bridge: Rec.keys(BRIDGES),
          use: Rec.keys(USES),
        },
        prop: ({ exported, bridge, use }) =>
          Effect.sync(() => {
            const [shape, name] = EXPORTS[exported];
            const hop = BRIDGES[bridge](name);
            const problems = Arr.filter(
              reasonsOf({
                "src/a.ts": USES[use](hop.from, hop.name),
                "src/leaf.ts":
                  HEAD + Str.replaceAll("@", 'readFileSync("x")')(shape),
                ...hop.files,
              }),
              Str.startsWith("src/leaf.ts")
            );
            assert.deepStrictEqual(
              problems,
              use === "idle"
                ? []
                : ["src/leaf.ts: uses readFileSync during module evaluation"],
              JSON.stringify({ exported, bridge, use })
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const finding = (entry: string, line: number) => ({
  entry,
  file: "b.ts",
  line,
  reason: "uses x",
  via: [],
});

it.effect(
  "accepts recorded debt only at its exact count and entry module",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { owed: [0, 1, 2, 3], seen: [0, 1, 2, 3], same: [true, false] },
        prop: ({ owed, seen, same }) =>
          Effect.sync(() => {
            const findings = Arr.map(Arr.take([1, 2, 3], seen), (line) =>
              finding(`${same ? "a" : "c"}.ts:${String(line)}`, line)
            );
            const debt = new Map(
              owed === 0 ? [] : [["a.ts: uses x", owed] as const]
            );
            const problems = settle({ findings, debt });
            const exact = same ? owed === seen : owed === 0 && seen === 0;
            assert.strictEqual(problems.length === 0, exact);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const shared = `const f = () => readFileSync("x");\n`;
      for (const calls of [1, 2, 3])
        assert.strictEqual(
          reasons(shared + Str.repeat(calls)("f();\n")).length,
          calls
        );
    }),
  TIMEOUT
);

const Manifest = Schema.fromJsonString(
  Schema.Struct({
    guard: Schema.Struct({ steps: Schema.Array(Schema.Json) }),
  })
);

const DEBRIS = ["none", "link", "bytes"] as const;
const runGuard = (args: ReadonlyArray<string>) =>
  spawnSync("bun", ["run", SCRIPT, ...args], { cwd: ROOT, encoding: "utf8" });

it.effect(
  "runs in the guard lane and fails on an effect, a paid debt, or an unreadable file",
  () =>
    Effect.acquireUseRelease(
      Effect.sync(() =>
        fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "eager-"))
      ),
      (dir) =>
        Effect.gen(function* () {
          const manifest = yield* Schema.decodeEffect(Manifest)(
            fs.readFileSync(path.join(ROOT, "toolchain.manifest.json"), "utf8")
          );
          assert.deepInclude(manifest.guard.steps, {
            name: "eager-import",
            cmd: "bun",
            args: ["run", SCRIPT],
          });
          const clean = runGuard([]);
          assert.strictEqual(clean.status, 0, clean.stdout + clean.stderr);

          const verdict = yield* exhaustive({
            axes: { waits: [true, false], debris: DEBRIS },
            prop: ({ waits, debris }) =>
              Effect.sync(() => {
                const src = path.join(dir, "packages/core/src");
                fs.rmSync(src, { recursive: true, force: true });
                fs.mkdirSync(src, { recursive: true });
                const file = path.join(src, "a.mts");
                fs.writeFileSync(file, waits ? "await 1;\n" : "export {};\n");
                const extra = path.join(src, "b.ts");
                if (debris === "link") fs.symlinkSync(file, extra);
                if (debris === "bytes")
                  fs.writeFileSync(extra, Buffer.from([0xff]));
                const { exitCode, text } = checkEagerImports(dir);
                assert.strictEqual(exitCode, 1);
                const readable = debris === "none";
                assert.strictEqual(
                  Str.includes("cannot check")(text),
                  !readable
                );
                assert.strictEqual(
                  Str.includes("b.ts is not a regular file")(text),
                  debris === "link"
                );
                assert.strictEqual(
                  Str.includes("src/a.mts:1: awaits")(text),
                  readable && waits
                );
                assert.strictEqual(
                  Str.includes("debt is paid")(text),
                  readable
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          assert.strictEqual(runGuard([dir]).status, 1);
        }),
      (dir) =>
        Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
    ),
  TIMEOUT
);
