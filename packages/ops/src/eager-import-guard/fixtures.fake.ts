import * as Arr from "effect/Array";
import * as Predicate from "effect/Predicate";
import * as Rec from "effect/Record";

import { auditImports } from "./analyze.ts";

export const HEAD = `import * as fs from "node:fs";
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

export const reasonsOf = (
  files: Readonly<Record<string, string>>
): ReadonlyArray<string> =>
  Arr.map(
    auditImports({ sources: new Map(Rec.toEntries(files)) }),
    ({ file, reason }) => `${file}: ${reason}`
  );

export const RUNNERS = new Set(["runtime", "piped", "package"]);

export const reasons = (source: string) =>
  reasonsOf({ "src/a.ts": HEAD + source });

export const SINKS = {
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

export const EAGER = {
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
  defaulted: "function f(g = () => @) { g(); } f();",
  chained: "const f = (g = () => @, h = g) => h(); f();",
  unpacked: "function f({ g = () => @ } = {}) { g(); } f();",
  packed: "function f({ g } = { g: () => @ }) { g(); } f();",
  indexed: "function f([g = () => @] = []) { g(); } f();",
  redeclared: "function f(g = () => @) { var g; g(); } f();",
  shadowed:
    "function f(g = () => @) { var readFileSync, fs, def, launch, http, fetch, homedir, Parser, WebAssembly, Bun, globalThis, process, setTimeout; g(); } f();",
  reassigned: "let g; ({ g = () => @ } = {}); g();",
  stepped: "let g; for ({ g = () => @ } of [{}]) g();",
  caught: "try { throw {}; } catch ({ g = () => @ }) { g(); }",
  promoted:
    "class X { constructor(private g = () => @) { this.g(); } } new X();",
  own: "class X { static r() { @; } static { this.r(); } }",
  computedOwn: 'class X { static r() { @; } static { this["r"](); } }',
  initializer: "class X { static r() { return @; } static a = this.r(); }",
  arrowOwn: "class X { static r = () => @; static { (() => this.r())(); } }",
  selfAlias:
    "class X { static r() { @; } static { const self = this; self.r(); } }",
  unpackedOwn:
    "class X { static r() { @; } static { const { r } = this; r(); } }",
  handedOwn:
    "const f = (x) => x.r(); class X { static r() { @; } static { f(this); } }",
  nestedOwn:
    "class X { static r() { @; } static { class Y { static [this.r()] = 1; } } }",
  keyedOwn:
    "class X { static r() { @; } static { class Y { static [(() => this.r())()] = 1; } } }",
  transitive:
    "class X { static r() { @; } static q() { this.r(); } static { this.q(); } }",
  privateOwn: "class X { static #r() { @; } static { this.#r(); } }",
  expressed: "(class { static r() { @; } static { this.r(); } });",
  parent:
    "class B { static r() { @; } } class X extends B { static { super.r(); } }",
  inheritedOwn:
    "class B { static r() { @; } } class X extends B { static { this.r(); } }",
  fieldOwn:
    "class X { static b = () => () => @; static a = function () { this.b()(); }; static { this.a(); } }",
  curriedValue:
    "const o = { a: function () { this.b()(); }, b: () => () => @ }; o.a();",
  curriedMethod: "const o = { a() { this.b()(); }, b: () => () => @ }; o.a();",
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

export const LAZY = {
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
  defaulted: "export function f(g = () => @) { g(); }",
  unused: "function f(g = () => @) { return 1; } f();",
  own: "export class X { static r() { @; } static { this.a = 1; } }",
  foreign:
    "export class X { static r() { @; } static { (function () { this.r(); }); } }",
  lazy: "let a; export const f = () => (a ??= @);",
} as const;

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
  'class X { static { this.constructor("x")(); } }',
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

export const SAMPLES: ReadonlyArray<{
  readonly source: string;
  readonly refused: boolean;
}> = [
  ...Arr.map(REFUSED, (source) => ({ source, refused: true })),
  ...Arr.map(ACCEPTED, (source) => ({ source, refused: false })),
];

export const EXPORTS = {
  named: ["export const f = () => @;", "f"],
  renamed: ["const g = () => @; export { g as f };", "f"],
  default: ["export default () => @;", "default"],
  function: ["export default function g() { @; }", "default"],
} as const;

export const BRIDGES = {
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

export const USES = {
  named: (from: string, name: string) =>
    `import { ${name} as f } from "${from}"; f();`,
  namespace: (from: string, name: string) =>
    `import * as ns from "${from}"; ns.${name}();`,
  spread: (from: string) => `import * as ns from "${from}"; [ns].map(String);`,
  computed: (from: string) => `import * as ns from "${from}"; ns[String(1)]();`,
  idle: (from: string, name: string) =>
    `import { ${name} as f } from "${from}"; export const g = () => f();`,
} as const;

export const SAME_LINE = [
  ["(homedir(), homedir());", 2],
  ["homedir(); homedir();", 2],
  ["const f = () => homedir(); f(); f();", 2],
  ["const f = () => (homedir(), homedir()); f();", 2],
] as const;

export const FUTURE = ["TSFutureExpression", "FutureExpression"] as const;

export const HOSTS = {
  statement: "@;",
  lazy: "export const f = () => @;",
  argument: "String(@);",
  parameter: "export const f = (a = @) => a;",
  member: "export class X { a = @; }",
  type: "export type T = { [@]: 1 };",
  annotated: "export const f = (a: typeof HOLE) => a;",
} as const;

export const DEBRIS = ["none", "link", "bytes", "proof", "helper"] as const;

const finding = (entry: string, statement: number) => ({
  entry,
  statement,
  file: "b.ts",
  line: 1,
  offset: 7,
  reason: "uses x",
  via: [],
});

const graft = (value: unknown, type: string): unknown => {
  if (Arr.isArray(value)) return Arr.map(value, (item) => graft(item, type));
  if (!Predicate.isObject(value)) return value;
  const grafted = Rec.map(value, (item) => graft(item, type));
  return grafted["type"] === "Identifier" && grafted["name"] === "HOLE"
    ? { ...grafted, type }
    : grafted;
};

export const eagerFixtureOps = { finding, graft };
