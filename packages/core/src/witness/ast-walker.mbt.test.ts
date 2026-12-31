import { readFileSync } from "node:fs";
import * as path from "node:path";

import { parse } from "@babel/parser";
import { assert, beforeAll, describe, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Str from "effect/String";
import { Language, Parser } from "web-tree-sitter";

import {
  type AstChildEntry,
  type AstNodeClassification,
  type AstNodeClassificationTable,
  type AstNodeLocation,
  type AstWalkContext,
  type AstWalkControl,
  type AstWalkerAdapter,
  type AstWalkerPreset,
  type AstWalkInput,
  type AstWalkResult,
  auditSyntax,
  type ClassificationOutcome,
  classifyAstNodeKind,
  classifyWithPreset,
  JS_AST_METADATA_KEYS,
  JS_GRAMMAR,
  type JsNode,
  jsChildEntries,
  jsKind,
  jsPatternParts,
  type NodeRole,
  RUST_GRAMMAR,
  RUST_WALKER_PRESET,
  rustGenericRole,
  rustRole,
  type RustTreeNode,
  TS_JS_WALKER_PRESET,
  type UnhandledAstNode,
  walkAst,
} from "./ast-walker.ts";
import { scanJsProgram } from "./dx.ts";
import {
  classifyTsProfile,
  classifyTsProgram,
  extractJsModule,
  parseJsSync,
} from "./js-parse.ts";
import {
  analyzeNondeterminism,
  nondeterminismOffsets,
} from "./nondeterminism.ts";
import {
  canTriggerObligation,
  collectExportedFunctions,
} from "./obligation-helpers.ts";
import {
  findUnhandledObligationNodes,
  hasObligationTrigger,
} from "./obligation-syntax.ts";
import {
  analyzeObligations,
  detectTautologicalObligations,
} from "./obligation-tautology.ts";

const TIMEOUT = 60_000;

const iterableOf = <T>(items: Iterable<T>): Iterable<T> => ({
  [Symbol.iterator]: () => items[Symbol.iterator](),
});

const TS_FILE = "src/math/case.ts";
const RS_FILE = "programs/vault/math/case.rs";
const CJS_FILE = "src/math/case.cjs";
const CTS_FILE = "src/math/case.cts";
const TSX_FILE = "src/math/case.tsx";

interface Site {
  readonly file: string;
  readonly opaque: boolean;
  readonly render: (literal: string) => string;
}

const site =
  (file: string, opaque = false) =>
  (render: Site["render"]): Site => ({ file, opaque, render });

const RUST_CONFIG = "use anchor_lang::Clock; fn f(config: Clock) -> u64";
const RUST_SIZED =
  "struct S<const M: usize>; impl<const M: usize> S<M> { const N: usize = 1; }";
const TS_CONFIG =
  'import { config } from "@acme/governed"; export const f = () =>';

const SITES: ReadonlyArray<Site> = [
  ...Arr.map(
    [
      (n: string) => `fn f(x: i64) -> i64 { x * -${n} }`,
      (n: string) => `fn f(x: u64) -> u64 { scale::<${n}>(x) }`,
      (n: string) => `fn f(x: u64) -> u64 { scale::<{ ${n} }>(x) }`,
      (n: string) =>
        `fn f(x: [u8; 32], t: (u8, u8)) -> u8 { t.0 + t.5 + ${n} }`,
      (n: string) => `struct A(pub(crate) u64, #[x] u8); const B: u8 = ${n};`,
      (n: string) => `${RUST_CONFIG} { 10u64.pow(config.decimals) * ${n} }`,
      (n: string) => `${RUST_CONFIG} { u64::pow(10, config.decimals) * ${n} }`,
      (n: string) => `#[repr(C, align(${n}))] struct A;`,
      (n: string) => `#[cfg_attr(test, repr(align(${n})))] struct A;`,
      (n: string) => `#[cfg_attr(any(${n}), derive(Debug))] struct A;`,
      (n: string) => `#[cfg_attr(${n}, derive(Debug))] struct A;`,
      (n: string) => `#[cfg(any(unix, ${n}))] fn f() {}`,
      (n: string) =>
        `#[derive(Debug, a::B)] #[repr(u8)] #[allow(clippy::x, ${n})] struct A;`,
      (n: string) => `#[fee(${n})] fn f() {}`,
      (n: string) => `#![fee = ${n}]`,
      (n: string) =>
        `#![feature(test)] use a::{test, unix}; #[cfg(any(unix, test))] #[cfg_attr(all(unix, test), derive(Debug), fee(${n}))] fn f() {}`,
      (n: string) => `fn f(#[fee(${n})] a: u8) { g(S { #[fee(${n})] b: a }); }`,
      (n: string) =>
        `struct A(#[fee(${n})] u8); struct B { #[fee(${n})] c: u8 }`,
      (n: string) => `enum E { #[fee(${n})] A(#[fee(${n})] u8) }`,
      (n: string) => `fn f(a: u8) { match a { #[fee(${n})] b => {} } }`,
      (n: string) => `fn f<#[fee(${n})] T>(a: T) {}`,
      (n: string) => `${RUST_SIZED} type A = [u8; S::<${n}>::N];`,
      (n: string) => `${RUST_SIZED} fn f(a: [[u8; 32]; S::<${n}>::N]) {}`,
    ],
    site(RS_FILE)
  ),
  ...Arr.map(
    [
      (n: string) => `struct A(m!(${n}));`,
      (n: string) => `fn f(x: u64) -> u64 { scale::<m!(${n})>(x) }`,
      (n: string) => `fn f() -> u64 { 3u64.pow(${n}) }`,
    ],
    site(RS_FILE, true)
  ),
  ...Arr.map(
    [
      (n: string) => `export const f = (x: number) => x * -${n};`,
      (n: string) => `${TS_CONFIG} 10 ** config.decimals * ${n};`,
      (n: string) => `${TS_CONFIG} Math.pow(10, config.decimals) * ${n};`,
      (n: string) => `class A { m(@dec(${n}) x: number) { return x; } }`,
      (n: string) =>
        `abstract class A { abstract p: 5; abstract f({ a }: B<5>): 5; q = ${n}; }`,
    ],
    site(TS_FILE)
  ),
  site(TSX_FILE)((n) => `const a = <A b={${n}} c='7' {...d}>e{f}<></></A>;`),
  site(CJS_FILE)((n) => `{ a.b(a.c, ${n}); }`),
  site(CJS_FILE, true)((n) => `with (a) { b(${n}); }`),
  site(TS_FILE)(
    (n) => `abstract class A { abstract f({ a = ${n} }: B): void; }`
  ),
  site(TS_FILE)(
    (n) =>
      `import { b } from "./rates"; declare function f(b: B, { [${n}]: a }: B): void;`
  ),
  site(TS_FILE)((n) => `type F = ({ [${n}]: a }: B) => void;`),
  site(TS_FILE)((n) => `type F = ({ a: [b = ${n}] }: B) => void;`),
  site(
    CTS_FILE,
    true
  )((n) => `interface A { [function () { with (a) { b(${n}); } }]: B; }`),
  site(TS_FILE)(
    (n) => `interface A { [Symbol.iterator](): B; [${n}]: B; 7: B; }`
  ),
];

const TS_IMPORTS: ReadonlyArray<(name: string, module: string) => string> = [
  (k, m) => `import { ${k} } from "${m}";`,
  (k, m) => `import ${k} = require("${m}");`,
];

const TS_NESTS: ReadonlyArray<(imported: string, use: string) => string> = [
  (i, u) => `${i} ${u}`,
  (i, u) => `declare module "m" { ${i} ${u} }`,
  (i, u) => `declare module "m" { ${i} namespace N { ${u} } }`,
  (i, u) => `declare module "m" { ${i} } declare module "n" { ${i} ${u} }`,
];

const TS_TYPE_KEYS: ReadonlyArray<(name: string) => string> = [
  (k) => `interface A { [${k}]: number; }`,
  (k) => `interface A { [${k}](): void; }`,
  (k) => `type A = { a: { [${k}]: B }[] };`,
  (k) => `function f(a: { [${k}]: B }): void;`,
  (k) => `class A { a: { [${k}]: B }; }`,
];

const TS_HEADERS: ReadonlyArray<(type: string, body: string) => string> = [
  (t, b) => `function f(x: any) { switch (x as ${t}) { default: ${b} } }`,
  (t, b) => `function f(x: any) { switch (g(x) as ${t}[]) { case x: ${b} } }`,
  (t, b) => `function f(a: ${t}, x: any) { ${b} }`,
  (t, b) => `function f({ a }: B<${t}>, x: any) { ${b} }`,
  (t, b) => `function f(x: any): ${t} { ${b} }`,
  (t, b) => `function f<T extends ${t}>(x: any) { ${b} }`,
  (t, b) => `const f = async (a: ${t}, x: any) => { ${b} };`,
  (t, b) => `class A { static m(a: ${t}, x: any): void { ${b} } }`,
  (t, b) => `class A { constructor(private a: ${t}, x: any) { ${b} } }`,
  (t, b) => `const o = { set a(x: ${t}) { ${b} } };`,
  (t, b) => `try {} catch (x) { let a: ${t}; { ${b} } }`,
  (t, b) => `for (const a of x as ${t}[]) { ${b} }`,
];

const TS_SHADOWS = [
  "",
  "const RATE = x;",
  "let RATE;",
  "const { RATE } = x;",
  "function RATE() {}",
  "class RATE {}",
] as const;

const TS_LOCALS: ReadonlyArray<(name: string, module: string) => string> = [
  (k, m) =>
    `interface A { [() => { const ${k} = require("${m}"); type C = { [${k}]: B }; }]: B }`,
  (k, m) =>
    `import { ${k} } from "${m}"; interface A { [a as { [${k}]: B }]: B }`,
  (k, m) =>
    `function f() { const ${k} = require("${m}"); let a: { [${k}]: B }; }`,
  (k, m) =>
    `const f = () => { { const ${k} = require("${m}"); type A = { [${k}]: B }; } };`,
  (k, m) =>
    `class A { static { const ${k} = require("${m}"); interface C { [${k}]: B } } }`,
  (k, m) =>
    `switch (a) { case b: const ${k} = require("${m}"); type A = { [${k}]: B }; }`,
  (k, m) =>
    `for (const ${k} = require("${m}"); ; ) { type A = { [${k}]: B }; }`,
  (k, m) =>
    `try {} catch { const ${k} = require("${m}"); type A = { [${k}]: B }; }`,
];

const TS_BINDINGS: ReadonlyArray<(name: string) => string> = [
  (k) => `function f({ [${k}]: x }: any): void {}`,
  (k) => `abstract class A { abstract f({ [${k}]: x }: any): void; }`,
  (k) => `abstract class A { abstract f([{ a: { [${k}]: x } }]: any): void; }`,
  (k) => `class A { f({ [${k}]: x }: any): void; f(a: any) {} }`,
  (k) => `declare class A { f({ [${k}]: x }: any): void; }`,
  (k) => `declare function f({ [${k}]: x }: any): void;`,
  (k) => `export declare function f(...[{ [${k}]: x }]: any): void;`,
  (k) => `interface A { [${k}](): void; }`,
  (k) => `interface A { readonly [${k}]?: number; }`,
  (k) => `type A = { a: { get [${k}](): number } }[];`,
  (k) => `type F = new ({ [${k}]: x }: any) => void;`,
  (k) =>
    `function f(a: { [${k}]: B }): C<{ [${k}]: D }> { return a as { [${k}]: E }; }`,
  (k) => `declare namespace N { function f({ [${k}]: x }: any): void; }`,
];

const RUST_PATHS: ReadonlyArray<(path: string) => string> = [
  (k) => `type A = [u8; ${k}];`,
  (k) => `fn f(a: &[[u8; ${k}]]) {}`,
  (k) => `struct A { b: [u8; ${k}] }`,
  (k) => `fn f() { let a: [u8; ${k}] = b; }`,
  (k) => `#[fee(${k})] fn f() {}`,
  (k) => `#[cfg_attr(test, cfg_attr(unix, fee(${k})))] struct A;`,
  (k) => `enum E { #[fee(${k})] A }`,
  (k) => `use other::derive; #[derive(${k})] struct A;`,
  (k) => `#[fee = ${k}] struct A;`,
];

const gate = (file: string, source: string): C.ZeroMagicConstantVerdict =>
  W.evaluateZeroMagicConstantGate({
    schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
    policy: {
      mathPaths: [file],
      governedConfigModules: ["@acme/governed", "crate::config"],
    },
    files: [{ path: file, source }],
  });

const parseJs = (source: string): JsNode => ({
  ...parse(source, {
    sourceType: "module",
    createParenthesizedExpressions: true,
    plugins: [
      "estree",
      "decorators-legacy",
      "typescript",
      ...(Str.includes("</")(source) ? (["jsx"] as const) : []),
    ],
  }).program,
});

const loadRust = async (): Promise<Language> => {
  await W.prepareRustAnalyzer();
  return Language.load(
    readFileSync(
      path.resolve(
        import.meta.dirname,
        "../../node_modules/tree-sitter-rust/tree-sitter-rust.wasm"
      )
    )
  );
};

const JS_SYNTAX = [
  "export { a } from 'b' with { type: 'json' }; export * as c from 'd' with { type: 'json' }; import e from 'f' with { type: 'json' };",
  "import d, * as ns from 'a'; import { x as y } from 'b'; export * from 'c';",
  "const y = 1; export { y }; export default class {} export const z = 1; export = z;",
  "import r = require('d'); import q = ns.b; export as namespace N;",
  "abstract class A<T> extends B<T> implements I<T> { abstract p: T; abstract m(a: T): void; f(a: T): void; f() {} }",
  "class A extends B { #p = 1; static { this.#p; } constructor(@dec a, private b: T) { super(); } @dec m() { this.m(); } [k: string]: T; get q() { return #p in this; } }",
  "enum E { A = 1, B } declare module 'm' { const v: 1; } namespace N.M { f(); } declare function g(a: T): a is T;",
  "type A<in T extends B = C> = T extends infer U ? U[] : [a: U, b?: 1, ...U[]]; type B = { readonly [K in keyof T]?: `a${T}` } & (this | typeof a | import('b').C);",
  "type K = any | unknown | never | void | undefined | null | object | symbol | bigint | number | string | boolean | T['a'] | 1 | -1n | unique symbol;",
  "#!/usr/bin/env node\nconst a = <T>b + class { c = 1 }; type L = { a: T }; type U = intrinsic;",
  "interface I<T> extends J<T> { (a: T): T; new (a: T): T; m(): T; readonly p: T; [k: string]: T } type F = (a: T) => T; type G = abstract new () => T;",
  "for (;;) { break; } for (const a in b) continue; for (const a of b) {} while (a) {} do {} while (a); l: for (;;) continue l;",
  "if (a) debugger; else ; switch (a) { case b: default: } try { throw a; } catch ({ b }) {} finally {} { let a; }",
  "async function* f({ a = b, [c]: d, ...e }, [g, , ...h]) { yield* a; await b; return new.target; } const i = () => import.meta, j = function () {};",
  "a = (b as T, c satisfies T, d!, e<T>, a?.b?.[c]?.(d)); b ||= !c && d ? e : `f${g}`; h`i`; delete j[k]; l++; [m, n.o] = [...p, /q/u, null, true, 'r', 1n];",
  "new A<T>({ b, [c]: d, ...e, get f() { return g; }, h() {} }); import('i', j); using s = t;",
  "const e = <A b='c' d={e} f:g {...h}>i{/**/}{j}{...k}<><L.M /></></A>;",
] as const;

const MODEL_ROLES = [
  "inert",
  "structural",
  "structural",
  "structural",
  "unhandled",
  "value",
] as const;

interface ModelNode {
  readonly id: number;
  readonly role: NodeRole;
  readonly parent: ModelNode | undefined;
  readonly children: Array<ModelNode>;
}

const ancestors = (node: ModelNode): ReadonlyArray<ModelNode> =>
  node.parent === undefined ? [] : [...ancestors(node.parent), node.parent];

describe("@proofseam/core shared fail-closed AST walker MBT", () => {
  let rust: Language;
  beforeAll(async () => {
    rust = await loadRust();
  });

  it.effect(
    "agrees with an ancestor oracle on which nodes are unhandled or unreached",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x299_0001,
          runs: 400,
          gen: (t) =>
            Arr.makeBy(14, () => ({
              parent: t.pick([0, 1, 2, 3, 4, 5, 6, 7]) ?? 0,
              role: t.pick(MODEL_ROLES) ?? "value",
              settled: t.pick([false, false, false, true]) ?? false,
            })),
          prop: (rows) =>
            Effect.sync(() => {
              const root: ModelNode = {
                id: 0,
                role: "structural",
                parent: undefined,
                children: [],
              };
              const nodes = [root];
              const settled = new Set<unknown>();
              for (const row of rows) {
                const parent = nodes[row.parent % nodes.length] ?? root;
                const node: ModelNode = {
                  id: nodes.length,
                  role: row.role,
                  parent,
                  children: [],
                };
                parent.children.push(node);
                nodes.push(node);
                if (row.settled) settled.add(node.id);
              }
              const seen: Array<string> = [];
              auditSyntax<ModelNode>({
                grammar: {
                  childrenOf: (node) => node.children,
                  idOf: (node) => node.id,
                  roleOf: (node) => node.role,
                },
                root,
                settled,
                unhandled: (node) => seen.push(`unhandled:${String(node.id)}`),
                unreached: (node) => seen.push(`unreached:${String(node.id)}`),
              });
              const expected = Arr.flatMap(nodes, (node) => {
                const above = ancestors(node);
                if (Arr.some(above, (a) => a.role !== "structural")) return [];
                if (node.role === "unhandled")
                  return [`unhandled:${String(node.id)}`];
                return node.role === "value" &&
                  !Arr.some([...above, node], (a) => settled.has(a.id))
                  ? [`unreached:${String(node.id)}`]
                  : [];
              });
              assert.deepStrictEqual(new Set(seen), new Set(expected));
              assert.strictEqual(seen.length, expected.length);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "classifies every named node kind of the pinned Rust grammar",
    () =>
      Effect.gen(function* () {
        const kinds = Arr.dedupe(
          Arr.filter(
            Arr.makeBy(rust.nodeTypeCount, (id) =>
              rust.nodeTypeIsNamed(id) && rust.nodeTypeIsVisible(id)
                ? (rust.nodeTypeForId(id) ?? "")
                : ""
            ),
            Str.isNonEmpty
          )
        );
        assert.isAbove(kinds.length, 150);
        const verdict = yield* exhaustive({
          axes: { kind: kinds, alien: [false, true] as const },
          prop: ({ kind, alien }) =>
            Effect.sync(() => {
              const name = alien ? `future_${kind}` : kind;
              assert.strictEqual(rustRole(name) === "unhandled", alien, name);
              if (alien) assert.strictEqual(rustGenericRole(name), "unhandled");
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        const generic = yield* exhaustive({
          axes: {
            row: [
              ["block", "constant"],
              ["integer_literal", "constant"],
              ["negative_literal", "constant"],
              ["type_arguments", "type"],
              ["array_type", "type"],
              ["type_identifier", "type"],
              ["lifetime", "inert"],
              ["primitive_type", "inert"],
              ["macro_invocation", "unhandled"],
            ] as const,
          },
          prop: ({ row: [kind, role] }) =>
            Effect.sync(() => {
              assert.strictEqual(rustGenericRole(kind), role, kind);
            }),
        });
        assert.strictEqual(generic._tag, "Passed", JSON.stringify(generic));
      }),
    TIMEOUT
  );

  it.effect(
    "handles every JavaScript, TypeScript, and JSX form and refuses unknown kinds anywhere",
    () =>
      Effect.gen(function* () {
        const unhandled = (root: JsNode): ReadonlyArray<string> => {
          const out: Array<string> = [];
          auditSyntax({
            grammar: JS_GRAMMAR,
            root,
            settled: new Set(),
            unhandled: (node) => out.push(jsKind(node)),
            unreached: () => undefined,
          });
          return out;
        };
        const verdict = yield* exhaustive({
          axes: {
            source: JS_SYNTAX,
            alien: [
              undefined,
              { type: "DoExpression" },
              { type: "TSFutureType" },
              { value: 5 },
            ] as const,
          },
          prop: ({ source, alien }) =>
            Effect.sync(() => {
              const program = parseJs(source);
              const root: JsNode = {
                type: "Program",
                __proto__: { inherited: { type: "DoExpression" } },
                body: [
                  program,
                  { type: "ExpressionStatement", expression: alien },
                ],
              };
              assert.deepStrictEqual(
                unhandled(root),
                alien === undefined ? [] : [jsKind(alien)],
                source
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "visits every default, key, decorator, and target of nested binding patterns",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x299_0002,
          runs: 300,
          gen: (t) =>
            Arr.makeBy(
              6,
              () =>
                t.pick([
                  "array",
                  "default",
                  "key",
                  "nested",
                  "rest",
                ] as const) ?? "default"
            ),
          prop: (layers) =>
            Effect.sync(() => {
              const planted: Array<string> = [];
              let pattern = "leaf";
              for (const [i, layer] of layers.entries()) {
                const literal = String(1000 + i);
                if (layer === "array") pattern = `[, ${pattern}]`;
                else if (layer === "nested") pattern = `{ n: ${pattern} }`;
                else if (layer === "rest") pattern = `[...${pattern}]`;
                else {
                  planted.push(literal);
                  pattern =
                    layer === "key"
                      ? `{ [${literal}]: ${pattern} }`
                      : `{ d: ${pattern} = ${literal} }`;
                }
              }
              pattern = Str.replaceAll(/\} = (\d+) = \d+/gu, "} = $1")(pattern);
              for (const [source, count] of [
                [`function f(${pattern}) {}`, planted.length],
                [`const ${pattern} = input;`, planted.length],
                [`(${pattern} = input);`, planted.length],
                [`try {} catch (${pattern}) {}`, planted.length],
                [`for (const ${pattern} of input) {}`, planted.length],
              ] as const) {
                if (Str.includes("(leaf = input)")(source)) continue;
                const { violations } = gate(TS_FILE, source);
                assert.deepStrictEqual(
                  Arr.dedupe(Arr.map(violations, (v) => v.expression)).length,
                  count,
                  `${source}: ${JSON.stringify(violations)}`
                );
                assert.isTrue(
                  Arr.every(
                    violations,
                    (v) => v.code === "hardcoded-magic-constant"
                  ),
                  source
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const name = {
          type: "Identifier",
          decorators: [{ type: "Decorator" }],
        };
        const parts = jsPatternParts({
          type: "TSParameterProperty",
          parameter: {
            type: "ArrayPattern",
            elements: [
              null,
              { type: "AssignmentPattern", left: name, right: name },
              { type: "RestElement", argument: { type: "MemberExpression" } },
              {
                type: "ObjectPattern",
                properties: [
                  { type: "Property", value: { type: "FuturePattern" } },
                ],
              },
            ],
          },
        });
        const events = Arr.map(
          parts,
          ({ node, part }) => `${part}:${jsKind(node)}`
        );
        assert.deepStrictEqual(events, [
          "expression:Decorator",
          "initializer:AssignmentPattern",
          "expression:MemberExpression",
          "key:Property",
          "expression:FuturePattern",
        ]);
      }),
    TIMEOUT
  );

  it.effect(
    "keeps comments out of Rust children and separates literals",
    () =>
      Effect.gen(function* () {
        const parser = new Parser();
        parser.setLanguage(rust);
        const comments = ["", "/* a */ ", "// b\n", "/// c\n"] as const;
        const verdict = yield* exhaustive({
          axes: {
            before: comments,
            after: comments,
            literal: ["5", "1.5", "0x2710", "x"] as const,
          },
          prop: ({ before, after, literal }) =>
            Effect.sync(() => {
              const tree = parser.parse(
                `fn f() { g(${before}${literal}, ${after}7); }`
              );
              assert.isNotNull(tree);
              const values: Array<string> = [];
              auditSyntax({
                grammar: RUST_GRAMMAR,
                root: tree.rootNode,
                settled: new Set(),
                unhandled: (node) => values.push(node.type),
                unreached: (node) => values.push(node.text),
              });
              assert.deepStrictEqual(
                values,
                literal === "x" ? ["7"] : [literal, "7"]
              );
              const call = tree.rootNode.descendantsOfType("arguments")[0];
              assert.isDefined(call);
              assert.strictEqual(RUST_GRAMMAR.childrenOf(call).length, 2);
              tree.delete();
            }),
        });
        parser.delete();
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "accepts a literal at any inspected site exactly when it is trivial and refuses opaque syntax",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            site: SITES,
            literal: ["1", "5", "10000", "0x2710"] as const,
            comment: ["", "/* c */", "/* c */ /* 7 */ "] as const,
          },
          prop: ({ site, literal, comment }) =>
            Effect.sync(() => {
              const source = site.render(`${comment}${literal}`);
              const { accepted, violations } = gate(site.file, source);
              assert.strictEqual(
                accepted,
                literal === "1" && !site.opaque,
                `${source}: ${JSON.stringify(violations)}`
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "judges a name in any binding or type position by the module that supplies it",
    () =>
      Effect.gen(function* () {
        const ts = yield* exhaustive({
          axes: {
            render: TS_BINDINGS,
            module: ["@acme/governed", "./rates"] as const,
            name: ["RATE", "rate", "config"] as const,
          },
          prop: ({ render, module, name }) =>
            Effect.sync(() => {
              const source = `import { ${name} } from "${module}"; ${render(name)}`;
              const { accepted, violations } = gate(TS_FILE, source);
              assert.strictEqual(
                accepted,
                module === "@acme/governed",
                `${source}: ${JSON.stringify(violations)}`
              );
            }),
        });
        assert.strictEqual(ts._tag, "Passed", JSON.stringify(ts));
        const scoped = yield* exhaustive({
          axes: {
            nest: TS_NESTS,
            bind: TS_IMPORTS,
            use: TS_TYPE_KEYS,
            module: ["@acme/governed", "./rates"] as const,
          },
          prop: ({ nest, bind, use, module }) =>
            Effect.sync(() => {
              const source = nest(bind("RATE", module), use("RATE"));
              const { accepted, violations } = gate(TS_FILE, source);
              assert.strictEqual(
                accepted,
                module === "@acme/governed",
                `${source}: ${JSON.stringify(violations)}`
              );
            }),
        });
        assert.strictEqual(scoped._tag, "Passed", JSON.stringify(scoped));
        const shadowed = yield* exhaustive({
          axes: {
            header: TS_HEADERS,
            shadow: TS_SHADOWS,
            module: ["@acme/governed", "./rates"] as const,
          },
          prop: ({ header, shadow, module }) =>
            Effect.sync(() => {
              const body = header("{ [RATE]: number }", shadow);
              const source = `import { RATE } from "${module}"; ${body}`;
              const { accepted, violations } = gate(TS_FILE, source);
              assert.strictEqual(
                accepted,
                module === "@acme/governed",
                `${source}: ${JSON.stringify(violations)}`
              );
            }),
        });
        assert.strictEqual(shadowed._tag, "Passed", JSON.stringify(shadowed));
        const local = yield* exhaustive({
          axes: {
            render: TS_LOCALS,
            module: ["@acme/governed", "./rates"] as const,
          },
          prop: ({ render, module }) =>
            Effect.sync(() => {
              const source = render("RATE", module);
              const { accepted, violations } = gate(TS_FILE, source);
              assert.strictEqual(
                accepted,
                module === "@acme/governed",
                `${source}: ${JSON.stringify(violations)}`
              );
            }),
        });
        assert.strictEqual(local._tag, "Passed", JSON.stringify(local));
        const rs = yield* exhaustive({
          axes: {
            render: RUST_PATHS,
            module: ["crate::config", "crate::fees"] as const,
            imported: [false, true] as const,
          },
          prop: ({ render, module, imported }) =>
            Effect.sync(() => {
              const source = imported
                ? `use ${module}::RATE; ${render("RATE")}`
                : render(`${module}::RATE`);
              const { accepted, violations } = gate(RS_FILE, source);
              assert.strictEqual(
                accepted,
                module === "crate::config",
                `${source}: ${JSON.stringify(violations)}`
              );
            }),
        });
        assert.strictEqual(rs._tag, "Passed", JSON.stringify(rs));
      }),
    TIMEOUT
  );

  it.effect(
    "matches recursive iteration on live children and late-bound handlers",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            form: ["array", "iterable", "custom"] as const,
            depth: [0, 1, 4],
            width: [0, 2, 5],
            mode: [
              "replace",
              "grow",
              "shrink",
              "missing",
              "getter",
              "receiver",
              "next",
              "bind",
              "install",
              "stop",
              "error",
            ] as const,
          },
          prop: ({ form, depth, width, mode }) =>
            Effect.sync(() => {
              const run = (recursive: boolean) => {
                const events: Array<string> = [];
                const entry = (node: string) => ({ node, edge: node });
                const live = [entry("A"), entry("B")];
                let replaceNext = () => {};
                if (mode === "missing") {
                  live.length = 1;
                  live.length = 2;
                }
                if (mode === "getter")
                  Object.defineProperty(live, 1, {
                    get() {
                      events.push("getter");
                      throw new RangeError("second");
                    },
                  });
                const tree = new Map([
                  ["root", live],
                  ["A", Arr.makeBy(width, (i) => entry(`leaf${i}`))],
                ]);
                let root = "root";
                for (let i = 0; i < depth; i += 1) {
                  const parent = `wrap${i}`;
                  tree.set(parent, [entry(root), entry("B")]);
                  root = parent;
                }
                const entriesOf = (node: string) => {
                  const children = tree.get(node) ?? [];
                  if (mode === "bind" && node === "root") {
                    const siblings = [
                      { node: "A", edge: "0" },
                      { node: "unknown", edge: "1" },
                    ];
                    if (form === "array") return siblings;
                    const raw = siblings.values();
                    const done = () => ({ done: true });
                    const next = Object.assign(() => raw.next(), {
                      bind: () => done,
                      call: done,
                      apply: done,
                    });
                    Object.defineProperty(siblings, Symbol.iterator, {
                      value: () => ({ next }),
                    });
                    return siblings;
                  }
                  if (mode === "next" && node === "root" && form !== "array") {
                    const iterator = children[Symbol.iterator]();
                    Object.defineProperty(children, Symbol.iterator, {
                      value: () => iterator,
                    });
                    replaceNext = () => {
                      iterator.next = () => ({ done: true, value: undefined });
                    };
                    return children;
                  }
                  if (form === "array") return children;
                  Object.defineProperty(children, Symbol.iterator, {
                    value: function* () {
                      try {
                        for (let i = 0; i < children.length; i += 1) {
                          events.push(`read ${node} ${i}`);
                          yield children[i];
                        }
                      } finally {
                        events.push(`close ${node}`);
                      }
                    },
                  });
                  return children;
                };
                const childrenOf = (node: string) => {
                  const entries = entriesOf(node);
                  return form === "iterable" ? iterableOf(entries) : entries;
                };
                const callbacks = {
                  A(): AstWalkControl | void {
                    events.push("A");
                    if (mode === "replace") live[1] = entry("unknown");
                    if (mode === "grow") live.push(entry("unknown"));
                    if (mode === "shrink") live.pop();
                    if (mode === "receiver") this.B();
                    if (mode === "next") replaceNext();
                    if (mode === "stop") return "stop";
                    if (mode === "error") throw new Error("handler");
                  },
                  B() {
                    events.push("B");
                  },
                };
                const handlers: Partial<typeof callbacks> =
                  mode === "install" ? { B: callbacks.B } : callbacks;
                const visit = (node: string, parent: string | undefined) => {
                  events.push(`visit ${node} ${parent}`);
                  if (mode === "install" && node === "A")
                    handlers.A = () => {
                      events.push("installed");
                    };
                };
                const unknown: Array<string> = [];
                const reference = (node: string, parent?: string) => {
                  if (node === "unknown") {
                    unknown.push(node);
                    return;
                  }
                  visit(node, parent);
                  if (
                    (node === "A" || node === "B") &&
                    handlers[node]?.() === "stop"
                  )
                    return;
                  for (const child of childrenOf(node))
                    reference(child.node, node);
                };
                try {
                  if (recursive) {
                    reference(root);
                    return { events, ok: unknown.length === 0, unknown };
                  }
                  const result = walkAst<string>({
                    root,
                    handlers,
                    adapter: {
                      childrenOf,
                      kindOf: (node) =>
                        node === "unknown" || node === "A" || node === "B"
                          ? node
                          : "tree",
                      locationOf: () => ({}),
                    },
                    classification: {
                      handled: new Set(["A", "B"]),
                      traverseChildren: new Set(["tree"]),
                      provenInert: new Set(),
                    },
                    onVisit: (node, _, ctx) => visit(node, ctx.parent),
                  });
                  return {
                    events,
                    ok: result.ok,
                    unknown: Arr.map(result.unhandled, (u) => u.node),
                  };
                } catch (error) {
                  return {
                    events,
                    error: error instanceof Error ? error.name : String(error),
                  };
                }
              };
              assert.deepStrictEqual(run(false), run(true));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "matches closed-form counts on deep and wide trees",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { shape: ["deep", "wide"] as const, iterable: [false, true] },
          prop: ({ shape, iterable }) =>
            Effect.sync(() => {
              const deep = shape === "deep";
              const size = deep ? 100_000 : 500_000;
              const entry = (node: number) => ({ node, edge: "child" });
              let count = 0;
              let maxDepth = 0;
              const result = walkAst<number>({
                root: 0,
                adapter: {
                  childrenOf: (node) => {
                    const entries = () => {
                      if (deep) return node < size ? [entry(node + 1)] : [];
                      return node === 0
                        ? Arr.makeBy(size, (i) => entry(i + 1))
                        : [];
                    };
                    const items = entries();
                    return iterable ? iterableOf(items) : items;
                  },
                  kindOf: () => "tree",
                  locationOf: () => ({}),
                },
                classification: {
                  handled: new Set(),
                  traverseChildren: new Set(["tree"]),
                  provenInert: new Set(),
                },
                onVisit: (node, _, ctx) => {
                  if (node === count) count += 1;
                  maxDepth = Math.max(maxDepth, ctx.depth);
                },
              });
              assert.isTrue(result.ok);
              assert.strictEqual(count, size + 1);
              assert.strictEqual(result.visitedCount, size + 1);
              assert.strictEqual(maxDepth, deep ? size : 1);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "matches a reference oracle for Handled, TraverseChildren, ProvenInert, Unclassified, and Ambiguous nodes",
    () =>
      Effect.gen(function* () {
        interface SynthNode {
          readonly id: number;
          readonly kind: string;
          readonly stop: boolean;
          readonly parent: SynthNode | undefined;
          readonly edge: string;
          readonly children: Array<SynthNode>;
        }
        const synthKinds = [
          "HandledKind",
          "TraverseKind",
          "TraverseKind",
          "InertKind",
          "UnknownKind",
          "AmbiguousKind",
        ] as const;
        const table: AstNodeClassificationTable = {
          handled: new Set(["HandledKind", "AmbiguousKind"]),
          traverseChildren: new Set(["RootKind", "TraverseKind"]),
          provenInert: new Set(["InertKind", "AmbiguousKind"]),
        };
        const adapter: AstWalkerAdapter<SynthNode> = {
          childrenOf: (node): ReadonlyArray<AstChildEntry<SynthNode>> =>
            Arr.map(node.children, (child) => ({
              edge: child.edge,
              node: child,
            })),
          kindOf: (node) => node.kind,
          locationOf: (node): AstNodeLocation => ({
            column: node.id,
            end: node.id + 1,
            line: node.id + 1,
            start: node.id,
          }),
        };
        const adapters: ReadonlyArray<AstWalkInput<SynthNode>["adapter"]> = [
          adapter,
          {
            ...adapter,
            childrenOf: (node) => iterableOf(adapter.childrenOf(node)),
          },
        ];
        const both = (
          check: (input: AstWalkInput<SynthNode>["adapter"]) => void
        ) =>
          Effect.sync(() => {
            for (const input of adapters) check(input);
          });
        const synthAncestors = (node: SynthNode): ReadonlyArray<SynthNode> =>
          node.parent === undefined
            ? []
            : [...synthAncestors(node.parent), node.parent];
        const synthPath = (node: SynthNode): ReadonlyArray<string> =>
          node.parent === undefined
            ? []
            : [...synthPath(node.parent), node.edge];

        const verdict = yield* checkTape({
          seed: 0x299_0010,
          runs: 350,
          gen: (t) =>
            Arr.makeBy(12, (idx) => ({
              parent: t.pick([0, 1, 2, 3, 4, 5, 6]) ?? 0,
              kind: t.pick(synthKinds) ?? "TraverseKind",
              stop: t.pick([false, false, true]) ?? false,
              edge: `child_${String(idx)}`,
            })),
          prop: (rows) =>
            both((input) => {
              const root: SynthNode = {
                id: 0,
                kind: "RootKind",
                stop: false,
                parent: undefined,
                edge: "",
                children: [],
              };
              const nodes: Array<SynthNode> = [root];
              for (const row of rows) {
                const parent = nodes[row.parent % nodes.length] ?? root;
                const node: SynthNode = {
                  id: nodes.length,
                  kind: row.kind,
                  stop: row.stop,
                  parent,
                  edge: row.edge,
                  children: [],
                };
                parent.children.push(node);
                nodes.push(node);
              }
              const visitedEvents: Array<string> = [];
              const handledIds: Array<number> = [];
              const walkInput: AstWalkInput<SynthNode> = {
                adapter: input,
                classification: table,
                handlers: {
                  HandledKind: (
                    node,
                    ctx: AstWalkContext<SynthNode>
                  ): AstWalkControl => {
                    handledIds.push(node.id);
                    assert.strictEqual(ctx.kind, node.kind);
                    assert.deepStrictEqual(ctx.path, synthPath(node));
                    assert.strictEqual(ctx.depth, synthAncestors(node).length);
                    return node.stop ? "stop" : "continue";
                  },
                },
                onVisit: (
                  node,
                  classification: AstNodeClassification,
                  ctx: AstWalkContext<SynthNode>
                ) => {
                  visitedEvents.push(`${classification}:${String(node.id)}`);
                  assert.strictEqual(ctx.ancestors.length, ctx.depth);
                },
                root,
              };
              const result: AstWalkResult<SynthNode> = walkAst(walkInput);
              const blocksDescent = (node: SynthNode): boolean => {
                const out: ClassificationOutcome = classifyAstNodeKind({
                  kind: node.kind,
                  table,
                });
                if (out._tag === "Unclassified") return true;
                if (out.classification === "ProvenInert") return true;
                return out.classification === "Handled" && node.stop;
              };
              const expectedVisited: Array<string> = [];
              const expectedHandled: Array<number> = [];
              const expectedUnhandled: Array<string> = [];
              for (const node of nodes) {
                const above = synthAncestors(node);
                if (Arr.some(above, blocksDescent)) continue;
                const out = classifyAstNodeKind({ kind: node.kind, table });
                if (out._tag === "Unclassified") {
                  expectedUnhandled.push(
                    `${out.reason}:${node.kind}:${Arr.join(synthPath(node), ".")}`
                  );
                } else {
                  expectedVisited.push(
                    `${out.classification}:${String(node.id)}`
                  );
                  if (out.classification === "Handled")
                    expectedHandled.push(node.id);
                }
              }
              const actualUnhandled = Arr.map(
                result.unhandled,
                (u: UnhandledAstNode<SynthNode>) => {
                  assert.strictEqual(u._tag, "UnhandledAstNode");
                  assert.strictEqual(u.line, u.node.id + 1);
                  return `${u.reason}:${u.kind}:${Arr.join(u.path, ".")}`;
                }
              );
              assert.deepStrictEqual(
                new Set(visitedEvents),
                new Set(expectedVisited)
              );
              assert.strictEqual(
                Arr.length(visitedEvents),
                Arr.length(expectedVisited)
              );
              assert.deepStrictEqual(
                new Set(handledIds),
                new Set(expectedHandled)
              );
              assert.strictEqual(
                Arr.length(handledIds),
                Arr.length(expectedHandled)
              );
              assert.deepStrictEqual(
                new Set(actualUnhandled),
                new Set(expectedUnhandled)
              );
              assert.strictEqual(
                actualUnhandled.length,
                expectedUnhandled.length
              );
              assert.strictEqual(result.ok, expectedUnhandled.length === 0);
              assert.strictEqual(
                result.visitedCount,
                result.handledCount + result.traversedCount + result.inertCount
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const cyclic: SynthNode = {
          id: 99,
          kind: "TraverseKind",
          stop: false,
          parent: undefined,
          edge: "self",
          children: [],
        };
        cyclic.children.push(cyclic);
        for (const input of adapters) {
          const cyclicResult = walkAst<SynthNode>({
            adapter: input,
            classification: table,
            root: cyclic,
          });
          assert.isTrue(cyclicResult.ok);
          assert.strictEqual(cyclicResult.visitedCount, 2);
        }
      }),
    TIMEOUT
  );

  it.effect(
    "excludes explicit metadata keys and prototype properties while walking every own AST child",
    () =>
      Effect.gen(function* () {
        const requiredMeta = [
          "loc",
          "start",
          "end",
          "range",
          "extra",
          "leadingComments",
          "trailingComments",
          "innerComments",
          "type",
        ] as const;
        for (const key of requiredMeta)
          assert.isTrue(JS_AST_METADATA_KEYS.has(key), key);

        const verdict = yield* exhaustive({
          axes: {
            metaKey: requiredMeta,
            shape: ["single", "array"] as const,
          },
          prop: ({ metaKey, shape }) =>
            Effect.sync(() => {
              const sentinel = { type: "PoisonCommentOrMeta" };
              const metaValue = shape === "array" ? [sentinel] : sentinel;
              const realChild = { type: "NumericLiteral", value: 999 };
              const realListItem = { type: "NumericLiteral", value: 1000 };
              const base: JsNode = {
                type: "AssignmentPattern",
                __proto__: { inherited: { type: "PoisonProto" } },
                left: { type: "Identifier", name: "rate" },
                right: realChild,
                decorators: [null, realListItem],
                [metaKey]: metaKey === "type" ? "AssignmentPattern" : metaValue,
              };
              const entries = jsChildEntries(base);
              const edges = Arr.map(entries, (e) => e.edge);
              assert.deepStrictEqual(edges, ["left", "right", "decorators[1]"]);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const regexEntries = jsChildEntries({
          type: "Literal",
          regex: { pattern: "abc", flags: "g" },
          value: /abc/g,
        });
        assert.deepStrictEqual(regexEntries, []);
        const tplEntries = jsChildEntries({
          type: "TemplateElement",
          value: { raw: "x", cooked: "x" },
        });
        assert.deepStrictEqual(tplEntries, []);
      }),
    TIMEOUT
  );

  it.effect(
    "exhaustively walks real Babel and ESTree parses of adversarial TS/JS syntax and fails closed on unknown or omitted kinds",
    () =>
      Effect.gen(function* () {
        const parseBabel = (source: string, estree: boolean): JsNode => {
          const file = parse(source, {
            sourceType: "module",
            createParenthesizedExpressions: true,
            plugins: [
              ...(estree ? (["estree"] as const) : []),
              "decorators-legacy",
              "typescript",
              ...(Str.includes("</")(source) ? (["jsx"] as const) : []),
            ],
          });
          return { ...(estree ? file.program : file) };
        };
        const adversarialCases: ReadonlyArray<{
          readonly expected: ReadonlyArray<number>;
          readonly label: string;
          readonly source: string;
        }> = [
          {
            label: "default-param-destructuring",
            source:
              "/* lead */ function fee(/* inner */ { rate = /* def */ 999 }) { return rate; } // trail",
            expected: [999],
          },
          {
            label: "computed-keys-object-pattern-class-interface",
            source:
              "const o = { [101]: 102 }; function f({ [103]: x }: { [104]: number }) { return x; } class C { [105]() { return 106; } [107] = 108; } interface I { [109]: number; [110](): void; }",
            expected: [101, 102, 103, 104, 105, 106, 107, 108, 109, 110],
          },
          {
            label: "decorators-every-target",
            source:
              "@dec(201) class C { @field(202) x = 203; @method(204) m(@param(205) a = 206) { return a; } }",
            expected: [201, 202, 203, 204, 205, 206],
          },
          {
            label: "satisfies-and-as-const",
            source:
              "const x = (301 as const) satisfies number; const y = { k: 302 } as const satisfies Record<string, number>;",
            expected: [301, 302],
          },
          {
            label: "class-static-block",
            source: "class C { static { const fee = 401; this.v = 402; } }",
            expected: [401, 402],
          },
          {
            label: "type-arguments-and-instantiation",
            source:
              "const a = scale<501>(amount); const b = scale<502>; type T = Box<503>;",
            expected: [501, 502, 503],
          },
          {
            label: "nested-destructuring-patterns",
            source:
              "function g({ a: [{ [601]: b = 602 }, ...rest] = [603] } = { a: [604] }) { return [b, rest]; }",
            expected: [601, 602, 603, 604],
          },
        ];

        const classification = classifyWithPreset({
          handled: ["NumericLiteral", "Literal"],
          preset: TS_JS_WALKER_PRESET,
        });

        const verdict = yield* exhaustive({
          axes: {
            estree: [false, true] as const,
            item: adversarialCases,
          },
          prop: ({ estree, item }) =>
            Effect.sync(() => {
              const found: Array<number> = [];
              const res = walkAst({
                adapter: TS_JS_WALKER_PRESET.adapter,
                classification,
                onHandled: (node) => {
                  const v = node["value"];
                  if (typeof v === "number") found.push(v);
                },
                root: parseBabel(item.source, estree),
              });
              assert.isTrue(
                res.ok,
                `${item.label} (estree=${String(estree)}): ${JSON.stringify(res.unhandled)}`
              );
              assert.deepStrictEqual(
                Arr.sort(found, Order.Number),
                Arr.sort(item.expected, Order.Number),
                `${item.label} (estree=${String(estree)})`
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const syntaxVerdict = yield* exhaustive({
          axes: {
            estree: [false, true] as const,
            source: JS_SYNTAX,
          },
          prop: ({ estree, source }) =>
            Effect.sync(() => {
              const res = walkAst({
                adapter: TS_JS_WALKER_PRESET.adapter,
                classification: classifyWithPreset({
                  preset: TS_JS_WALKER_PRESET,
                }),
                root: parseBabel(source, estree),
              });
              assert.isTrue(
                res.ok,
                `estree=${String(estree)} ${source}: ${JSON.stringify(res.unhandled)}`
              );
            }),
        });
        assert.strictEqual(
          syntaxVerdict._tag,
          "Passed",
          JSON.stringify(syntaxVerdict)
        );

        const alienVerdict = yield* exhaustive({
          axes: {
            alien: [
              { type: "DoExpression", body: { type: "BlockStatement" } },
              { type: "TSFutureType", target: { type: "Identifier" } },
              { type: "WithStatement", object: { type: "Identifier" } },
              { value: 999 },
            ] as const,
          },
          prop: ({ alien }) =>
            Effect.sync(() => {
              const root: JsNode = {
                type: "Program",
                body: [
                  {
                    type: "FunctionDeclaration",
                    id: { type: "Identifier", name: "fee" },
                    params: [
                      {
                        type: "AssignmentPattern",
                        left: { type: "Identifier", name: "rate" },
                        right: alien,
                      },
                    ],
                    body: { type: "BlockStatement", body: [] },
                  },
                ],
              };
              const res = walkAst({
                adapter: TS_JS_WALKER_PRESET.adapter,
                classification: classifyWithPreset({
                  preset: TS_JS_WALKER_PRESET,
                }),
                root,
              });
              assert.isFalse(res.ok);
              assert.strictEqual(res.unhandled.length, 1);
              assert.strictEqual(res.unhandled[0]?._tag, "UnhandledAstNode");
              assert.strictEqual(res.unhandled[0]?.kind, jsKind(alien));
              assert.strictEqual(res.unhandled[0]?.reason, "unclassified");
              assert.deepStrictEqual(res.unhandled[0]?.path, [
                "body[0]",
                "params[0]",
                "right",
              ]);
            }),
        });
        assert.strictEqual(
          alienVerdict._tag,
          "Passed",
          JSON.stringify(alienVerdict)
        );

        const omittedRes = walkAst({
          adapter: TS_JS_WALKER_PRESET.adapter,
          classification: classifyWithPreset({
            excludeKinds: ["AssignmentPattern"],
            preset: TS_JS_WALKER_PRESET,
          }),
          root: parseBabel(
            "function fee({ rate = 999 }) { return rate; }",
            false
          ),
        });
        assert.isFalse(omittedRes.ok);
        assert.strictEqual(omittedRes.unhandled[0]?.kind, "AssignmentPattern");
      }),
    TIMEOUT
  );

  it.effect(
    "keeps TS/JS and Rust presets strictly disjoint, covers every tree-sitter-rust node kind, and fails closed on unknown Rust nodes",
    () =>
      Effect.gen(function* () {
        const checkPresetDisjoint = <N>(preset: AstWalkerPreset<N>): void => {
          assert.isTrue(Str.isNonEmpty(preset.name));
          const table = classifyWithPreset({ preset });
          for (const kind of preset.provenInert) {
            assert.isFalse(
              preset.traverseChildren.has(kind),
              `${preset.name} overlap: ${kind}`
            );
            assert.deepStrictEqual(classifyAstNodeKind({ kind, table }), {
              _tag: "Classified",
              classification: "ProvenInert",
            });
          }
          for (const kind of preset.traverseChildren) {
            assert.deepStrictEqual(classifyAstNodeKind({ kind, table }), {
              _tag: "Classified",
              classification: "TraverseChildren",
            });
          }
        };
        checkPresetDisjoint(TS_JS_WALKER_PRESET);
        checkPresetDisjoint(RUST_WALKER_PRESET);

        const rustKinds = Arr.dedupe(
          Arr.filter(
            Arr.makeBy(rust.nodeTypeCount, (id) =>
              rust.nodeTypeIsNamed(id) && rust.nodeTypeIsVisible(id)
                ? (rust.nodeTypeForId(id) ?? "")
                : ""
            ),
            Str.isNonEmpty
          )
        );
        const rustTable = classifyWithPreset({
          extraProvenInert: [],
          extraTraverseChildren: [],
          handled: ["integer_literal", "float_literal"],
          preset: RUST_WALKER_PRESET,
        });
        const grammarVerdict = yield* exhaustive({
          axes: {
            kind: rustKinds,
            alien: [false, true] as const,
          },
          prop: ({ kind, alien }) =>
            Effect.sync(() => {
              const name = alien ? `future_${kind}` : kind;
              const out = classifyAstNodeKind({ kind: name, table: rustTable });
              assert.strictEqual(out._tag === "Unclassified", alien, name);
            }),
        });
        assert.strictEqual(
          grammarVerdict._tag,
          "Passed",
          JSON.stringify(grammarVerdict)
        );

        const parser = new Parser();
        parser.setLanguage(rust);
        const rustCases: ReadonlyArray<{
          readonly expected: ReadonlyArray<string>;
          readonly source: string;
        }> = [
          {
            source:
              "/* lead */ fn f(amount: u64) -> u64 { scale::<10000>(amount) } // trail",
            expected: ["10000"],
          },
          {
            source:
              "fn f(amount: u64) -> u64 { scale::<{ 10000 + 25 }>(amount) }",
            expected: ["10000", "25"],
          },
          {
            source: "#[fee(999)] fn f(amount: u64) -> u64 { amount + 7 }",
            expected: ["999", "7"],
          },
          {
            source: "struct S<const N: usize = 777>([u8; 888]);",
            expected: ["777", "888"],
          },
        ];

        const parseVerdict = yield* exhaustive({
          axes: { item: rustCases },
          prop: ({ item }) =>
            Effect.sync(() => {
              const tree = parser.parse(item.source);
              assert.isNotNull(tree);
              const literals: Array<string> = [];
              const res = walkAst<RustTreeNode>({
                adapter: RUST_WALKER_PRESET.adapter,
                classification: rustTable,
                onHandled: (node) => {
                  const text =
                    "text" in node && typeof node.text === "string"
                      ? node.text
                      : "";
                  literals.push(text);
                },
                root: tree.rootNode,
              });
              assert.isTrue(res.ok, JSON.stringify(res.unhandled));
              assert.deepStrictEqual(literals, [...item.expected]);
              tree.delete();
            }),
        });
        parser.delete();
        assert.strictEqual(
          parseVerdict._tag,
          "Passed",
          JSON.stringify(parseVerdict)
        );

        const syntheticRust: RustTreeNode = {
          type: "source_file",
          startIndex: 0,
          endIndex: 20,
          startPosition: { row: 0, column: 0 },
          namedChildren: [
            null,
            {
              type: "type_arguments",
              startIndex: 8,
              endIndex: 18,
              startPosition: { row: 0, column: 8 },
              namedChildren: [
                {
                  type: "future_const_generic_expr",
                  startIndex: 10,
                  endIndex: 15,
                  startPosition: { row: 0, column: 10 },
                  namedChildren: [],
                },
              ],
            },
          ],
        };
        const syntheticRes = walkAst({
          adapter: RUST_WALKER_PRESET.adapter,
          classification: rustTable,
          root: syntheticRust,
        });
        assert.isFalse(syntheticRes.ok);
        assert.strictEqual(syntheticRes.unhandled.length, 1);
        assert.strictEqual(
          syntheticRes.unhandled[0]?.kind,
          "future_const_generic_expr"
        );
        assert.strictEqual(syntheticRes.unhandled[0]?.line, 1);
        assert.strictEqual(syntheticRes.unhandled[0]?.column, 10);
        assert.deepStrictEqual(syntheticRes.unhandled[0]?.path, [
          "namedChildren[1]",
          "namedChildren[0]",
        ]);
      }),
    TIMEOUT
  );

  it.effect(
    "fails closed on unhandled AST nodes in js-parse module and profile analyzers while preserving valid profile findings",
    () =>
      Effect.gen(function* () {
        const aliens: ReadonlyArray<{
          readonly column: number;
          readonly line: number;
          readonly node: JsNode;
          readonly start: number;
        }> = [
          {
            start: 19,
            line: 2,
            column: 4,
            node: {
              type: "DoExpression",
              start: 19,
              end: 27,
              loc: { start: { line: 2, column: 4 } },
              body: { type: "BlockStatement", body: [] },
            },
          },
          {
            start: 33,
            line: 3,
            column: 6,
            node: {
              type: "TSFutureType",
              start: 33,
              end: 41,
              loc: { start: { line: 3, column: 6 } },
              target: { type: "Identifier", name: "x" },
            },
          },
          {
            start: 51,
            line: 4,
            column: 2,
            node: {
              value: 42,
              start: 51,
              end: 53,
              loc: { start: { line: 4, column: 2 } },
            },
          },
        ];
        const placements: ReadonlyArray<(alien: JsNode) => JsNode> = [
          (alien) => ({
            type: "Program",
            body: [
              {
                type: "FunctionDeclaration",
                id: { type: "Identifier", name: "fee" },
                params: [
                  {
                    type: "AssignmentPattern",
                    left: { type: "Identifier", name: "rate" },
                    right: alien,
                  },
                ],
                body: { type: "BlockStatement", body: [] },
              },
            ],
          }),
          (alien) => ({
            type: "Program",
            body: [
              {
                type: "ExpressionStatement",
                expression: {
                  type: "ObjectExpression",
                  properties: [
                    {
                      type: "Property",
                      computed: true,
                      key: alien,
                      value: { type: "Literal", value: 1 },
                    },
                  ],
                },
              },
            ],
          }),
        ];

        const verdict = yield* exhaustive({
          axes: { alien: aliens, place: placements },
          prop: ({ alien, place }) =>
            Effect.sync(() => {
              const program = place(alien.node);
              const mod = extractJsModule({
                program,
                source: 'import("./lazy.ts")',
              });
              assert.deepStrictEqual(mod.dynamicImports, [
                { start: alien.start },
              ]);
              const diags = classifyTsProgram({
                program,
                filePath: "src/app.ts",
              });
              assert.strictEqual(diags.length, 1);
              assert.strictEqual(diags[0]?.profileRow, "typescript.syntax");
              assert.strictEqual(
                diags[0]?.construct,
                `unhandled AST node (${jsKind(alien.node)})`
              );
              assert.strictEqual(diags[0]?.line, alien.line);
              assert.strictEqual(diags[0]?.column, alien.column + 1);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const withMod = parseJsSync({
          filename: "src/case.cjs",
          source: 'with (x) { f(); }\nconst s = "import(";\n',
        }).module;
        assert.isAbove(withMod.dynamicImports.length, 0);

        const profileDiags = classifyTsProfile(
          "with (x) { eval(y); delete o.k; import('./a'); }",
          "src/case.cjs"
        );
        const constructs = new Set(Arr.map(profileDiags, (d) => d.construct));
        assert.isTrue(constructs.has("with"));
        assert.isTrue(constructs.has("eval"));
        assert.isTrue(constructs.has("delete"));
        assert.isTrue(constructs.has("import()"));
        assert.isFalse(
          Arr.some(profileDiags, (d) =>
            Str.startsWith("unhandled AST node")(d.construct)
          )
        );
      }),
    TIMEOUT
  );

  it.effect(
    "fails closed on unhandled AST nodes in nondeterminism and dx analyzers without weakening existing findings",
    () =>
      Effect.gen(function* () {
        const aliens: ReadonlyArray<JsNode> = [
          {
            type: "DoExpression",
            start: 14,
            loc: { start: { line: 2, column: 2 } },
            body: { type: "BlockStatement", body: [] },
          },
          {
            type: "TSFutureType",
            start: 28,
            loc: { start: { line: 3, column: 0 } },
          },
          {
            type: "WithStatement",
            start: 42,
            loc: { start: { line: 4, column: 0 } },
            object: { type: "Identifier", name: "x" },
            body: { type: "BlockStatement", body: [] },
          },
          {
            value: 7,
            start: 56,
            loc: { start: { line: 5, column: 1 } },
          },
        ];

        const verdict = yield* exhaustive({
          axes: { alien: aliens },
          prop: ({ alien }) =>
            Effect.sync(() => {
              const expectedStart =
                typeof alien["start"] === "number" ? alien["start"] : 0;
              const program: JsNode = {
                type: "Program",
                body: [
                  {
                    type: "FunctionDeclaration",
                    id: { type: "Identifier", name: "f" },
                    params: [
                      {
                        type: "AssignmentPattern",
                        left: { type: "Identifier", name: "x" },
                        right: alien,
                      },
                    ],
                    body: { type: "BlockStatement", body: [] },
                  },
                ],
              };
              const ndAnalysis = analyzeNondeterminism(program);
              assert.strictEqual(ndAnalysis.unhandled.length, 1);
              assert.strictEqual(ndAnalysis.unhandled[0]?.kind, jsKind(alien));
              assert.deepStrictEqual(ndAnalysis.offsets, [expectedStart]);
              assert.deepStrictEqual(nondeterminismOffsets(program), [
                expectedStart,
              ]);

              const scan = scanJsProgram(program);
              assert.strictEqual(scan.unhandled.length, 1);
              assert.strictEqual(scan.unhandled[0]?.kind, jsKind(alien));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const withDiags = W.collectDiagnostics({
          filename: "src/case.cjs",
          source: "with (x) { f(); }\n",
        });
        assert.isTrue(
          Arr.some(
            withDiags,
            (d) =>
              d.code === "PROOFSEAM_ANALYZER_REFUSAL" &&
              Str.includes("WithStatement")(d.message)
          ),
          JSON.stringify(withDiags)
        );

        const validDiags = W.collectDiagnostics({
          filename: "src/case.ts",
          source:
            'import { randomUUID } from "node:crypto";\nexport const id = () => randomUUID();\nexport const run = (s: string) => eval(s);\n',
        });
        const codes = new Set(Arr.map(validDiags, (d) => d.code));
        assert.isTrue(codes.has("PROOFSEAM_NONDETERMINISM"));
        assert.isTrue(codes.has("PROOFSEAM_UNSAFE_CODE"));
        assert.isFalse(codes.has("PROOFSEAM_ANALYZER_REFUSAL"));

        const declareAnalysis = analyzeNondeterminism(
          parseJs("declare const Date: { now(): number };")
        );
        assert.deepStrictEqual(declareAnalysis.offsets, []);
        assert.deepStrictEqual(declareAnalysis.unhandled, []);
      }),
    TIMEOUT
  );

  it.effect(
    "fails closed on unhandled AST nodes across obligation analyzers and helper traversals",
    () =>
      Effect.gen(function* () {
        const aliens: ReadonlyArray<JsNode> = [
          { type: "DoExpression", start: 11, body: { type: "BlockStatement" } },
          { type: "TSFutureType", start: 23 },
          {
            type: "WithStatement",
            start: 37,
            object: { type: "Identifier", name: "x" },
            body: { type: "BlockStatement", body: [] },
          },
          { value: 9, start: 49 },
        ];

        const verdict = yield* exhaustive({
          axes: { alien: aliens },
          prop: ({ alien }) =>
            Effect.sync(() => {
              const expectedStart =
                typeof alien["start"] === "number" ? alien["start"] : 0;
              const runtimeBody: ReadonlyArray<unknown> = [
                {
                  type: "ExportNamedDeclaration",
                  declaration: {
                    type: "FunctionDeclaration",
                    id: { type: "Identifier", name: "exportedFn" },
                    params: [
                      {
                        type: "AssignmentPattern",
                        left: { type: "Identifier", name: "x" },
                        right: alien,
                      },
                    ],
                    body: { type: "BlockStatement", body: [] },
                  },
                },
              ];
              const runtimeProgram: JsNode = {
                type: "Program",
                body: runtimeBody,
              };
              const unhandled = findUnhandledObligationNodes(runtimeProgram);
              assert.strictEqual(unhandled.length, 1);
              assert.strictEqual(unhandled[0]?.kind, jsKind(alien));
              assert.isTrue(hasObligationTrigger(runtimeProgram));
              assert.isTrue(canTriggerObligation(runtimeProgram));
              assert.strictEqual(
                collectExportedFunctions(runtimeProgram).size,
                0
              );

              const syntheticParsed: ReturnType<typeof parseJsSync> = {
                errors: [],
                module: {
                  dynamicImports: [],
                  staticExports: [],
                  staticImports: [],
                },
                program: {
                  type: "Program",
                  body: runtimeBody,
                },
              };
              assert.deepStrictEqual(
                analyzeObligations({ parsed: syntheticParsed, source: "" }),
                [{ kind: "unresolved", offset: expectedStart }]
              );

              const siblingAlienProgram: JsNode = {
                type: "Program",
                body: [
                  {
                    type: "ExportNamedDeclaration",
                    declaration: {
                      type: "FunctionDeclaration",
                      id: { type: "Identifier", name: "cleanFn" },
                      params: [],
                      body: { type: "BlockStatement", body: [] },
                    },
                  },
                  alien,
                ],
              };
              assert.strictEqual(
                collectExportedFunctions(siblingAlienProgram).size,
                0
              );

              const typeOnlyBody: ReadonlyArray<unknown> = [
                {
                  type: "VariableDeclaration",
                  kind: "const",
                  declarations: [
                    {
                      type: "VariableDeclarator",
                      id: {
                        type: "Identifier",
                        name: "v",
                        typeAnnotation: {
                          type: "TSTypeAnnotation",
                          typeAnnotation: alien,
                        },
                      },
                      init: { type: "Literal", value: 1 },
                    },
                  ],
                },
              ];
              const typeOnlyAlienProgram: JsNode = {
                type: "Program",
                body: typeOnlyBody,
              };
              assert.isTrue(canTriggerObligation(typeOnlyAlienProgram));
              assert.strictEqual(
                findUnhandledObligationNodes(typeOnlyAlienProgram).length,
                1
              );
              assert.deepStrictEqual(
                analyzeObligations({
                  parsed: {
                    errors: [],
                    module: {
                      dynamicImports: [],
                      staticExports: [],
                      staticImports: [],
                    },
                    program: {
                      type: "Program",
                      body: typeOnlyBody,
                    },
                  },
                  source: "",
                }),
                [{ kind: "unresolved", offset: expectedStart }]
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        assert.deepStrictEqual(
          detectTautologicalObligations({
            filename: "src/case.cjs",
            source: "with (x) { const a = 1; }\n",
          }),
          [{ kind: "unresolved", offset: 0 }]
        );

        const cleanSyntaxVerdict = yield* exhaustive({
          axes: { source: JS_SYNTAX },
          prop: ({ source }) =>
            Effect.sync(() => {
              assert.deepStrictEqual(
                findUnhandledObligationNodes(parseJs(source)),
                []
              );
            }),
        });
        assert.strictEqual(
          cleanSyntaxVerdict._tag,
          "Passed",
          JSON.stringify(cleanSyntaxVerdict)
        );
      }),
    TIMEOUT
  );
});
