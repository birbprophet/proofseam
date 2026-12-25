import { readFileSync } from "node:fs";
import * as path from "node:path";

import { parse } from "@babel/parser";
import { assert, beforeAll, describe, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as P from "effect/Predicate";
import * as Str from "effect/String";
import { Language, Parser } from "web-tree-sitter";

import {
  auditSyntax,
  JS_GRAMMAR,
  type JsNode,
  jsKind,
  type NodeRole,
  RUST_GRAMMAR,
  rustGenericRole,
  rustRole,
  visitJsPattern,
} from "../../src/witness/ast-walker.ts";

const TIMEOUT = 60_000;

const TS_FILE = "src/math/case.ts";
const RS_FILE = "programs/vault/math/case.rs";
const CJS_FILE = "src/math/case.cjs";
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
  site(
    TS_FILE,
    true
  )((n) => `abstract class A { abstract f({ a = ${n} }: B): void; }`),
];

const gate = (file: string, source: string): C.ZeroMagicConstantVerdict =>
  W.evaluateZeroMagicConstantGate({
    schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
    policy: { mathPaths: [file], governedConfigModules: ["@acme/governed"] },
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

        const events: Array<string> = [];
        const record = (name: string) => (node: unknown) => {
          events.push(
            `${name}:${P.isObject(node) ? jsKind({ ...node }) : "none"}`
          );
        };
        const name = {
          type: "Identifier",
          decorators: [{ type: "Decorator" }],
        };
        visitJsPattern({
          pattern: {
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
          },
          visitor: {
            decorator: record("decorator"),
            initializer: record("initializer"),
            key: record("key"),
            target: record("target"),
          },
        });
        assert.deepStrictEqual(events, [
          "decorator:Decorator",
          "initializer:AssignmentPattern",
          "target:MemberExpression",
          "key:Property",
          "target:FuturePattern",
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
});
