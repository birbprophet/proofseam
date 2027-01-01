import { parse } from "@babel/parser";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Str from "effect/String";

import type { JsNode, NodeRole } from "../ast-walker.ts";

export const TIMEOUT = 60_000;

export const iterableOf = <T>(items: Iterable<T>): Iterable<T> => ({
  [Symbol.iterator]: () => items[Symbol.iterator](),
});

export const TS_FILE = "src/math/case.ts";
export const RS_FILE = "programs/vault/math/case.rs";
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

export const SITES: ReadonlyArray<Site> = [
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

export const TS_IMPORTS: ReadonlyArray<
  (name: string, module: string) => string
> = [
  (k, m) => `import { ${k} } from "${m}";`,
  (k, m) => `import ${k} = require("${m}");`,
];

export const TS_NESTS: ReadonlyArray<
  (imported: string, use: string) => string
> = [
  (i, u) => `${i} ${u}`,
  (i, u) => `declare module "m" { ${i} ${u} }`,
  (i, u) => `declare module "m" { ${i} namespace N { ${u} } }`,
  (i, u) => `declare module "m" { ${i} } declare module "n" { ${i} ${u} }`,
];

export const TS_TYPE_KEYS: ReadonlyArray<(name: string) => string> = [
  (k) => `interface A { [${k}]: number; }`,
  (k) => `interface A { [${k}](): void; }`,
  (k) => `type A = { a: { [${k}]: B }[] };`,
  (k) => `function f(a: { [${k}]: B }): void;`,
  (k) => `class A { a: { [${k}]: B }; }`,
];

export const TS_HEADERS: ReadonlyArray<
  (type: string, body: string) => string
> = [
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

export const TS_SHADOWS = [
  "",
  "const RATE = x;",
  "let RATE;",
  "const { RATE } = x;",
  "function RATE() {}",
  "class RATE {}",
] as const;

export const TS_LOCALS: ReadonlyArray<
  (name: string, module: string) => string
> = [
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

export const TS_BINDINGS: ReadonlyArray<(name: string) => string> = [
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

export const RUST_PATHS: ReadonlyArray<(path: string) => string> = [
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

export const parseJs = (source: string): JsNode => ({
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

export const JS_SYNTAX = [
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

export const MODEL_ROLES = [
  "inert",
  "structural",
  "structural",
  "structural",
  "unhandled",
  "value",
] as const;

export interface ModelNode {
  readonly id: number;
  readonly role: NodeRole;
  readonly parent: ModelNode | undefined;
  readonly children: Array<ModelNode>;
}

export const ancestors = (node: ModelNode): ReadonlyArray<ModelNode> =>
  node.parent === undefined ? [] : [...ancestors(node.parent), node.parent];

export const astWalkerOps = { gate };
