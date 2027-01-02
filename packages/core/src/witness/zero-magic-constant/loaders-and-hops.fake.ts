import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../exhaustive.fake.ts";
import { assertValidVerdict, RS_FILE } from "../zero-magic-harness.fake.ts";
import {
  codesOf,
  GOVERNED,
  it,
  prepareRust,
  singlePolicy,
  TIMEOUT,
  TS_FILE,
  zmcOps,
} from "./shared.fake.ts";

const { checkExpectations, expecting, runGate } = zmcOps;

export const registerLoaderAndHopTests = () => {
  it.effect(
    "follows createRequire loaders and statically keyed promise settlement",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            'import { createRequire } from "node:module";\nconst load = createRequire(import.meta.url);\nexport async function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'import { createRequire } from "node:module";\nconst a = createRequire(import.meta.url);\nconst load = a;\nexport async function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'import { createRequire as mk } from "node:module";\nconst load = mk(import.meta.url);\nexport async function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'import * as m from "node:module";\nconst load = m.createRequire(import.meta.url);\nexport async function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'import m from "node:module";\nconst load = m["createRequire"](import.meta.url);\nexport async function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'const { createRequire: mk } = await import("node:module");\nconst load = mk(import.meta.url);\nexport async function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'import { createRequire } from "node:module";\nexport async function fee(amount) { return amount * createRequire(import.meta.url)("../evil.cjs").FEE; }',
            "import { createRequire } from \"node:module\";\nconst load = createRequire(import.meta.url);\nconst { FEE } = load('../evil.cjs');\nexport async function fee(amount) { return amount * FEE; }",
            'import { createRequire } from "node:module";\nlet load;\nload = createRequire(import.meta.url);\nexport async function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'import { createRequire } from "node:module";\nconst o = { load: createRequire(import.meta.url) };\nexport async function fee(amount) { return amount * o.load("../evil.cjs").FEE; }',
            'export async function fee(amount) { return amount * require.call(null, "../evil.cjs").FEE; }',
            'const load = require.bind(null);\nexport async function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'export async function fee(amount) { return amount * (await import("../evil.js")["then"]((m) => m.FEE)); }',
            'export async function fee(amount) { return amount * (await import("../evil.js")[`then`]((m) => m.FEE)); }',
            'export async function fee(amount) { return amount * (await import("../evil.js")[key]((m) => m.FEE)); }',
            'export async function fee(amount) { return amount * (await import("../evil.js")?.["then"]((m) => m.FEE)); }',
            'const p = import("../evil.js");\nexport async function fee(amount) { return amount * (await p["then"]((m) => m.FEE)); }',
          ],
          expecting(TS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            'export const f = (a) => require("../m.cjs")["helper"](a);',
            'import { createRequire } from "node:module";\nconst load = createRequire(import.meta.url);\nexport async function fee(amount) { return amount * load("../m.cjs").helper(amount); }',
            'const x = require("../m.cjs")["helper"];\nexport async function fee(amount) { return amount * x(amount); }',
            'export async function fee(amount) { return amount * (await import("../config/x.js")["then"]((m) => m.FEE)); }',
            'const { helper } = await import("../m.js");\nexport async function fee(amount) { return amount * helper(amount); }',
          ],
          expecting(TS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );

  it.effect(
    "inspects executable children of external loads",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            source: [
              'export function fee(amount) { let factor; const unused = require("../evil.cjs")[factor = 37]; return amount * factor; }',
              'export function fee(amount) { let factor; const unused = require("../evil.cjs", factor = 37); return amount * factor; }',
              'export async function fee(amount) { let factor; const { x } = await import((factor = 37, "../evil.js")); return amount * factor; }',
              'export function fee(amount) { let factor; require("../evil.cjs")[factor = 37]; return amount * factor; }',
              'export function fee(amount) { let factor; require("../evil.cjs")[factor = 37](amount); return amount * factor; }',
              'import { createRequire } from "node:module";\nexport function fee(amount) { let factor; const load = createRequire((factor = 37, import.meta.url)); return amount * factor; }',
            ],
          },
          prop: ({ source }) =>
            Effect.sync(() => {
              const res = runGate([{ path: TS_FILE, source }]);
              assertValidVerdict(res);
              assert.isTrue(
                Arr.some(
                  res.violations,
                  (v) =>
                    v.code === "hardcoded-magic-constant" &&
                    v.expression === "37"
                ),
                `${source}: ${JSON.stringify(res.violations)}`
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "refuses a governed value once its alias chain reaches the hop limit",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
        const verdict = yield* exhaustive({
          axes: { links: [1, 2, 29, 30, 31, 32, 64] as const },
          prop: ({ links }) =>
            Effect.sync(() => {
              const aliases = Arr.makeBy(
                links,
                (k) =>
                  `use ${k === 0 ? "crate::config::FEE" : `a${String(k - 1)}`} as a${String(k)};\n`
              );
              const source = `${Arr.join(aliases, "")}fn f(a: u64) -> u64 { a * a${String(links - 1)} }`;
              const files = [{ path: RS_FILE, source }];
              const res = runGate(files, {
                ...singlePolicy(files),
                governedConfigModules: GOVERNED,
              });
              assertValidVerdict(res);
              assert.deepStrictEqual(
                codesOf(res),
                links < 31 ? [] : ["untrusted-config-source"],
                String(links)
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "keeps glob, generic, and call-only trust from vouching for external Rust values",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            "mod c { pub use crate::evil::FEE as fee; }\nuse c::*;\nfn f(a: u64) -> u64 { a * fee }",
            "mod c { pub use crate::evil::FEE as Fee; }\nuse c::*;\nfn f(a: u64) -> u64 { scale::<Fee>(a) }",
            "mod c { pub use crate::evil::FEE as fee; }\nuse c::*;\nfn f(a: u64) -> u64 { scale::<{ fee }>(a) }",
            "mod c { pub use crate::evil::FEE as fee; }\nuse c::*;\nfn f(a: u64) -> u64 { require!(a < fee); a }",
            "mod d { pub use crate::evil::FEE as fee; }\nmod c { pub use super::d::*; }\nuse c::*;\nfn f(a: u64) -> u64 { a * fee }",
            "trait Local { const FEE: u64; }\nfn u<T: Local>() {}\nfn f<T: evil::Fees>(a: u64) -> u64 { a * T::FEE }",
            "trait Local { const FEE: u64; }\nfn u<T>() where T: Local {}\nfn f<T>(a: u64) -> u64 where T: evil::Fees { a * T::FEE }",
            "trait Local { const FEE: u64; }\nstruct S<T: Local>(T);\nimpl<T: evil::Fees> S<T> { fn f(a: u64) -> u64 { a * T::FEE } }",
            "trait Local { const FEE: u64; }\nstruct S;\nimpl S { fn u<T: Local>() {} fn f<T: evil::Fees>(a: u64) -> u64 { a * T::FEE } }",
            "use crate::evil::Fee;\nfn u<Fee>() {}\nfn f(a: u64) -> u64 { scale::<Fee>(a) }",
            "use crate::evil::Vault;\nfn u<Vault: Local>() {}\ntrait Local { const FEE: u64; }\nfn f(a: u64) -> u64 { a * Vault::FEE }",
            "mod a { pub use super::*; }\nuse a::a::a;\nfn f(a: u64) -> u64 { a * a::FEE }",
            "mod a { pub use super::*; pub use super::b::*; }\nmod b { pub use super::*; pub use super::a::*; }\nuse a::b::a::*;\nuse b::a::b;\nfn f(a: u64) -> u64 { a * b::FEE + a * FEE }",
            "mod c { pub use crate::evil::*; }\nuse c::*;\nuse anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { a * FEE }",
            "mod c { pub use crate::evil::*; }\nuse anchor_lang::prelude::*;\nuse c::*;\nfn f(a: u64) -> u64 { a * Fee }",
            "mod c { pub use super::*; pub use crate::evil::*; }\nuse c::*;\nuse anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { a * FEE }",
            "mod c { pub use crate::evil::*; }\nuse c::*;\nuse anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { scale::<Fee>(a) }",
            "mod c { define_fees!(); }\nuse c::*;\nuse anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { a * FEE }",
            "use anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { a * Evil::minimum_balance }",
            "use anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { let rent = rent::minimum_balance(a); a * rent.x }",
            "use anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { a * Rent::get }",
            "use anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { let mint = Evil::minimum_balance(a); a * mint.x }",
            "use anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { g(Evil::minimum_balance, a) }",
          ],
          expecting(RS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            "mod c { pub const one: u64 = 1; }\nuse c::*;\nfn f(a: u64) -> u64 { a * one }",
            "mod c { pub use crate::config::FEE as fee; }\nuse c::*;\nfn f(a: u64) -> u64 { a * fee }",
            "trait Local { const FEE: u64; }\nfn u<T: evil::Fees>() {}\nfn f<T: Local>(a: u64) -> u64 { a * T::FEE }",
            "trait Local { const FEE: u64; }\nstruct S<T>(T);\nimpl<T> S<T> where T: Local { fn f(a: u64) -> u64 { a * T::FEE } }",
            "use anchor_lang::prelude::*;\nmod c { pub fn g(x: u64) -> u64 { x } }\nuse c::*;\nfn f(a: u64) -> u64 { let rent = Rent::get()?; g(a) + rent.minimum_balance(a) }",
            'use anchor_lang::prelude::*;\ndeclare_id!("x");\nfn f(a: u64) -> u64 { let c = Clock::get()?; a + c.slot }',
            "mod c { use super::*; fn h(a: u64) -> u64 { a * ONE } }\nconst ONE: u64 = 1;",
            "use anchor_lang::prelude::*;\nfn f(o: Option<u64>, v: &Account<Mint>) -> Result<u64> { let y = o; Ok(v.x) }\nmod tests { use super::*; }",
            "use crate::evil::Fee;\nfn f<Fee>(a: u64, b: W<Fee>) -> u64 { a }",
            "mod a { pub mod b { pub mod c { pub mod d { pub const ONE: u64 = 1; } } } }\nuse a::b::c::d::ONE as One;\nfn f(a: u64) -> u64 { a * One }",
          ],
          expecting(RS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );

  it.effect(
    "refuses computed access to the node:module loader namespace",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            'const key = "createRequire";\nconst mk = require("node:module")[key];\nconst load = mk(import.meta.url);\nexport function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'import * as m from "node:module";\nconst load = m[key](import.meta.url);\nexport function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'import m from "module";\nconst { [key]: mk } = m;\nconst load = mk(import.meta.url);\nexport function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'const m = await import("node:module");\nconst n = m;\nconst load = n[key](import.meta.url);\nexport function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'const { default: { [key]: mk } } = await import("node:module");\nconst load = mk(import.meta.url);\nexport function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'const { default: d } = await import("node:module");\nconst load = d["create" + "Require"](import.meta.url);\nexport function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'const x = require("node:module")[key];',
            'const { ...m } = require("node:module");\nconst load = m[key](import.meta.url);\nexport function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'const load = module[key];\nexport function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'import { Module as M } from "node:module";\nconst load = M[key](import.meta.url);\nexport function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'const load = process.getBuiltinModule("module")[key](import.meta.url);\nexport function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'const load = require(name)[key](import.meta.url);\nexport function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'import m = require("node:module");\nconst load = m[key](import.meta.url);\nexport function fee(amount) { return amount * load("../evil.cjs").FEE; }',
          ],
          expecting(TS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            'import * as m from "node:module";\nexport const f = (a) => (m.isBuiltin(a) ? a : 1);',
            'const { helper } = require("../m.cjs");\nexport const f = (a) => helper(a);',
            "export const f = (a, config, key) => a * config[key];",
            'import * as m from "node:module";\nconst load = m.createRequire(import.meta.url);\nexport const f = (a) => load("../m.cjs").helper(a);',
          ],
          expecting(TS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );

  it.effect(
    "terminates on mutually recursive globs and still refuses the value",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
        const verdict = yield* exhaustive({
          axes: { size: [2, 6, 12] as const, hidden: [false, true] as const },
          prop: ({ size, hidden }) =>
            Effect.sync(() => {
              const names = Arr.makeBy(size, (k) => `m${String(k)}`);
              const uses = Arr.join(
                Arr.map(names, (name) => `pub use super::${name}::*;`),
                " "
              );
              const extra = hidden ? " pub use crate::evil::*;" : "";
              const modules = Arr.map(
                names,
                (name, k) =>
                  `mod ${name} { pub use super::*; ${uses}${k === size - 1 ? extra : ""} }`
              );
              const source = `${Arr.join(modules, "\n")}\nuse m0::*;\nfn f(a: u64) -> u64 { a * FEE }\n`;
              const res = runGate([{ path: RS_FILE, source }]);
              assertValidVerdict(res);
              assert.deepStrictEqual(codesOf(res), ["untrusted-config-source"]);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );
};
