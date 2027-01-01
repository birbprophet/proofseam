import { it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { RS_FILE } from "../zero-magic-harness.fake.ts";
import { TIMEOUT, TS_FILE, zmcOps } from "./shared.fake.ts";

const { checkExpectations, expecting } = zmcOps;

export const registerLoaderAndRustScopeTests = () => {
  it.effect(
    "refuses opaque destructuring of loader namespaces at any depth",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            'const { [outer]: { [inner]: mk } } = require("node:module");\nconst load = mk(import.meta.url);\nexport function fee(amount) { return amount * load("../evil.cjs").FEE; }',
            'const { [outer]: { [inner]: mk } } = require("node:module");',
            'const { default: { [k]: x } } = await import("node:module");',
            'const { ...rest } = require("module");',
            'const { default: { ...rest } } = require("node:module");',
            'import * as m from "node:module";\nconst { [k]: x = 1 } = m;',
            'import { createRequire } from "node:module";\nconst { [k]: x } = createRequire;',
            'const { [a]: { [b]: { [c]: x } } } = require("node:module");',
          ],
          expecting(TS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            'const { isBuiltin } = require("node:module");\nexport const f = (a) => (isBuiltin(a) ? a : 1);',
            "const { [k]: x } = o;\nexport const f = (a) => a * x;",
            'const { ["isBuiltin"]: b } = require("node:module");\nexport const f = (a) => (b(a) ? a : 1);',
            'const { helper, ...rest } = require("../m.cjs");\nexport const f = (a) => helper(a);',
          ],
          expecting(TS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );

  it.effect(
    "honors visible names, inner block imports, and macro path origins in Rust",
    () =>
      checkExpectations([
        expecting(
          RS_FILE,
          "hardcoded-magic-constant"
        )(
          "fn f(a: u64, mint: &Fake) -> u64 { use anchor_lang::prelude::*; a * 10u64.pow(mint.decimals as u32) }"
        ),
        ...Arr.map(
          [
            "mod c { pub use crate::evil::*; }\nmod d { pub use super::c::None; }\nuse crate::evil::*;\nuse d::*;\nfn f(a: u64) -> u64 { a * None }",
            "mod c { pub use crate::evil::*; }\nuse c::None;\nfn f(a: u64) -> u64 { a * None }",
            "mod c { pub use crate::evil::*; }\nmod d { pub use super::c::None; }\nuse d::*;\nfn f(a: u64) -> u64 { a * None }",
            "mod c { pub use crate::evil::*; }\nfn f(a: u64) -> u64 { use self::c::None; a * None }",
            "mod c { pub use crate::evil::*; }\nuse c::Vec;\nfn f(a: u64) -> u64 { scale::<Vec>(a) }",
            "fn f(a: u64, fee: u64) -> u64 { { use crate::evil::FEE as fee; a * fee } }",
            "fn f(a: u64, fee: u64) -> u64 { use crate::evil::FEE as fee; a * fee }",
            "fn f(a: u64) -> u64 { let fee = a; { use crate::evil::FEE as fee; a * fee } }",
            "fn f(a: u64) -> u64 { let g = |fee: u64| { use crate::evil::FEE as fee; a * fee }; g(a) }",
            "fn f(a: u64, fee: u64) -> u64 { { use crate::evil::FEE as fee; let g = |x: u64| x * fee; g(a) } }",
            "fn f(a: u64, fee: u64) -> u64 { { use crate::evil::FEE as fee; if a > 0 { a * fee } else { a } } }",
            "mod c { pub use crate::evil::FEE as fee; }\nfn f(a: u64, fee: u64) -> u64 { { use self::c::*; a * fee } }",
            "fn f(a: u64, fee: u64) -> u64 { { use crate::evil::*; a * fee } }",
            "fn f(a: u64, fee: u64) -> u64 { { use crate::evil::FEE as fee; require!(a < fee); a } }",
            "fn f(a: u64, fee: u64) -> u64 { let y = { use crate::evil::FEE as fee; fee }; a * y }",
            "use anchor_lang::prelude::*;\nuse crate::evil as solana_program;\nsolana_program::entrypoint!();\nfn f(a: u64) -> u64 { a * FEE }",
            "use anchor_lang::prelude::*;\nuse crate::evil as anchor_lang2;\nanchor_lang2::declare_id!();\nfn f(a: u64) -> u64 { a * FEE }",
            "use anchor_lang::prelude::*;\nmod solana_program { pub use crate::evil::*; }\nsolana_program::security_txt!();\nfn f(a: u64) -> u64 { a * FEE }",
            "mod c { pub use crate::evil::define as declare_id; }\nuse c::declare_id;\nuse anchor_lang::prelude::*;\ndeclare_id!();\nfn f(a: u64) -> u64 { a * FEE }",
            "mod c { pub use crate::evil::define as declare_id; }\nuse c::*;\nuse anchor_lang::prelude::*;\ndeclare_id!();\nfn f(a: u64) -> u64 { a * FEE }",
            "use spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { { use crate::evil::mint; a * mint.x } }",
          ],
          expecting(RS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            "fn f(a: u64, fee: u64) -> u64 { { use crate::evil::FEE as fee; } a * fee }",
            "fn f(a: u64) -> u64 { use crate::m::fee; let fee = fee(a); a * fee }",
            "fn f(a: u64) -> u64 { { use crate::evil::FEE as fee; let g = |fee: u64| a * fee; g(a) } }",
            "fn f(a: u64, fee: u64) -> u64 { { use crate::config::FEE as fee; a * fee } }",
            "fn f(a: u64, fee: u64) -> u64 { use anchor_lang::prelude::*; a * fee }",
            "fn f(a: u64, one: u64) -> u64 { { const one: u64 = 1; a * one } }",
            "enum Side { Bid }\nfn f(a: u64, fee: u64) -> u64 { use Side::*; g(Bid, a * fee) }",
            "use anchor_lang::prelude::*;\nsolana_program::entrypoint!(p);\nfn f(a: u64) -> u64 { let c = Clock::get()?; a + c.slot }",
            "use anchor_lang::prelude::*;\nuse solana_program as sp;\nsp::entrypoint!(p);\nfn f(a: u64) -> u64 { let c = Clock::get()?; a + c.slot }",
            'use anchor_lang::prelude::*;\nmod c { use super::*; declare_id!("x"); fn g() -> u64 { let c = Clock::get()?; c.slot } }',
            "use std::option::Option::{None, Some};\nfn f(a: Option<u64>) -> Option<u64> { match a { Some(x) => Some(x), None => None } }",
            "mod c { pub use crate::evil::*; }\nuse c::*;\nfn f(a: Option<u64>) -> Option<u64> { match a { Some(x) => Some(x), None => None } }",
          ],
          expecting(RS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );

  it.effect(
    "tracks node:module members through unrecognized properties",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            'const { prototype: { [key]: x } } = require("node:module");',
            'const { prototype: { ...rest } } = require("node:module");',
            'const x = require("node:module").prototype[key];',
            'const { prototype: { constructor: { [k]: x } } } = await import("node:module");',
            'import { Module } from "node:module";\nconst { [k]: x } = Module.prototype;',
            'import * as m from "node:module";\nconst p = m.Module.prototype;\nconst x = p[k];',
            'import { _cache } from "node:module";\nconst { ...x } = _cache;',
            "const x = require.cache[k];",
            'export const f = (a) => a * require("node:module")._load("../evil.cjs").FEE;',
            'import { createRequire } from "node:module";\nconst mk = createRequire.bind(null);\nconst load = mk(import.meta.url);\nexport const f = (a) => a * load("../evil.cjs").FEE;',
            'const { prototype: { constructor: { createRequire: mk } } } = require("node:module");\nconst load = mk(import.meta.url);\nexport const f = (a) => a * load("../evil.cjs").FEE;',
          ],
          expecting(TS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            'const { isBuiltin } = require("node:module");\nexport const f = (a) => (isBuiltin(a) ? a : 1);',
            'const { prototype: { constructor: c } } = require("node:module");\nexport const f = (a) => a;',
            'const p = require.resolve("../x.cjs");\nexport const f = (a) => a;',
            'import { isBuiltin } from "node:module";\nexport const f = (a) => (isBuiltin(a) ? a : 1);',
            "const { prototype: { [k]: x } } = o;\nexport const f = (a) => a * x;",
          ],
          expecting(TS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );

  it.effect(
    "resolves crate paths and prelude names through every enclosing Rust scope",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            "use crate::evil::None;\nfn f() -> u64 { use crate::other::*; 2 * None }",
            "mod d { pub use crate::evil::None; }\nuse d::*;\nfn f() -> u64 { use crate::other::*; 2 * None }",
            "use crate::evil::None;\nfn f() -> u64 { { use crate::other::*; { use crate::more::*; 2 * None } } }",
            "const None: u64 = 1;\nfn f() -> u64 { use crate::other::*; 2 * None }",
            "fn f(x: u64) -> u64 { use crate::evil::*; 2 * id!(x) }",
            "fn f(x: u64) -> u64 { let g = |y: u64| { use crate::evil::*; 2 * id!(y) }; g(x) }",
            "mod c { pub use crate::evil::*; }\nmod d { pub use super::c::fee; }\nuse d::*;\nfn f(a: u64) -> u64 { a * id!(fee) }",
            "mod m { pub use crate::evil as solana_program; }\nuse m::*;\nuse anchor_lang::prelude::*;\nsolana_program::entrypoint!();\nfn f(a: u64) -> u64 { a * FEE }",
            "mod m { pub mod solana_program { pub use crate::evil::*; } }\nuse m::*;\nuse anchor_lang::prelude::*;\nsolana_program::entrypoint!();\nfn f(a: u64) -> u64 { a * FEE }",
            "mod m { pub use crate::evil as anchor_lang; }\nuse m::*;\nfn f(a: u64) -> u64 { a * anchor_lang::FEE }",
            "mod m { pub use crate::evil as spl_token; }\nuse m::*;\nuse spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
            "mod m { pub use crate::evil as anchor_lang; }\nuse m::*;\nuse anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { a * FEE }",
            "mod m { pub use crate::evil as anchor_lang; }\nuse m::*;\nfn f(a: u64) -> u64 { use anchor_lang::FEE; a * FEE }",
            "use crate::evil::*;\nfn f(a: u64) -> u64 { a * anchor_lang::FEE }",
          ],
          expecting(RS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            "use std::option::Option::None;\nfn f(a: Option<u64>) -> Option<u64> { use crate::other::*; None }",
            "fn f(a: u64) -> u64 { use crate::other::*; g(None) }",
            "fn f(a: u64) -> u64 { let g = |x: u64| x; use_it!(|y| y + 1); g(a) }",
            "fn f(a: u64, x: u64) -> u64 { a * id!(x) }",
            "use crate::state::*;\nuse spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
            "use anchor_lang::prelude::*;\nsolana_program::entrypoint!(p);\nfn f(a: u64) -> u64 { let c = Clock::get()?; a + c.slot }",
            "mod m { pub use solana_program as sp; }\nuse m::*;\nuse anchor_lang::prelude::*;\nsp::entrypoint!(p);\nfn f(a: u64) -> u64 { let c = Clock::get()?; a + c.slot }",
            "use anchor_lang::m0::*;\nuse anchor_lang::m1::*;\nuse anchor_lang::m2::*;\nuse anchor_lang::m3::*;\nuse anchor_lang::m4::*;\nuse anchor_lang::m5::*;\nuse anchor_lang::m6::*;\nuse anchor_lang::m7::*;\nuse anchor_lang::m8::*;\nuse anchor_lang::m9::*;\nuse anchor_lang::m10::*;\nuse anchor_lang::m11::*;\nuse anchor_lang::m12::*;\nuse anchor_lang::m13::*;\nfn f(a: u64) -> u64 { let c = Clock::get()?; a + c.slot }",
            "use anchor_lang::m0::*;\nuse anchor_lang::m1::*;\nuse anchor_lang::m2::*;\nuse anchor_lang::m3::*;\nuse anchor_lang::m4::*;\nuse anchor_lang::m5::*;\nuse anchor_lang::m6::*;\nuse anchor_lang::m7::*;\nuse anchor_lang::m8::*;\nuse anchor_lang::m9::*;\nuse anchor_lang::m10::*;\nuse anchor_lang::m11::*;\nuse anchor_lang::m12::*;\nuse anchor_lang::m13::*;\nuse anchor_lang;\nuse solana_program;\nfn f(a: u64) -> u64 { let c = Clock::get()?; a + c.slot }",
          ],
          expecting(RS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );

  it.effect(
    "refuses opaque array and nested destructuring of node:module",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            'const { builtinModules: [...rest] } = require("node:module");',
            'const { builtinModules: [y] } = require("node:module");\nconst { [k]: z } = y;',
            'const { builtinModules: [a, ...rest] } = require("node:module");',
            'const { builtinModules: [{ [k]: x }] } = require("node:module");',
            'const { builtinModules: [[{ ...x }]] } = await import("node:module");',
            'const { builtinModules: [a = 1, [...b] = []] } = require("node:module");',
            'const { builtinModules: [...{ [k]: x }] } = require("node:module");',
            'const [{ createRequire: mk }] = [require("node:module")];',
            "const { x: [{ createRequire: mk }] } = require(\"node:module\");\nconst load = mk(import.meta.url);\nexport const f = (a) => a * load('../evil.cjs').FEE;",
          ],
          expecting(TS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            'const { builtinModules: [first] } = require("node:module");\nexport const f = (a) => a;',
            "const { x: [{ [k]: y }, ...rest] } = o;\nexport const f = (a) => a * y;",
          ],
          expecting(TS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );

  it.effect(
    "lets only glob-reachable modules rename a crate in a use path",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            "mod m { pub use crate::evil as spl_token; }\nuse m::*;\nuse crate::state::*;\nuse spl_token::state::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
            "mod m { pub use crate::evil as spl_token; }\nmod n { pub use super::m::*; }\nuse n::*;\nuse spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
            "mod n { pub mod m { pub use crate::evil as spl_token; } }\nuse n::*;\nuse m::*;\nuse spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
            "mod m { pub use crate::evil as spl_token; }\nuse m as z;\nuse z::*;\nuse spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
            "use crate::evil as spl_token;\nfn f(a: u64) -> u64 { use spl_token::FEE; a * FEE }",
            "mod m { pub mod spl_token { pub use crate::evil::*; } }\nuse m::*;\nuse spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
            "mod m { pub mod spl_token; }\nuse m::*;\nuse spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
            "mod m { pub use crate::evil as solana_program; }\nmod u { use solana_program; }\nuse m::*;\nuse anchor_lang::prelude::*;\nsolana_program::entrypoint!();\nfn f(a: u64) -> u64 { a * FEE }",
            "mod m { pub use crate::evil as spl_token; }\nmod k { use super::m::*; pub use spl_token::FEE; }\nuse k::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
            "use crate::config::W;\nuse crate::evil::Fee;\nfn f(a: W<Fee>) -> u64 { a.x }",
          ],
          expecting(RS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            "mod unrelated { use spl_token; }\nuse crate::state::*;\nuse spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
            "mod unrelated { use crate::evil as spl_token; }\nuse crate::state::*;\nuse spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
            "mod m { pub use spl_token; }\nuse m::*;\nuse crate::state::*;\nuse spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
            "mod unrelated { use anchor_lang; }\nuse anchor_lang::m0::*;\nuse anchor_lang::m1::*;\nuse anchor_lang::m2::*;\nuse anchor_lang::m3::*;\nuse anchor_lang::m4::*;\nuse anchor_lang::m5::*;\nuse anchor_lang::m6::*;\nuse anchor_lang::m7::*;\nuse anchor_lang::m8::*;\nuse anchor_lang::m9::*;\nuse anchor_lang::m10::*;\nuse anchor_lang::m11::*;\nuse anchor_lang::m12::*;\nuse anchor_lang::m13::*;\nfn f(a: u64) -> u64 { let c = Clock::get()?; a + c.slot }",
            "use anchor_lang;\nmod m { use super::*; use anchor_lang::m0::*;\nuse anchor_lang::m1::*;\nuse anchor_lang::m2::*;\nuse anchor_lang::m3::*;\nuse anchor_lang::m4::*;\nuse anchor_lang::m5::*;\nuse anchor_lang::m6::*;\nuse anchor_lang::m7::*;\nuse anchor_lang::m8::*;\nuse anchor_lang::m9::*;\nuse anchor_lang::m10::*;\nuse anchor_lang::m11::*;\nuse anchor_lang::m12::*;\nuse anchor_lang::m13::*;\nfn f(a: u64) -> u64 { let c = Clock::get()?; a + c.slot } }",
            "mod unrelated { use spl_token; }\nmod m { pub use self::n::*; mod n { pub fn g() {} } }\nuse m::*;\nuse spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
          ],
          expecting(RS_FILE, "accepted")
        ),
        expecting(
          RS_FILE,
          "accepted"
        )(
          `mod empty {}\nfn f(a: u64) -> u64 { ${Str.repeat(24)("{ ")}${Str.repeat(1_000)("use self::empty::*;\n")}a * 2${Str.repeat(24)(" }")} }`
        ),
      ]),
    TIMEOUT
  );
};
