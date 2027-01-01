import { it } from "@effect/vitest";
import * as Arr from "effect/Array";

import { RS_FILE } from "../zero-magic-harness.fake.ts";
import { TIMEOUT, TS_FILE, zmcOps } from "./shared.fake.ts";

const { checkExpectations, expecting } = zmcOps;

export const registerRustImportTests = () => {
  it.effect(
    "refuses renamed, re-exported, and name-colliding Rust imports in value and const generic positions",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            "use crate::evil::FEE as Fee; fn f(a:u64)->u64{ a*Fee }",
            "use crate::evil::FEE as Fee; fn f(a:u64)->u64{ scale::<Fee>(a) }",
            "use crate::evil::FEE as Fee; fn f(a:u64)->u64{ scale::<{Fee}>(a) }",
            "use crate::evil::FEE as Fee; fn f(a:W<Fee>)->u64{ a.x }",
            "use crate::evil::FEE as Fee; fn f(a:u64)->u64{ W::<Fee>::g(a) }",
            "use crate::evil::FEE as Fee; fn f(a:u64)->u64{ match a { Fee=>1, _=>0 } }",
            "use crate::evil::FEE as Fee; fn f(a:u64)->u64{ require!(a<Fee); a }",
            "use crate::evil::FEE as Fee; fn f(a:u64)->u64{ let x=Fee; a*x }",
            "use crate::evil::fee as scale_fee; fn f(a:u64)->u64{ a*scale_fee }",
            "use crate::evil; fn f(a:u64)->u64{ a*evil::Fee }",
            "fn f(a:u64)->u64{ a*crate::evil::Fee }",
            "use crate::evil::*; fn f(a:u64)->u64{ a*Fee }",
            "use crate::evil::*; fn f(a:u64)->u64{ a*fee }",
            "use crate::evil::*; fn f(a:u64)->u64{ g::<Fee>(a) }",
            "use crate::evil::Fee; type Fee=u8; fn f(a:u64)->u64{ a*Fee }",
            "use crate::evil::FEE; trait T{const FEE:u64;} fn f(a:u64)->u64{ a*FEE }",
            "mod c{pub use crate::evil::FEE;} fn f(a:u64)->u64{ a*c::FEE }",
            "mod c { pub use crate::evil::FEE; }\nmod d { pub const FEE: u64 = 1; }\nfn f(a: u64) -> u64 { a * c::FEE }",
            "mod evil;\nmod d { pub const FEE: u64 = 1; }\nfn f(a: u64) -> u64 { a * evil::FEE }",
            "use crate::evil::FEE as Fee;\nstruct W<const N: u64>;\nfn f(a: W<Fee>) -> u64 { a.x }",
            "mod c{pub mod d;} fn f(a:u64)->u64{ a*c::d::FEE }",
            "mod c{pub use crate::evil::*;} fn f(a:u64)->u64{ a*c::FEE }",
            "fn f(evil:u64)->u64{ evil*evil::FEE }",
            "const FEE:u64=1; fn f(a:u64)->u64{ require!(a<evil::FEE); a }",
            "struct S; impl evil::Fees for S{} fn f(a:u64)->u64{ a*S::FEE }",
          ],
          expecting(RS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            "use anchor_lang::prelude::*; fn f(space:usize)->Result<u64>{ let rent=Rent::get()?; Ok(rent.minimum_balance(space)) }",
            "use crate::state::Vault; use anchor_lang::prelude::*; fn f(v:&Account<'_,Vault>, w:Vec<Vault>)->Result<u64,ErrorCode>{ Ok(v.x) }",
            "use crate::state::Vault; struct W<T>(T); fn f(v:W<Vault>)->u64{ v.x }",
            "enum Side{Bid,Ask} fn f(a:u64,s:Side)->u64{ match s {Side::Bid=>a,_=>g(Side::Ask)} }",
            "fn f(a:Option<u64>)->Option<u64>{ match a {Some(x)=>Some(x),None=>None} }",
            "use crate::config::FEE as Fee; fn f(a:u64)->u64{ scale::<Fee>(a*Fee) }",
            "fn f<T:Q>(a:T::Item)->Vec<T::Item>{ g::<T>(a).collect::<Vec<T::Item>>() }",
            "fn f(a:u64)->u64{ a.min(u64::MAX)+std::u64::MAX+u64::from(a) }",
            "mod c{pub const ONE:u64=1;} fn f(a:u64)->u64{ a*c::ONE }",
            "fn f(a: u64) -> u64 { a.min(::std::u64::MAX) }",
            "use anchor_lang::prelude::*; fn f(a:u64)->u64{ a*Fee }",
            "use crate::m::mul_div; fn f(a:u64)->u64{ mul_div(a,a) }",
            "trait T{const F:u64;} fn f<X:T>(a:u64)->u64{ a*X::F }",
            "use crate::e::Wrap; fn f(a:u64)->u64{ let Wrap(x)=y; x }",
            "struct S; impl S{const K:u64=1; fn f(a:u64)->u64{ a*Self::K }}",
            "fn f(a:u64)->u64{ xs.iter().map(u64::from).unwrap_or_else(Vec::new) }",
          ],
          expecting(RS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );

  it.effect(
    "never lets a trusted Rust glob vouch for a qualified path",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            "use anchor_lang::prelude::*; fn f(a:u64)->u64{ a*crate::evil::FEE }",
            "use anchor_lang::prelude::*; fn f(a:u64)->u64{ a*super::evil::FEE }",
            "use anchor_lang::prelude::*; fn f(a:u64)->u64{ a*self::evil::FEE }",
            "use anchor_lang::prelude::*; fn f(a:u64)->u64{ a*::evil::FEE }",
            "use anchor_lang::prelude::*; fn f(a:u64)->u64{ a*evil::FEE }",
            "use anchor_lang::prelude::*; fn f(a:u64)->u64{ a*evil::Vault::FEE }",
            "use anchor_lang::prelude::*; fn f(a:u64)->u64{ scale::<{crate::evil::FEE}>(a) }",
            "use anchor_lang::prelude::*; fn f(a:u64)->u64{ scale::<crate::evil::Fee>(a) }",
            "use anchor_lang::prelude::*; fn f(a:u64)->u64{ let rent=crate::evil::Rent::get()?; rent.minimum_balance(a) }",
            "use anchor_lang as foo; fn f(a:u64)->u64{ a*::foo::FEE }",
            "use anchor_lang::prelude::*; use crate::evil::FEE as Fee; fn f(a:u64)->u64{ a*Fee }",
          ],
          expecting(RS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            "use anchor_lang::prelude::*; fn f(a:u64)->u64{ let mint=evil::Mint::unpack(d)?; a*mint.decimals }",
          ],
          expecting(RS_FILE, "untrusted-config-source")
        ),
      ]),
    TIMEOUT
  );

  it.effect(
    "refuses inline require and dynamic import values without a binding",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            'export async function fee(amount){ return amount * require("../evil.cjs").FEE; }',
            'export async function fee(amount){ return amount * require("../evil.cjs")["FEE"]; }',
            'export async function fee(amount){ return amount * require("../evil.cjs")?.FEE; }',
            'export async function fee(amount){ return amount * (await import("../evil.js")).FEE; }',
            'export async function fee(amount){ return amount * (await import("../evil.js"))["FEE"]; }',
            'export async function fee(amount){ return amount * (await import("../evil.js").then((m)=>m.FEE)); }',
            'export async function fee(amount){ return amount * require("../evil.cjs"); }',
            "export async function fee(amount){ return amount * require(name).FEE; }",
            'export async function fee(amount){ return amount * Number(require("../evil.cjs").FEE); }',
            'export async function fee(amount){ return amount * (on ? require("../evil.cjs") : amount).FEE; }',
            'export async function fee(amount){ return amount * globalThis.require("../evil.cjs").FEE; }',
            'export async function fee(amount){ return amount * module.require("../evil.cjs").FEE; }',
            "let k; k=require('../evil.cjs').FEE; export const f=a=>a*k;",
            "let k; ({FEE:k}=require('../evil.cjs')); export const f=a=>a*k;",
            "export const f=(a,k=require('../evil.cjs').FEE)=>a*k;",
            "const {FEE}=await import('../evil.js'); export const f=a=>a*FEE;",
            "const m=import('../evil.js'); export const f=async a=>a*(await m.then((x)=>x.FEE));",
            "import {createRequire} from 'node:module'; const require=createRequire(import.meta.url); export const f=a=>a*require('../evil.cjs').FEE;",
            "const r=require; export const f=a=>a*r('../evil.cjs').FEE;",
            "const {FEE:{x}}=require('../evil.cjs'); export const f=a=>a*x;",
            "const k=on?require('../evil.cjs').FEE:1; export const f=a=>a*k;",
          ],
          expecting(TS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            'export async function fee(amount){ return amount * require("../math.cjs").helper(amount); }',
            'export async function fee(amount){ return amount * (await import("../math.js")).helper(amount); }',
            'export async function fee(amount){ return amount * (await import("../config/x.js")).FEE; }',
            'export async function fee(amount){ return amount * require("../config/x.cjs").FEE; }',
            "const {helper}=require('../m.cjs'); export const f=a=>helper(a);",
            "require('../side.cjs'); await import('../side.js');",
            "export const f=(a,config)=>a*config.k;",
          ],
          expecting(TS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );

  it.effect(
    "resolves Rust names through module scopes, re-exports, and associated items",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            "mod c { pub use crate::evil::FEE; }\nuse c::FEE as Fee;\nfn f(a: u64) -> u64 { a * Fee }",
            "mod c { pub mod d { pub use crate::evil::FEE; } }\nuse c::d as e;\nfn f(a: u64) -> u64 { a * e::FEE }",
            "mod c { pub use crate::evil::FEE; }\nuse c::FEE as Fee;\nfn f(a: u64) -> u64 { scale::<Fee>(a) }",
            "mod c { pub use crate::evil::FEE as RATE; }\nmod d { pub const RATE: u64 = 1; }\nuse c::RATE as Fee;\nfn f(a: u64) -> u64 { a * Fee }",
            "mod c { pub use crate::evil::*; }\nmod d { pub const FEE: u64 = 1; }\nuse c::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
            "mod c { pub mod d { pub use crate::evil::FEE; } pub use self::d::FEE; }\nuse c::FEE as Fee;\nfn f(a: u64) -> u64 { a * Fee }",
            "mod c { pub use super::d::FEE; }\nmod d { pub use crate::evil::FEE; }\nuse c::*;\nfn f(a: u64) -> u64 { a * FEE }",
            "mod c { pub use crate::evil; }\nuse c::evil as e;\nfn f(a: u64) -> u64 { a * e::FEE }",
            "mod c { pub use crate::evil::Vault; }\nuse c::Vault as V;\nfn f(a: u64) -> u64 { a * V::FEE }",
            "type V = crate::evil::Vault;\nstruct S;\nimpl S { const FEE: u64 = 1; }\nfn f(a: u64) -> u64 { a * V::FEE }",
            "struct S;\nimpl evil::Fees for S {}\nstruct Q;\nimpl Q { const FEE: u64 = 1; }\nfn f(a: u64) -> u64 { a * S::FEE }",
            "const FEE: u64 = 1;\nmod c { use crate::evil::FEE; fn f(a: u64) -> u64 { a * FEE } }",
            "const FEE: u64 = 1;\nmod c { use crate::evil::*; fn f(a: u64) -> u64 { a * FEE } }",
            "struct S;\nfn f(a: u64) -> u64 { a * <S as evil::Fees>::FEE }",
            "fn f(a: u64) -> u64 { a * <evil::Vault>::FEE }",
            'extern "C" { static FEE: u64; }\nfn f(a: u64) -> u64 { a * FEE }',
            "fn f<X: evil::Fees>(a: u64) -> u64 { a * X::FEE }\ntrait T { const FEE: u64; }",
            "struct S;\nimpl evil::Fees for S { fn g(a: u64) -> u64 { a * Self::FEE } }",
            "use anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { a * Evil::FEE }",
            "use anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { scale::<{ Evil::FEE }>(a) }",
            "use anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { scale::<Evil::Fee>(a) }",
            "mod c { pub use anchor_lang::prelude::*; }\nuse c::*;\nfn f(a: u64) -> u64 { a * Evil::FEE }",
            "use anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { a * Pubkey::LEN }",
            "use crate::evil::FEE;\nstruct Q;\nfn g() { const FEE: u64 = 1; }\nfn f(a: u64) -> u64 { a * FEE }",
          ],
          expecting(RS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            "mod c { pub const ONE: u64 = 1; }\nuse c::ONE as One;\nfn f(a: u64) -> u64 { scale::<One>(a * One) }",
            "mod c { pub use crate::config::FEE; }\nuse c::FEE as Fee;\nfn f(a: u64) -> u64 { a * Fee }",
            "mod c { pub enum Side { Bid } }\nuse c::Side;\nfn f(a: u64) -> u64 { g(Side::Bid, a) }",
            "enum Side { Bid }\nuse Side::*;\nfn f(a: u64) -> u64 { g(Bid, a) }",
            "trait T { const F: u64; }\nstruct S;\nimpl T for S { const F: u64 = 1; }\nfn f(a: u64) -> u64 { a * S::F * <S as T>::F }",
            "trait T { const F: u64 = 1; fn g(a: u64) -> u64 { a * Self::F } }\nstruct S;\nimpl T for S {}\nfn f(a: u64) -> u64 { a * S::F }",
            "trait T { const F: u64; }\nfn f<X>(a: u64) -> u64 where X: T { a * X::F }",
            "mod c { use super::*; fn f(a: u64) -> u64 { a * ONE } }\nconst ONE: u64 = 1;",
            "use anchor_lang::prelude::*;\nfn f(a: usize) -> Result<u64> { let c = Clock::get()?; let rent = Rent::get()?; Ok(rent.minimum_balance(a)) }",
            "struct S;\ntype V = S;\nimpl S { const K: u64 = 1; }\nfn f(a: u64) -> u64 { a * V::K }",
            "use crate::m::fee;\nfn f(a: u64) -> u64 { let fee = fee(a); a * fee }",
            "use solana_program::rent::Rent;\nmod c { use super::Rent; fn f(a: usize) -> u64 { let rent = Rent::get()?; rent.minimum_balance(a) } }",
          ],
          expecting(RS_FILE, "accepted")
        ),
        ...Arr.map(
          [
            "use spl_token::state::Mint;\nstruct Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
          ],
          expecting(RS_FILE, "hardcoded-magic-constant")
        ),
      ]),
    TIMEOUT
  );
};
