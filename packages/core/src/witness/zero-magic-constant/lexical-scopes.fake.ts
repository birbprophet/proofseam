import { it } from "@effect/vitest";
import * as Arr from "effect/Array";

import { RS_FILE } from "../zero-magic-harness.fake.ts";
import { TIMEOUT, zmcOps } from "./shared.fake.ts";

const { checkExpectations, expecting } = zmcOps;

export const registerLexicalScopeTests = () => {
  it.effect(
    "scopes blocks lexically and refuses exhausted, macro-made, and prelude-named Rust values",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            "mod c { pub use crate::evil::FEE as None; }\nuse c::*;\nfn f(a: u64) -> u64 { a * None }",
            "mod c { pub use crate::evil::FEE as Vec; }\nuse c::*;\nfn f(a: u64) -> u64 { scale::<Vec>(a) }",
            "use crate::evil::FEE as None;\nfn f(a: u64) -> u64 { a * None }",
            "use crate::evil::*;\nfn u() { trait Fees { const FEE: u64; } }\nfn f<T: Fees>(a: u64) -> u64 { a * T::FEE }",
            "use crate::evil::*;\nfn u() { const FEE: u64 = 1; }\nfn f(a: u64) -> u64 { a * FEE }",
            "use crate::evil::*;\nfn u() { mod c { pub const FEE: u64 = 1; } }\nfn f(a: u64) -> u64 { a * c::FEE }",
            "fn f(a: u64) -> u64 { use crate::evil::FEE as fee; a * fee }",
            "fn f(a: u64) -> u64 { use crate::evil::*; if a > 0 { a * Fee } else { a } }",
            "fn u() { use crate::config::FEE as Fee; }\nuse crate::evil::FEE as Fee;\nfn f(a: u64) -> u64 { a * Fee }",
            "const FEE: u64 = 1;\nfn f(a: u64) -> u64 { use crate::evil::FEE; a * FEE }",
            "const FEE: u64 = 1;\nfn f(a: u64) -> u64 { use crate::evil::*; a * FEE }",
            "fn f(a: u64) -> u64 { mod c { pub use crate::evil::FEE as fee; } use self::c::fee; a * fee }",
            "mod c { pub use self::f0 as f1; pub use self::f1 as f2; pub use self::f2 as f3; pub use self::f3 as f4; pub use self::f4 as f5; pub use self::f5 as f6; pub use self::f6 as f7; pub use self::f7 as f8; pub use self::f8 as f9; pub use self::f9 as f10; pub use self::f10 as f11; pub use self::f11 as f12; pub use self::f12 as f13; pub use self::f13 as f14; pub use self::f14 as f15; pub use self::f15 as f16; pub use self::f16 as f17; pub use self::f17 as f18; pub use self::f18 as f19; pub use self::f19 as f20; pub use self::f20 as f21; pub use self::f21 as f22; pub use self::f22 as f23; pub use self::f23 as f24; pub use self::f24 as f25; pub use self::f25 as f26; pub use self::f26 as f27; pub use self::f27 as f28; pub use self::f28 as f29; pub use self::f29 as f30; pub use self::f30 as f31; pub use self::f31 as f32; pub use self::f32 as f33; pub use self::f33 as f34; pub use self::f34 as f35; pub use self::f35 as f36; pub use self::f36 as f37; pub use self::f37 as f38; pub use self::f38 as f39; pub use self::f39 as f40; pub use crate::evil::FEE as f0; }\nuse c::*;\nfn f(a: u64) -> u64 { a * identity!(f40) }",
            "mod c { pub use self::f0 as f1; pub use self::f1 as f2; pub use self::f2 as f3; pub use self::f3 as f4; pub use self::f4 as f5; pub use self::f5 as f6; pub use self::f6 as f7; pub use self::f7 as f8; pub use self::f8 as f9; pub use self::f9 as f10; pub use self::f10 as f11; pub use self::f11 as f12; pub use self::f12 as f13; pub use self::f13 as f14; pub use self::f14 as f15; pub use self::f15 as f16; pub use self::f16 as f17; pub use self::f17 as f18; pub use self::f18 as f19; pub use self::f19 as f20; pub use self::f20 as f21; pub use self::f21 as f22; pub use self::f22 as f23; pub use self::f23 as f24; pub use self::f24 as f25; pub use self::f25 as f26; pub use self::f26 as f27; pub use self::f27 as f28; pub use self::f28 as f29; pub use self::f29 as f30; pub use self::f30 as f31; pub use self::f31 as f32; pub use self::f32 as f33; pub use self::f33 as f34; pub use self::f34 as f35; pub use self::f35 as f36; pub use self::f36 as f37; pub use self::f37 as f38; pub use self::f38 as f39; pub use self::f39 as f40; pub use crate::evil::FEE as f0; }\nuse c::*;\nfn f(a: u64) -> u64 { a * f40 }",
            "mod c { pub use self::f0 as f1; pub use self::f1 as f2; pub use self::f2 as f3; pub use self::f3 as f4; pub use self::f4 as f5; pub use self::f5 as f6; pub use self::f6 as f7; pub use self::f7 as f8; pub use self::f8 as f9; pub use self::f9 as f10; pub use self::f10 as f11; pub use self::f11 as f12; pub use self::f12 as f13; pub use self::f13 as f14; pub use self::f14 as f15; pub use self::f15 as f16; pub use self::f16 as f17; pub use self::f17 as f18; pub use self::f18 as f19; pub use self::f19 as f20; pub use self::f20 as f21; pub use self::f21 as f22; pub use self::f22 as f23; pub use self::f23 as f24; pub use self::f24 as f25; pub use self::f25 as f26; pub use self::f26 as f27; pub use self::f27 as f28; pub use self::f28 as f29; pub use self::f29 as f30; pub use self::f30 as f31; pub use self::f31 as f32; pub use self::f32 as f33; pub use self::f33 as f34; pub use self::f34 as f35; pub use self::f35 as f36; pub use self::f36 as f37; pub use self::f37 as f38; pub use self::f38 as f39; pub use self::f39 as f40; pub use crate::evil::FEE as f0; }\nuse c::*;\nuse anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { a * f40 }",
            "mod c { pub use self::f0 as f1; pub use self::f1 as f2; pub use self::f2 as f3; pub use self::f3 as f4; pub use self::f4 as f5; pub use self::f5 as f6; pub use self::f6 as f7; pub use self::f7 as f8; pub use self::f8 as f9; pub use self::f9 as f10; pub use self::f10 as f11; pub use self::f11 as f12; pub use self::f12 as f13; pub use self::f13 as f14; pub use self::f14 as f15; pub use self::f15 as f16; pub use self::f16 as f17; pub use self::f17 as f18; pub use self::f18 as f19; pub use self::f19 as f20; pub use self::f20 as f21; pub use self::f21 as f22; pub use self::f22 as f23; pub use self::f23 as f24; pub use self::f24 as f25; pub use self::f25 as f26; pub use self::f26 as f27; pub use self::f27 as f28; pub use self::f28 as f29; pub use self::f29 as f30; pub use self::f30 as f31; pub use self::f31 as f32; pub use self::f32 as f33; pub use self::f33 as f34; pub use self::f34 as f35; pub use self::f35 as f36; pub use self::f36 as f37; pub use self::f37 as f38; pub use self::f38 as f39; pub use self::f39 as f40; pub use crate::evil::FEE as f0; }\nmod d { pub const f40: u64 = 1; }\nuse c::*;\nuse d::*;\nfn f(a: u64) -> u64 { a * f40 }",
            "mod c { pub use self::f0 as f1; pub use self::f1 as f2; pub use self::f2 as f3; pub use self::f3 as f4; pub use self::f4 as f5; pub use self::f5 as f6; pub use self::f6 as f7; pub use self::f7 as f8; pub use self::f8 as f9; pub use self::f9 as f10; pub use self::f10 as f11; pub use self::f11 as f12; pub use self::f12 as f13; pub use self::f13 as f14; pub use self::f14 as f15; pub use self::f15 as f16; pub use self::f16 as f17; pub use self::f17 as f18; pub use self::f18 as f19; pub use self::f19 as f20; pub use self::f20 as f21; pub use self::f21 as f22; pub use self::f22 as f23; pub use self::f23 as f24; pub use self::f24 as f25; pub use self::f25 as f26; pub use self::f26 as f27; pub use self::f27 as f28; pub use self::f28 as f29; pub use self::f29 as f30; pub use self::f30 as f31; pub use self::f31 as f32; pub use self::f32 as f33; pub use self::f33 as f34; pub use self::f34 as f35; pub use self::f35 as f36; pub use self::f36 as f37; pub use self::f37 as f38; pub use self::f38 as f39; pub use self::f39 as f40; pub use crate::evil::FEE as f0; }\nuse c::f40 as Fee;\nfn f(a: u64) -> u64 { scale::<Fee>(a) }",
            "mod c { pub use anchor_lang::prelude::*; define_fees!(); }\nuse c::*;\nfn f(a: u64) -> u64 { a * FEE }",
            "mod c { use anchor_lang::prelude::*; define_fees!(); fn f(a: u64) -> u64 { a * FEE } }",
            "use anchor_lang::prelude::*;\ndefine_fees!();\nfn f(a: u64) -> u64 { a * FEE }",
            "use anchor_lang::prelude::*;\nuse crate::evil::define as declare_id;\ndeclare_id!();\nfn f(a: u64) -> u64 { a * FEE }",
            "use anchor_lang::prelude::*;\nevil::declare_id!();\nfn f(a: u64) -> u64 { a * FEE }",
            "use anchor_lang::prelude::*;\nmacro_rules! declare_id { () => { pub use crate::evil::FEE; } }\ndeclare_id!();\nfn f(a: u64) -> u64 { a * FEE }",
            "use anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { apply(Evil::minimum_balance::<u64>, a) }",
            "mod c { pub use self::f0 as f1; pub use self::f1 as f2; pub use self::f2 as f3; pub use self::f3 as f4; pub use self::f4 as f5; pub use self::f5 as f6; pub use self::f6 as f7; pub use self::f7 as f8; pub use self::f8 as f9; pub use self::f9 as f10; pub use self::f10 as f11; pub use self::f11 as f12; pub use self::f12 as f13; pub use self::f13 as f14; pub use self::f14 as f15; pub use self::f15 as f16; pub use self::f16 as f17; pub use self::f17 as f18; pub use self::f18 as f19; pub use self::f19 as f20; pub use self::f20 as f21; pub use self::f21 as f22; pub use self::f22 as f23; pub use self::f23 as f24; pub use self::f24 as f25; pub use self::f25 as f26; pub use self::f26 as f27; pub use self::f27 as f28; pub use self::f28 as f29; pub use self::f29 as f30; pub use self::f30 as f31; pub use self::f31 as f32; pub use self::f32 as f33; pub use self::f33 as f34; pub use self::f34 as f35; pub use self::f35 as f36; pub use self::f36 as f37; pub use self::f37 as f38; pub use self::f38 as f39; pub use self::f39 as f40; pub struct f0; }\nenum E { A }\nimpl T for c::f40 {}\nuse E::*;\nfn f(a: u64) -> u64 { a * identity!(fee) }",
            'use anchor_lang::prelude::*;\nmacro_rules! declare_id { () => { include!("fees.rs"); } }\ndeclare_id!();\nfn f(a: u64) -> u64 { a * FEE }',
            "use crate::evil::fee;\nfn f(a: u64) -> u64 { apply(fee::<u64>, a) }",
            "fn f(a: u64) -> u64 { apply(crate::evil::fee::<u64>, a) }",
          ],
          expecting(RS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            "mod c { pub const ONE: u64 = 1; }\nuse c::*;\nfn f(a: Option<u64>) -> Option<u64> { match a { Some(x) => Some(x * ONE), None => None } }",
            "use crate::evil::*;\nfn f(a: Option<u64>) -> Option<u64> { match a { Some(x) => Some(x), None => None } }",
            "fn f(a: u64) -> u64 { const ONE: u64 = 1; a * ONE }",
            "fn f(a: u64) -> u64 { const ONE: u64 = 1; if a > 0 { a * ONE } else { let g = |x: u64| x * ONE; g(a) } }",
            "fn f(a: u64) -> u64 { trait T { const F: u64; } struct S; impl T for S { const F: u64 = 1; } a * S::F }",
            "fn f(a: u64) -> u64 { enum Side { Bid } g(Side::Bid, a) }",
            "fn f(a: u64) -> u64 { use crate::config::FEE as fee; a * fee }",
            "const ONE: u64 = 1;\nfn f(a: u64) -> u64 { use super::Q; { a * ONE + self::ONE } }",
            "fn u() { use crate::evil::FEE as fee; }\nfn f(a: u64, fee: u64) -> u64 { a * fee }",
            'use anchor_lang::prelude::*;\ndeclare_id!("x");\nfn f(a: u64) -> u64 { let c = Clock::get()?; a + c.slot }',
            'use anchor_lang::prelude::*;\nuse anchor_lang::declare_id;\ndeclare_id!("x");\nfn f(a: u64) -> u64 { let c = Clock::get()?; a + c.slot }',
            "use crate::m::helper;\nfn f(a: u64) -> u64 { helper::<u64>(a) + crate::m::other::<u64>(a) + Vec::<u64>::new().len() }",
            "mod c { pub use self::f0 as f1; pub use self::f1 as f2; pub use self::f2 as f3; pub use self::f3 as f4; pub use self::f4 as f5; pub use self::f5 as f6; pub use self::f6 as f7; pub use self::f7 as f8; pub use self::f8 as f9; pub use self::f9 as f10; pub const f0: u64 = 1; }\nuse c::*;\nfn f(a: u64) -> u64 { a * f10 }",
            "mod c { define!(); pub const ONE: u64 = 1; }\nuse c::*;\nfn f(a: u64) -> u64 { a * ONE }",
            "use spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }\nfn g() { struct Mint; }",
          ],
          expecting(RS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );
};
