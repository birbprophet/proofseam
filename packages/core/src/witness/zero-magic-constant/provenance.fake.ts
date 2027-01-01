import { it } from "@effect/vitest";
import * as Arr from "effect/Array";

import { RS_FILE } from "../zero-magic-harness.fake.ts";
import { TIMEOUT, TS_FILE, zmcOps } from "./shared.fake.ts";

const { checkExpectations, expecting } = zmcOps;

export const registerProvenanceTests = () => {
  it.effect(
    "requires governed import or live-state call provenance for trusted names",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            'import { config } from "../evil.ts";\nexport const f = (a) => a * config.k;',
            'import { config } from "../config-evil.ts";\nexport const f = (a) => a * config.k;',
            'import { config } from "../config/../evil.ts";\nexport const f = (a) => a * config.k;',
            'import { config } from "../../../evil.ts";\nexport const f = (a) => a * config.k;',
            'import { config } from "@acme/governed/../evil";\nexport const f = (a) => a * config.k;',
            'import { config } from "../evil.ts";\nconst { feeBps } = config;\nexport const f = (a) => a * feeBps;',
            'import { load } from "../evil.ts";\nconst config = load();\nexport const f = (a) => a * config.k;',
            'import { load } from "../evil.ts";\nexport const f = (a, on) => { const config = on ? a : load(); return a * config.k; };',
            "export const f = (a) => a * config.k;",
            "export const f = (a) => { let config; return a * config.k; };",
            'const config = require("../evil.cjs");\nexport const f = (a) => a * config.k;',
            "const config = JSON.parse('{\"k\":30}');\nexport const f = (a) => a * config.k;",
          ],
          expecting(TS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            "use crate::evil::config;\nfn f(a: u64) -> u64 { a * config.k }",
            "fn f(a: u64) -> u64 { let config = evil::load(); a * config.k }",
            "fn f(a: u64) -> u64 { let rent = Rent::get()?; rent.minimum_balance(a) }",
            "use evil::*;\nuse anchor_lang::prelude::*;\nfn f(a: u64) -> u64 { let rent = Rent::get()?; rent.minimum_balance(a) }",
          ],
          expecting(RS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            "export const f = (a: bigint, mint: { decimals: number }) => a * (10n ** BigInt(mint.decimals));",
            "export const f = (a: number, mint: { decimals: number }) => a * Math.pow(10, mint.decimals);",
            "const getMint = () => ({ decimals: 2 });\nconst mint = getMint();\nexport const f = (a: bigint) => a * (10n ** BigInt(mint.decimals));",
            'import { getMint } from "@solana/spl-token";\nconst mint = (await getMint()) ?? { decimals: 2 };\nexport const f = (a: bigint) => a * (10n ** BigInt(mint.decimals));',
            'import { getMint } from "@solana/spl-token";\nconst mint = await getMint();\nmint.decimals = g();\nexport const f = (a: bigint) => a * (10n ** BigInt(mint.decimals));',
            'import { getMint } from "@solana/spl-token";\nconst mint = await getMint();\nObject.assign(mint, { decimals: 2 });\nexport const f = (a: bigint) => a * (10n ** BigInt(mint.decimals));',
            'import { getMint } from "@solana/spl-token";\nconst mint = await getMint(c, k);\nexport const f = (a: bigint, mint) => a * (10n ** BigInt(mint.decimals));',
            'import { other } from "@solana/spl-token";\nconst mint = other();\nexport const f = (a: bigint) => a * (10n ** BigInt(mint.decimals));',
            'import { fake as getMint } from "@solana/spl-token";\nconst mint = await getMint();\nexport const f = (a: bigint) => a * (10n ** BigInt(mint.decimals));',
            'import { mint } from "../config/x.ts";\nconst BigInt = (x) => x;\nexport const f = (a: bigint) => a * (10n ** BigInt(mint.decimals));',
          ],
          expecting(TS_FILE, "hardcoded-magic-constant")
        ),
        ...Arr.map(
          [
            "fn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
            "use evil::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
            "use evil::Fake as Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
            "struct Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
            "mod spl_token {}\nuse spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
            "use evil as spl_token;\nuse spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
            "use spl_token::state::Mint;\nfn f<Mint>(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
            "use spl_token::state::Mint;\nfn f(a: u64, mint: &Mint, q: Q) -> u64 { if let Some(mint) = q { a * 10u64.pow(mint.decimals as u32) } else { a } }",
            "use spl_token::state::Mint;\nfn f(a: u64, mint: &Mint, q: Q) -> u64 { match q { Some(mint) => a * 10u64.pow(mint.decimals as u32), _ => a } }",
            "use spl_token::state::Mint;\nfn f(a: u64, mint: &Mint, q: Q) -> u64 { let Q { mint } = q; a * 10u64.pow(mint.decimals as u32) }",
            "use spl_token::state::Mint;\nfn f(a: u64, mint: &Mint, q: Q) { for mint in q { g(a * 10u64.pow(mint.decimals as u32)); } }",
            "use spl_token::state::Mint;\nfn f(a: u64, mint: &mut Mint) -> u64 { mint.decimals = a; a * 10u64.pow(mint.decimals as u32) }",
            "use spl_token::state::Mint;\nfn f(a: u64) -> u64 { let mint: Mint = Mint { decimals: 2 }; a * 10u64.pow(mint.decimals as u32) }",
            "use solana_program::rent::Rent;\nfn f(a: u64, x: R) -> u64 { let mint = Rent::get().unwrap_or(x); a * 10u64.pow(mint.decimals as u32) }",
            "use solana_program::rent::Rent;\nfn f(a: u64) -> u64 { let mint = Rent::other(); a * 10u64.pow(mint.decimals as u32) }",
          ],
          expecting(RS_FILE, "hardcoded-magic-constant")
        ),
        ...Arr.map(
          [
            'import { mint } from "../config/tokens.ts";\nexport const f = (a: bigint) => a * (10n ** BigInt(mint.decimals));',
            'import { config } from "@acme/governed/fees";\nexport const f = (a) => a * config.k;',
            'import { getMint } from "@solana/spl-token";\nconst mint = await getMint(c, k);\nexport const f = (a: bigint) => a * (10n ** BigInt(mint.decimals));',
            'import { getMint as load } from "@solana/spl-token";\nconst mint = await load(c, k);\nexport const f = (a: bigint) => a * (10n ** BigInt(mint.decimals));',
            "export const f = (a, config) => a * config.k;",
            "export const f = (a, { config }) => { const { k } = config; const pool = config.pool; return a * k * pool.x; };",
            "export const f = (xs) => { let n = 0; for (const pool of xs) n += pool.x; return n; };",
            "type X = { config: 3 };\nexport const f = (market) => ({ market, pool: market.pool });",
          ],
          expecting(TS_FILE, "accepted")
        ),
        ...Arr.map(
          [
            "use spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
            "use spl_token::state::Mint;\nfn f(a: u64, d: &D) -> u64 { let mint = Mint::unpack(d)?; a * 10u64.pow(mint.decimals as u32) }",
            "use crate::config::Cfg;\nfn f(a: u64, config: &Cfg) -> u64 { a * 10u64.pow(config.decimals) }",
            "fn f(a: u64, config: &Cfg) -> u64 { a * config.k }",
            "use anchor_lang::prelude::*;\nfn f(a: usize) -> Result<u64, E> { let rent = Rent::get()?; Ok(rent.minimum_balance(a)) }\nmod tests { use super::*; }",
            "fn f(ctx: Context<D>, a: u64) -> u64 { let pool = &mut ctx.accounts.pool; pool.x += a; let market = pool.market.load()?; a * market.k }",
            "trait T { fn f(pool: &Pool); }",
            "fn f(xs: &[P], v: V) -> u64 { for pool in xs { g(pool.x); } match v { V::A { pool } => pool.x, Some(vault) if vault.x > 0 => 1, _ => 0 } }",
          ],
          expecting(RS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );

  it.effect(
    "refuses imported constants under any name without governed provenance",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            'import { config as c } from "../evil.ts";\nexport const f = (a) => a * c.k;',
            'import { FEE_BPS } from "../evil.ts";\nexport const f = (a) => a * FEE_BPS;',
            'import * as k from "../evil.ts";\nexport const f = (a) => a * k.FEE;',
            'import { FEE } from "../evil.ts";\nconst x = FEE;\nexport const f = (a) => a * x;',
            'import { FEE } from "../evil.ts";\nexport const f = (a) => g(a, FEE);',
            'const { FEE } = require("../evil.cjs");\nexport const f = (a) => a * FEE;',
            'const k = await import("../evil.ts");\nexport const f = (a) => a * k.FEE;',
          ],
          expecting(TS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            "use crate::evil::FEE_BPS;\nfn f(a: u64) -> u64 { a * FEE_BPS }",
            "fn f(a: u64) -> u64 { a * crate::evil::FEE_BPS }",
            "use crate::evil::FEE;\nfn f(a: u64) -> u64 { scale::<FEE>(a) }",
            "fn f(a: u64) -> u64 { scale::<crate::evil::FEE>(a) }",
            "use crate::evil::*;\nfn f(a: u64) -> u64 { a * FEE }",
            "mod evil;\nfn f(a: u64) -> u64 { a * evil::FEE }",
            "use super::Vault;\nfn f(a: u64) -> u64 { a * Vault::FEE }",
            "use crate::evil::fee;\nfn f(a: u64) -> u64 { a * fee }",
            "fn f(a: u64) -> u64 { require!(a < evil::FEE); a }",
          ],
          expecting(RS_FILE, "untrusted-config-source")
        ),
        ...Arr.map(
          [
            'import { helper } from "../math.ts";\nexport const f = (a) => helper(a) * a;',
            'import * as S from "effect/Schema";\nexport const X = S.Struct({ a: S.make() });',
            'import { FEE } from "../config/fees.ts";\nexport const f = (a) => a * FEE;',
            'import { Base } from "../base.ts";\nexport class X extends Base {}',
          ],
          expecting(TS_FILE, "accepted")
        ),
        ...Arr.map(
          [
            "fn f(a: u64) -> u64 { a.min(u64::MAX) + std::u64::MAX }",
            "use crate::config::FEE;\nfn f(a: u64) -> u64 { scale::<FEE>(a * FEE) }",
            "use crate::m::mul_div;\nfn f(a: u64) -> u64 { mul_div(a, a) * a }",
            "use crate::config::Side;\nfn f(a: u64, s: Side) -> u64 { match s { Side::Bid => a, _ => g(Side::Ask) } }",
            "trait T { const F: u64; }\nfn f<X: T, const N: u64>(a: u64) -> u64 { a * X::F * N }",
          ],
          expecting(RS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );
};
