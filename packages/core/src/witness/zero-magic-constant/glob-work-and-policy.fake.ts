import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { assertValidVerdict, RS_FILE } from "../zero-magic-harness.fake.ts";
import {
  codesOf,
  it,
  prepareRust,
  TIMEOUT,
  TS_FILE,
  zmcOps,
} from "./shared.fake.ts";

const { checkExpectations, expecting, lines, runGate } = zmcOps;

export const registerGlobWorkAndPolicyTests = () => {
  it.effect(
    "searches glob-reachable modules completely, linearly, and up to the hop limit",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
        yield* checkExpectations([
          ...Arr.map(
            [
              "mod m { pub use crate::evil as spl_token; }\nuse m as a0;\nuse a0 as a1;\nuse a1 as a2;\nuse a2 as a3;\nuse a3 as a4;\nuse a4 as a5;\nuse a5 as a6;\nuse a6 as a7;\nuse a7 as a8;\nuse a8 as a9;\nuse a9 as a10;\nuse a10 as a11;\nuse a11 as a12;\nuse a12 as a13;\nuse a13 as a14;\nuse a14 as a15;\nuse a15 as a16;\nuse a16 as a17;\nuse a17 as a18;\nuse a18 as a19;\nuse a19 as a20;\nuse a20 as a21;\nuse a21 as a22;\nuse a22 as a23;\nuse a23 as a24;\nuse a24 as a25;\nuse a25 as a26;\nuse a26 as a27;\nuse a27 as a28;\nuse a28 as a29;\nuse a29 as a30;\nuse a30 as a31;\nuse a31 as a32;\nuse a32::*;\nuse spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
              "mod m { pub use crate::evil as spl_token; }\nuse m as a0;\nuse a0 as a1;\nuse a1 as a2;\nuse a2 as a3;\nuse a3 as a4;\nuse a4 as a5;\nuse a5 as a6;\nuse a6 as a7;\nuse a7 as a8;\nuse a8 as a9;\nuse a9::*;\nuse spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
              "mod m { pub use crate::evil as spl_token; }\nuse crate::m::*;\nuse spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
              "mod m { pub use crate::evil as spl_token; }\nuse crate::math::a::m::*;\nuse spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
              "mod m { pub use crate::evil as spl_token; }\nuse crate::m as z;\nuse z::*;\nuse spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
              "use crate::evil as spl_token;\nmod k { use crate::math::a::*; pub use spl_token::FEE; }\nuse k::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
              "mod n { pub mod m { pub use crate::evil as spl_token; } }\nmod c { pub use super::n::*; }\nuse c::m::*;\nuse spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
              "mod n { pub mod m { pub use crate::evil as spl_token; } }\nuse n::*;\nuse m as z;\nuse z::*;\nuse spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
              "mod n { pub mod m { pub use crate::evil as spl_token; } }\nuse m::*;\nuse n::*;\nuse spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }",
              "mod m { pub use crate::evil as spl_token; }\nfn f(a: u64) -> u64 { { { { { { { { { { { { { { { { { { { { { { { { { use m::*; use spl_token::FEE; a * FEE } } } } } } } } } } } } } } } } } } } } } } } } }",
            ],
            expecting(RS_FILE, "untrusted-config-source")
          ),
          ...Arr.map(
            [
              "mod unrelated { use spl_token; }\nmod m {}\nuse m as a0;\nuse a0 as a1;\nuse a1 as a2;\nuse a2 as a3;\nuse a3 as a4;\nuse a4 as a5;\nuse a5 as a6;\nuse a6 as a7;\nuse a7::*;\nuse spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
              "mod unrelated { use crate::evil as spl_token; }\nmod m {}\nuse crate::m::*;\nuse crate::state::*;\nuse spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
              "use a as b;\nuse b as a;\nuse a::*;\nmod unrelated { use spl_token; }\nuse spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
              "mod a { pub use super::b::*; }\nmod b { pub use super::a::*; }\nuse a::*;\nmod unrelated { use spl_token; }\nuse spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }",
            ],
            expecting(RS_FILE, "accepted")
          ),
        ]);
        const read = "use spl_token::FEE;\nfn f(a: u64) -> u64 { a * FEE }\n";
        const scale =
          "use spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }\n";
        const aliases = yield* exhaustive({
          axes: {
            count: [1, 10, 30, 31, 33, 64] as const,
            hostile: [false, true] as const,
          },
          prop: ({ count, hostile }) =>
            Effect.sync(() => {
              const body = hostile
                ? "pub use crate::evil as spl_token;"
                : "pub fn g() {}";
              const chain = Arr.join(
                Arr.makeBy(
                  count,
                  (k) =>
                    `use ${k === 0 ? "m" : `a${String(k - 1)}`} as a${String(k)};\n`
                ),
                ""
              );
              const res = runGate([
                {
                  path: RS_FILE,
                  source: `mod u { use spl_token; }\nmod m { ${body} }\n${chain}use a${String(count - 1)}::*;\n${read}`,
                },
              ]);
              assertValidVerdict(res);
              assert.strictEqual(res.accepted, !hostile && count + 1 < 32);
            }),
        });
        assert.strictEqual(aliases._tag, "Passed", JSON.stringify(aliases));
        const wide = yield* exhaustive({
          axes: {
            count: [1, 150, 600] as const,
            hostile: [false, true] as const,
          },
          prop: ({ count, hostile }) =>
            Effect.sync(() => {
              const modules = Arr.join(
                Arr.makeBy(
                  count,
                  (k) => `mod m${String(k)} {}\nuse m${String(k)}::*;\n`
                ),
                ""
              );
              const last = hostile
                ? "mod z { pub use crate::evil as spl_token; }\nuse z::*;\n"
                : "mod z { use spl_token; }\n";
              const res = runGate([
                { path: RS_FILE, source: `${modules}${last}${scale}` },
              ]);
              assertValidVerdict(res);
              assert.strictEqual(res.accepted, !hostile);
            }),
        });
        assert.strictEqual(wide._tag, "Passed", JSON.stringify(wide));
      }),
    TIMEOUT
  );

  it.effect(
    "charges every request and supplier pairing and adds up hops across globs",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
        const unrelated = "mod u { use spl_token; }";
        const alias = (hostile: boolean) =>
          hostile ? "pub use crate::evil as spl_token;" : "";
        const scale =
          "use spl_token::state::Mint;\nfn f(a: u64, mint: &Mint) -> u64 { a * 10u64.pow(mint.decimals as u32) }";
        const accepts = (parts: ReadonlyArray<string>) => {
          const source = Arr.join([unrelated, ...parts, scale], "\n");
          const res = runGate([{ path: RS_FILE, source }]);
          assertValidVerdict(res);
          return res.accepted;
        };
        const fan = yield* exhaustive({
          axes: {
            count: [90, 1, 20, 70, 600] as const,
            shared: [false, true] as const,
            late: [false, true] as const,
            hostile: [false, true] as const,
          },
          prop: ({ count, shared, late, hostile }) =>
            Effect.sync(() => {
              const requests = lines(
                count,
                (k) =>
                  `mod p${k} { pub use x::${shared ? "" : `y${k}::`}*; }\nuse p${k}::*;`
              );
              const modules = lines(
                count,
                (k) => `pub mod w${k} { pub mod x {} }`
              );
              const prefix = late ? "q::r::s::t::" : "";
              const actual = accepts([
                requests,
                late
                  ? `mod q { pub mod r { pub mod s { pub mod t { ${modules} } } } }`
                  : modules,
                lines(count, (k) => `use ${prefix}w${k}::*;`),
                `mod z { ${alias(hostile)} }\nuse z::*;`,
              ]);
              assert.strictEqual(actual, !hostile && (shared || count < 80));
            }),
        });
        assert.strictEqual(fan._tag, "Passed", JSON.stringify(fan));
        const chain = yield* exhaustive({
          axes: {
            links: [1, 5, 10, 11, 20, 33] as const,
            supplied: [false, true] as const,
            hostile: [false, true] as const,
          },
          prop: ({ links, supplied, hostile }) =>
            Effect.sync(() => {
              const actual = accepts(
                supplied
                  ? [
                      `mod n0 { ${Arr.join(
                        Arr.makeBy(
                          links,
                          (k) => `pub mod n${String(k + 1)} { `
                        ),
                        ""
                      )}${alias(hostile)}${Str.repeat(links)(" }")} }`,
                      lines(links + 1, (k) => `use n${k}::*;`),
                    ]
                  : [
                      Arr.join(
                        Arr.makeBy(
                          links,
                          (k) =>
                            `mod m${String(k)} { pub use super::m${String(k + 1)}::*; }`
                        ),
                        "\n"
                      ),
                      `mod m${String(links)} { ${alias(hostile)} }\nuse m0::*;`,
                    ]
              );
              assert.strictEqual(actual, !hostile && links * 3 + 1 < 32);
            }),
        });
        assert.strictEqual(chain._tag, "Passed", JSON.stringify(chain));
      }),
    TIMEOUT
  );

  it.effect(
    "changes verdicts when governedConfigModules or liveStateCalls change",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
        const governed =
          'import { mint } from "../config/tokens.ts";\nexport const f = (a: bigint) => a * (10n ** BigInt(mint.decimals));';
        const live =
          'import { getMint } from "@solana/spl-token";\nconst mint = await getMint(c, k);\nexport const f = (a: bigint) => a * (10n ** BigInt(mint.decimals));';
        const liveRust =
          "use spl_token::state::Mint;\nfn f(a: u64, d: &D) -> u64 { let mint = Mint::unpack(d)?; a * 10u64.pow(mint.decimals as u32) }";
        yield* checkExpectations([expecting(TS_FILE, "accepted")(governed)], {
          governedConfigModules: ["src/config/tokens.ts"],
        });
        const without = runGate([{ path: TS_FILE, source: governed }]);
        assertValidVerdict(without);
        assert.include(codesOf(without), "untrusted-config-source");
        assert.include(codesOf(without), "hardcoded-magic-constant");
        yield* checkExpectations(
          [
            expecting(TS_FILE, "accepted")(live),
            expecting(RS_FILE, "accepted")(liveRust),
          ],
          { liveStateCalls: ["getMint", "Mint::unpack"] }
        );
        yield* checkExpectations(
          [
            expecting(TS_FILE, "hardcoded-magic-constant")(live),
            expecting(RS_FILE, "hardcoded-magic-constant")(liveRust),
          ],
          { liveStateCalls: [] }
        );
        const spoofed = runGate([
          {
            path: TS_FILE,
            source:
              'import { mint } from "../evil.ts";\nexport const f = (a: bigint) => a * (10n ** BigInt(mint.decimals));',
          },
        ]);
        assert.deepStrictEqual(codesOf(spoofed), [
          "hardcoded-magic-constant",
          "untrusted-config-source",
        ]);
      }),
    TIMEOUT
  );
};
