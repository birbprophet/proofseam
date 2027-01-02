import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import type * as C from "../../contract/zero-magic-constant.ts";
import { exhaustive } from "../../exhaustive.fake.ts";
import { assertValidVerdict } from "../zero-magic-harness.fake.ts";
import { it, prepareRust, TIMEOUT, zmcOps } from "./shared.fake.ts";

const { runGate } = zmcOps;

export const registerAdversarialRustTests = () => {
  it.effect(
    "catches every adversarial Rust AST magic constant and bypass with exact witnesses",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
        const rsPad = (pad: number) =>
          pad === 0
            ? ""
            : Arr.join(
                Arr.makeBy(
                  pad,
                  (i) => `pub fn id_${String(i)}(x: u64) -> u64 { x }\n`
                ),
                ""
              );

        const rsDomains = [
          "fee_bps",
          "rent_floor",
          "scale_decimals",
          "reserve_mult",
          "util_thresh",
          "max_cap",
          "adj",
        ] as const;
        const rsLits = [
          "30u64",
          "10_000u64",
          "2_039_280_u64",
          "1_000_000u64",
          "8500_u64",
          "500_000u64",
        ] as const;
        const rsCatOf = (
          domain: (typeof rsDomains)[number]
        ): C.ZeroMagicConstantCategory => {
          if (domain === "fee_bps") return "fee-or-bps";
          if (domain === "rent_floor") return "rent-or-lamports";
          if (domain === "scale_decimals") return "decimals-or-scale";
          if (domain === "reserve_mult") return "reserve-or-multiplier";
          if (domain === "util_thresh") return "utilization-or-threshold";
          if (domain === "max_cap") return "cap-or-limit";
          return "general-numeric";
        };

        const vDirect = yield* exhaustive({
          axes: {
            pad: [0, 2] as const,
            domain: rsDomains,
            lit: rsLits,
          },
          prop: ({ pad, domain, lit }) =>
            Effect.sync(() => {
              const body = `pub fn ${domain}(a: u64) -> u64 { a + ${lit} }`;
              const verdict = runGate([
                {
                  path: "programs/vault/math/direct.rs",
                  source: `${rsPad(pad)}${body}\n`,
                },
              ]);
              assertValidVerdict(verdict);
              assert.isFalse(verdict.accepted, `${domain}/${lit}`);
              assert.isTrue(
                Arr.some(
                  verdict.violations,
                  (v) =>
                    v.code === "hardcoded-magic-constant" &&
                    v.line === pad + 1 &&
                    (domain === "adj" || v.category === rsCatOf(domain))
                ),
                `${domain}/${lit}: ${JSON.stringify(verdict.violations)}`
              );
            }),
        });
        assert.strictEqual(vDirect._tag, "Passed", JSON.stringify(vDirect));

        const rsExtraDirect = [
          "pub fn reserve_mult(x: f64) -> f64 { x * 1.25f64 }",
          "pub fn adj(x: i64) -> i64 { x + -50i64 }",
          "pub enum RiskCap { Max = 5000 }\npub fn ok(x: u64) -> u64 { x }",
        ] as const;
        const vExtraDirect = yield* exhaustive({
          axes: {
            pad: [0, 2] as const,
            body: rsExtraDirect,
          },
          prop: ({ pad, body }) =>
            Effect.sync(() => {
              const verdict = runGate([
                {
                  path: "programs/vault/math/extra-direct.rs",
                  source: `${rsPad(pad)}${body}\n`,
                },
              ]);
              assertValidVerdict(verdict);
              assert.isFalse(verdict.accepted, body);
              assert.isTrue(
                Arr.some(
                  verdict.violations,
                  (v) =>
                    v.code === "hardcoded-magic-constant" && v.line === pad + 1
                ),
                `${body}: ${JSON.stringify(verdict.violations)}`
              );
            }),
        });
        assert.strictEqual(
          vExtraDirect._tag,
          "Passed",
          JSON.stringify(vExtraDirect)
        );

        const rsObfBodies = [
          "pub fn f(a: u64) -> u64 { a * (100 + 50) }",
          "pub fn f(a: u64) -> u64 { a * (1 + 1) }",
          "pub fn f(a: u64) -> u64 { a * (1u64 << 10) }",
          "pub fn f(a: u64) -> u64 { a * 10u64.pow(6) }",
          "pub fn f(a: u128) -> Option<u128> { a.checked_mul(10_u128.checked_pow(6)?) }",
          "pub fn f(a: u64) -> u64 { a * u64::pow(10, 6) }",
          "pub fn f(a: u64) -> u64 { a * 100u64.saturating_add(50) }",
          "pub fn f(a: u64) -> u64 { a / 0x2710_u64 }",
          "pub fn f(a: u64) -> u64 { a * 0x1u64 }",
          "pub fn f(a: u64) -> u64 { a * 0b11110 }",
          "pub fn f(a: u64) -> u64 { a * 0o36 }",
          "pub fn f(a: f64) -> f64 { a * 1e6_f64 }",
          "pub fn f(a: u64) -> u64 { a * 0_1u64 }",
          "pub fn f(a: u64) -> u64 { a & !0u64 }",
          "pub fn f(a: i64) -> i64 { a + -0i64 }",
          "pub fn f(a: i64) -> i64 { a * -(-1i64) }",
          'pub fn f(a: u64) -> u64 { a / "10000".parse::<u64>().unwrap() }',
          'pub fn f(a: u64) -> u64 { a * u64::from_str("30").unwrap() }',
          'pub fn f(a: u64) -> u64 { a / u64::from_str_radix("2710", 16).unwrap() }',
          'pub fn f(a: usize) -> usize { a * "123456".len() }',
          "pub fn f(a: usize) -> usize { a * [0u8, 1u8, 2u8].len() }",
        ] as const;
        const vObf = yield* exhaustive({
          axes: {
            pad: [0, 2] as const,
            body: rsObfBodies,
          },
          prop: ({ pad, body }) =>
            Effect.sync(() => {
              const verdict = runGate([
                {
                  path: "programs/vault/math/obf.rs",
                  source: `${rsPad(pad)}${body}\n`,
                },
              ]);
              assertValidVerdict(verdict);
              assert.isFalse(verdict.accepted, body);
              assert.isTrue(
                Arr.some(
                  verdict.violations,
                  (v) =>
                    v.code === "obfuscated-constant-expression" &&
                    v.line === pad + 1
                ),
                `${body}: ${JSON.stringify(verdict.violations)}`
              );
            }),
        });
        assert.strictEqual(vObf._tag, "Passed", JSON.stringify(vObf));

        const rsAliasBodies = [
          "const FEE_BPS: u64 = 30;\npub fn f(a: u64) -> u64 { a * FEE_BPS }",
          "static CAP: u64 = 1_000_000;\npub fn f(a: u64) -> u64 { a.min(CAP) }",
          "pub fn f(a: u64) -> u64 { a * LATER_BPS }\nconst LATER_BPS: u64 = 30;",
          "pub fn f(a: u64) -> u64 { let x = 30u64; let y = x; a * y }",
          "const ONE: u64 = 1;\nconst TWO: u64 = ONE + ONE;\npub fn f(a: u64) -> u64 { a * TWO }",
          "pub struct S;\nimpl S { const FEE: u64 = 30; pub fn f(a: u64) -> u64 { a * Self::FEE } }",
          "mod local_consts { pub const FEE: u64 = 30; }\npub fn f(a: u64) -> u64 { a * local_consts::FEE }",
        ] as const;
        const vAlias = yield* exhaustive({
          axes: {
            pad: [0, 2] as const,
            body: rsAliasBodies,
          },
          prop: ({ pad, body }) =>
            Effect.sync(() => {
              const verdict = runGate([
                {
                  path: "programs/vault/math/alias.rs",
                  source: `${rsPad(pad)}${body}\n`,
                },
              ]);
              assertValidVerdict(verdict);
              assert.isFalse(verdict.accepted, body);
              assert.isTrue(
                Arr.some(
                  verdict.violations,
                  (v) => v.code === "aliased-magic-constant"
                ),
                `${body}: ${JSON.stringify(verdict.violations)}`
              );
            }),
        });
        assert.strictEqual(vAlias._tag, "Passed", JSON.stringify(vAlias));

        const rsShadowBodies = [
          "pub fn f(a: u64) -> u64 { let config = Cfg { fee_bps: 30 }; a * config.fee_bps }",
          "pub fn f(a: u64) -> u64 { let mint = LocalMint { decimals: 6 }; a * 10u64.pow(mint.decimals as u32) }",
        ] as const;
        const vShadow = yield* exhaustive({
          axes: {
            pad: [0, 2] as const,
            body: rsShadowBodies,
          },
          prop: ({ pad, body }) =>
            Effect.sync(() => {
              const verdict = runGate([
                {
                  path: "programs/vault/math/shadow.rs",
                  source: `${rsPad(pad)}${body}\n`,
                },
              ]);
              assertValidVerdict(verdict);
              assert.isFalse(verdict.accepted, body);
              assert.isTrue(
                Arr.some(
                  verdict.violations,
                  (v) => v.code === "untrusted-config-source"
                ),
                `${body}: ${JSON.stringify(verdict.violations)}`
              );
            }),
        });
        assert.strictEqual(vShadow._tag, "Passed", JSON.stringify(vShadow));
      }),
    TIMEOUT
  );
};
