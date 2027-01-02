import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import * as C from "../../contract/zero-magic-constant.ts";
import { exhaustive } from "../../exhaustive.fake.ts";
import * as W from "../zero-magic-constant.ts";
import { assertValidVerdict } from "../zero-magic-harness.fake.ts";
import { codesOf, it, prepareRust, TIMEOUT, zmcOps } from "./shared.fake.ts";

const { defaultPolicy, runGate } = zmcOps;

export const registerContractAndIdentityTests = () => {
  it.effect(
    "enforces strict contract decoding, fail-closed invalid JSON, and order-independent verdict digests",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
        const badPayloads = [
          "",
          "{not json",
          '{"schemaVersion":"zero-magic-constant/1","schemaVersion":"zero-magic-constant/1"}',
          JSON.stringify({
            schemaVersion: "zero-magic-constant/2",
            policy: { mathPaths: ["src/math/**"] },
            files: [],
          }),
          JSON.stringify({
            schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
            policy: { mathPaths: [] },
            files: [],
          }),
          JSON.stringify({
            schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
            policy: { mathPaths: ["../escape/**"] },
            files: [],
          }),
          JSON.stringify({
            schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
            policy: {
              mathPaths: ["src/math/**"],
              allowedTrivialIdentities: ["0", "1", "10000"],
            },
            files: [],
          }),
          JSON.stringify({
            schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
            policy: {
              mathPaths: ["src/math/**"],
              governedConfigRoots: ["bad-ident"],
            },
            files: [],
          }),
          JSON.stringify({
            schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
            policy: { mathPaths: ["src/math/**"], extraField: true },
            files: [],
          }),
          JSON.stringify({
            schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
            policy: { mathPaths: ["src/math/**"] },
            files: [
              { path: "src/math/a.ts", source: "export const x = 1;" },
              { path: "src/math/a.ts", source: "export const y = 2;" },
            ],
          }),
          JSON.stringify({
            schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
            policy: { mathPaths: ["src/math/**"] },
            files: [{ path: "../outside.ts", source: "export const x = 1;" }],
          }),
        ] as const;
        const verdict = yield* exhaustive({
          axes: { raw: badPayloads },
          prop: ({ raw }) =>
            Effect.sync(() => {
              const res = W.evaluateZeroMagicConstantGateJson(raw);
              assertValidVerdict(res);
              assert.isFalse(res.accepted, raw);
              assert.deepStrictEqual(codesOf(res), ["invalid-input"], raw);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const filesA: ReadonlyArray<C.ZeroMagicConstantSource> = [
          {
            path: "src/math/fee.ts",
            source: "export const f = (a: bigint) => (a * 30n) / 10_000n;\n",
          },
          {
            path: "programs/vault/math/risk.rs",
            source: "pub fn cap(x: u64) -> u64 { x.min(1_000_000u64) }\n",
          },
          {
            path: "src/ui/display.ts",
            source: "export const width = 1280;\n",
          },
        ];
        const filesB = Arr.reverse(filesA);
        const vA = W.evaluateZeroMagicConstantGateJson(
          JSON.stringify({
            schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
            policy: defaultPolicy(),
            files: filesA,
          })
        );
        const vB = W.evaluateZeroMagicConstantGateJson(
          JSON.stringify({
            schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
            policy: defaultPolicy(),
            files: filesB,
          })
        );
        assertValidVerdict(vA);
        assertValidVerdict(vB);
        assert.isFalse(vA.accepted);
        assert.isTrue(
          Result.isFailure(
            S.decodeResult(C.ZeroMagicConstantVerdict)({
              ...vA,
              accepted: true,
            })
          )
        );
        assert.strictEqual(vA.verdictDigest, vB.verdictDigest);
        assert.deepStrictEqual(vA.checkedFiles, [
          "programs/vault/math/risk.rs",
          "src/math/fee.ts",
        ]);
        assert.deepStrictEqual(vA.skippedFiles, ["src/ui/display.ts"]);
      }),
    TIMEOUT
  );

  it.effect(
    "accepts versioned governed config, live chain state, and explicit trivial identities in TS/JS and Rust",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
        const tsAllowed = [
          "export const fee = (amount: bigint, config: { feeBps: bigint; bpsScale: bigint }) => (amount * config.feeBps) / config.bpsScale;",
          'import { getMint } from "@solana/spl-token";\nconst mint = await getMint(connection, key);\nexport const scale = (amount: bigint) => amount * (10n ** BigInt(mint.decimals));',
          'import * as spl from "@solana/spl-token";\nconst mint = await spl.getMint(connection, key);\nexport const scaleFloat = (amount: number) => amount * Math.pow(10, mint.decimals);',
          "export const util = (u: number, riskParams: { base: number; slope: number }) => riskParams.base + (1.0 - u) * riskParams.slope;",
          "export const rent = (rent: { minimumBalance: (n: number) => bigint }, space: number) => rent.minimumBalance(space);",
          "export const midpoint = (a: bigint, b: bigint) => (a + b) / 2n;",
          "export const sign = (x: bigint) => (x < 0n ? -1n : x === 0n ? 0n : 1n);",
          "export const delta = (x: number) => (x === 0 ? -1 : x * 2 + 1);",
          "export type RiskVersion = { readonly version: 3; readonly maxTier: 100 };\nexport const check = (x: bigint, params: { cap: bigint }) => (x > params.cap ? params.cap : x);",
        ] as const;

        const rustAllowed = [
          "pub fn fee(amount: u64, config: &FeeConfig) -> u64 { amount.saturating_mul(config.fee_bps) / config.bps_scale }",
          "use spl_token::state::Mint;\npub fn scale_from_mint(amount: u128, mint: &Mint) -> u128 { amount * 10u128.pow(mint.decimals as u32) }",
          "use anchor_spl::token::Mint;\nuse anchor_lang::prelude::*;\npub fn scale_checked(amount: u64, mint: &Account<'_, Mint>) -> Option<u64> { amount.checked_mul(u64::checked_pow(10, u32::from(mint.decimals))?) }",
          "use solana_program::rent::Rent;\npub fn rent_exempt(space: usize) -> Result<u64, Err> { let rent = Rent::get()?; Ok(rent.minimum_balance(space)) }",
          "pub fn util_rate(u: f64, risk_params: &RiskParams) -> f64 { risk_params.base + (1.0 - u) * risk_params.slope }",
          "pub fn midpoint(a: u64, b: u64) -> u64 { (a + b) / 2u64 }",
          "pub fn clamp_sign(x: i64) -> i64 { if x < 0i64 { -1i64 } else if x == 0i64 { 0i64 } else { 1i64 } }",
          "pub fn tuple_and_pubkey(pair: (u64, u64, u64, u64), key: [u8; 32], params: &Params) -> u64 { let _ = key; pair.0 + pair.3 + params.offset }",
        ] as const;

        const jsAllowed = [
          "export const midpoint = (a, b) => (a + b) / 2n;",
          "export const delta = (x) => (x === 0 ? -1 : x * 2 + 1);",
        ] as const;
        const tsExts = [".ts", ".mts", ".js", ".mjs"] as const;
        const checkedExts = new Set<string>();
        let completed = 0;
        const samples = Arr.flatMap(tsExts, (ext) => {
          const snippets =
            ext === ".js" || ext === ".mjs" ? jsAllowed : tsAllowed;
          return Arr.map(snippets, (snippet) => ({ ext, snippet }));
        });
        const vTs = yield* exhaustive({
          axes: { sample: samples },
          prop: ({ sample }) =>
            Effect.sync(() => {
              const { ext, snippet } = sample;
              const verdict = runGate([
                { path: `src/math/ok${ext}`, source: `${snippet}\n` },
                {
                  path: "src/non-math/ignore.ts",
                  source: "export const MAGIC = 999_999;\n",
                },
              ]);
              assertValidVerdict(verdict);
              assert.isTrue(
                verdict.accepted,
                verdict.accepted
                  ? undefined
                  : `${ext}: ${JSON.stringify(verdict.violations)}`
              );
              assert.deepStrictEqual(verdict.checkedFiles, [
                `src/math/ok${ext}`,
              ]);
              assert.deepStrictEqual(verdict.skippedFiles, [
                "src/non-math/ignore.ts",
              ]);
              checkedExts.add(ext);
              completed += 1;
            }),
        });
        assert.strictEqual(vTs._tag, "Passed", JSON.stringify(vTs));
        assert.strictEqual(
          completed,
          2 * tsAllowed.length + 2 * jsAllowed.length
        );
        assert.sameMembers([...checkedExts], [...tsExts]);

        const vRs = yield* exhaustive({
          axes: { snippet: rustAllowed },
          prop: ({ snippet }) =>
            Effect.sync(() => {
              const verdict = runGate([
                {
                  path: "programs/vault/math/ok.rs",
                  source: `${snippet}\n`,
                },
                {
                  path: "programs/vault/other/ignore.rs",
                  source: "pub const IGNORED: u64 = 10_000;\n",
                },
              ]);
              assertValidVerdict(verdict);
              assert.isTrue(
                verdict.accepted,
                verdict.accepted
                  ? undefined
                  : `rust: ${JSON.stringify(verdict.violations)}`
              );
              assert.deepStrictEqual(verdict.checkedFiles, [
                "programs/vault/math/ok.rs",
              ]);
              assert.deepStrictEqual(verdict.skippedFiles, [
                "programs/vault/other/ignore.rs",
              ]);
            }),
        });
        assert.strictEqual(vRs._tag, "Passed", JSON.stringify(vRs));
      }),
    TIMEOUT
  );
};
