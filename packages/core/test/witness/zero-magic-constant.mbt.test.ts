import { assert, describe, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const TIMEOUT = 60_000;

const defaultPolicy = (
  mathPaths: readonly [string, ...Array<string>] = [
    "src/math/**",
    "programs/**/math/*.rs",
  ],
  extra: Partial<C.ZeroMagicConstantPolicy> = {}
): C.ZeroMagicConstantPolicy => ({
  mathPaths,
  ...extra,
});

const runGate = (
  files: ReadonlyArray<C.ZeroMagicConstantSource>,
  policy: C.ZeroMagicConstantPolicy = defaultPolicy()
): C.ZeroMagicConstantVerdict =>
  W.evaluateZeroMagicConstantGate({
    schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
    policy,
    files,
  });

const codesOf = (
  verdict: C.ZeroMagicConstantVerdict
): ReadonlyArray<C.ZeroMagicConstantViolationCode> =>
  Arr.dedupe(Arr.map(verdict.violations, (v) => v.code));

const assertValidVerdict = (verdict: C.ZeroMagicConstantVerdict) => {
  const decoded = S.decodeResult(C.ZeroMagicConstantVerdict)(verdict);
  assert.isTrue(
    Result.isSuccess(decoded),
    Result.isFailure(decoded) ? decoded.failure.message : ""
  );
  assert.strictEqual(verdict.accepted, verdict.violations.length === 0);
  for (const finding of verdict.violations) {
    if (finding.span !== undefined) {
      assert.strictEqual(finding.line, finding.span.line);
      assert.strictEqual(finding.column, finding.span.column);
      assert.isAtLeast(finding.span.end, finding.span.start);
      assert.isAtLeast(finding.span.line, 1);
      assert.isAtLeast(finding.span.column, 1);
    }
  }
};

describe("@proofseam/core Zero-Magic-Constant Formula Gate MBT", () => {
  it.effect(
    "enforces strict contract decoding, fail-closed invalid JSON, and order-independent verdict digests",
    () =>
      Effect.gen(function* () {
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
        const tsAllowed = [
          "export const fee = (amount: bigint, config: { feeBps: bigint; bpsScale: bigint }) => (amount * config.feeBps) / config.bpsScale;",
          "export const scale = (amount: bigint, mint: { decimals: number }) => amount * (10n ** BigInt(mint.decimals));",
          "export const scaleFloat = (amount: number, mint: { decimals: number }) => amount * Math.pow(10, mint.decimals);",
          "export const scaleCfg = (amount: bigint, config: { decimals: number }) => amount * (10n ** BigInt(config.decimals));",
          "export const util = (u: number, riskParams: { base: number; slope: number }) => riskParams.base + (1.0 - u) * riskParams.slope;",
          "export const rent = (rent: { minimumBalance: (n: number) => bigint }, space: number) => rent.minimumBalance(space);",
          "export const midpoint = (a: bigint, b: bigint) => (a + b) / 2n;",
          "export const sign = (x: bigint) => (x < 0n ? -1n : x === 0n ? 0n : 1n);",
          "export const delta = (x: number) => (x === 0 ? -1 : x * 2 + 1);",
          "export type RiskVersion = { readonly version: 3; readonly maxTier: 100 };\nexport const check = (x: bigint, params: { cap: bigint }) => (x > params.cap ? params.cap : x);",
        ] as const;

        const rustAllowed = [
          "pub fn fee(amount: u64, config: &FeeConfig) -> u64 { amount.saturating_mul(config.fee_bps) / config.bps_scale }",
          "pub fn scale_from_mint(amount: u128, mint: &Mint) -> u128 { amount * 10u128.pow(mint.decimals as u32) }",
          "pub fn scale_checked(amount: u64, mint: &Mint) -> Option<u64> { amount.checked_mul(u64::checked_pow(10, u32::from(mint.decimals))?) }",
          "pub fn rent_exempt(space: usize) -> Result<u64, Err> { let rent = Rent::get()?; Ok(rent.minimum_balance(space)) }",
          "pub fn util_rate(u: f64, risk_params: &RiskParams) -> f64 { risk_params.base + (1.0 - u) * risk_params.slope }",
          "pub fn midpoint(a: u64, b: u64) -> u64 { (a + b) / 2u64 }",
          "pub fn clamp_sign(x: i64) -> i64 { if x < 0i64 { -1i64 } else if x == 0i64 { 0i64 } else { 1i64 } }",
          "pub fn tuple_and_pubkey(pair: (u64, u64, u64, u64), key: [u8; 32], params: &Params) -> u64 { let _ = key; pair.0 + pair.3 + params.offset }",
        ] as const;

        const tsExts = [".ts", ".mts", ".js", ".mjs"] as const;
        const vTs = yield* exhaustive({
          axes: {
            ext: tsExts,
            snippet: tsAllowed,
          },
          prop: ({ ext, snippet }) =>
            Effect.sync(() => {
              if (
                (ext === ".js" || ext === ".mjs") &&
                (Str.includes(": ")(snippet) ||
                  Str.includes("export type")(snippet))
              )
                return;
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
                `${ext}: ${JSON.stringify(verdict.violations)}`
              );
              assert.deepStrictEqual(verdict.checkedFiles, [
                `src/math/ok${ext}`,
              ]);
              assert.deepStrictEqual(verdict.skippedFiles, [
                "src/non-math/ignore.ts",
              ]);
            }),
        });
        assert.strictEqual(vTs._tag, "Passed", JSON.stringify(vTs));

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
                `rust: ${JSON.stringify(verdict.violations)}`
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

  it.effect(
    "catches every adversarial TypeScript/JavaScript magic constant and bypass with exact witnesses",
    () =>
      Effect.gen(function* () {
        const tsPad = (pad: number) =>
          pad === 0
            ? ""
            : Arr.join(
                Arr.makeBy(
                  pad,
                  (i) => `export const ok${String(i)} = (x: number) => x;\n`
                ),
                ""
              );

        const tsDomains = [
          "feeBps",
          "minRent",
          "decimalsScale",
          "reserveMult",
          "utilThresh",
          "capLimit",
          "adj",
        ] as const;
        const tsDirectForms = [
          "30n",
          "10_000n",
          "2_039_280n",
          "1_000_000n",
          "500_000n",
          "-5n",
        ] as const;
        const tsCatOf = (
          domain: (typeof tsDomains)[number]
        ): C.ZeroMagicConstantCategory => {
          if (domain === "feeBps") return "fee-or-bps";
          if (domain === "minRent") return "rent-or-lamports";
          if (domain === "decimalsScale") return "decimals-or-scale";
          if (domain === "reserveMult") return "reserve-or-multiplier";
          if (domain === "utilThresh") return "utilization-or-threshold";
          if (domain === "capLimit") return "cap-or-limit";
          return "general-numeric";
        };

        const vDirect = yield* exhaustive({
          axes: {
            pad: [0, 2] as const,
            domain: tsDomains,
            lit: tsDirectForms,
          },
          prop: ({ pad, domain, lit }) =>
            Effect.sync(() => {
              const body = `export const ${domain} = (a: bigint) => a + ${lit};`;
              const verdict = runGate([
                {
                  path: "src/math/direct.ts",
                  source: `${tsPad(pad)}${body}\n`,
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
                    (domain === "adj" || v.category === tsCatOf(domain))
                ),
                `${domain}/${lit}: ${JSON.stringify(verdict.violations)}`
              );
            }),
        });
        assert.strictEqual(vDirect._tag, "Passed", JSON.stringify(vDirect));

        const tsExtraDirect = [
          "export const reserveMult = (x: number) => x * 1.25;",
          "export const utilThresh = (u: number) => u > 0.85;",
          "export const adj = (x: number) => x + -50;",
          "export enum RiskFee { TakerBps = 30 }\nexport const f = (a: number) => a;",
          "export const fee = (a: bigint, feeBps = 30n) => a * feeBps;",
        ] as const;
        const vExtraDirect = yield* exhaustive({
          axes: {
            pad: [0, 2] as const,
            body: tsExtraDirect,
          },
          prop: ({ pad, body }) =>
            Effect.sync(() => {
              const verdict = runGate([
                {
                  path: "src/math/extra-direct.ts",
                  source: `${tsPad(pad)}${body}\n`,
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

        const tsObfExprs = [
          "100 + 50",
          "1 + 1",
          "1 << 10",
          "10 ** 6",
          "Math.pow(10, 6)",
          "0x2710",
          "0x1",
          "0b11110",
          "0o36",
          "1e6",
          "1e0",
          "1.0_0",
          "+100",
          "~0",
          "-(-1)",
          "-0",
          'Number("10000")',
          'parseInt("30", 10)',
          'parseFloat("0.05")',
          '+"30"',
          '"123456".length',
          "[0, 0, 0].length",
        ] as const;
        const vObf = yield* exhaustive({
          axes: {
            pad: [0, 2] as const,
            expr: tsObfExprs,
          },
          prop: ({ pad, expr }) =>
            Effect.sync(() => {
              const verdict = runGate([
                {
                  path: "src/math/obf.ts",
                  source: `${tsPad(pad)}export const f = (a: number) => a * (${expr});\n`,
                },
              ]);
              assertValidVerdict(verdict);
              assert.isFalse(verdict.accepted, expr);
              assert.isTrue(
                Arr.some(
                  verdict.violations,
                  (v) =>
                    v.code === "obfuscated-constant-expression" &&
                    v.line === pad + 1
                ),
                `${expr}: ${JSON.stringify(verdict.violations)}`
              );
            }),
        });
        assert.strictEqual(vObf._tag, "Passed", JSON.stringify(vObf));

        const tsBigIntObf = ["10n ** 6n", 'BigInt("1000000")'] as const;
        const vBigObf = yield* exhaustive({
          axes: {
            pad: [0, 2] as const,
            expr: tsBigIntObf,
          },
          prop: ({ pad, expr }) =>
            Effect.sync(() => {
              const verdict = runGate([
                {
                  path: "src/math/big-obf.ts",
                  source: `${tsPad(pad)}export const f = (a: bigint) => a * (${expr});\n`,
                },
              ]);
              assertValidVerdict(verdict);
              assert.isFalse(verdict.accepted, expr);
              assert.isTrue(
                Arr.some(
                  verdict.violations,
                  (v) =>
                    v.code === "obfuscated-constant-expression" &&
                    v.line === pad + 1
                ),
                `${expr}: ${JSON.stringify(verdict.violations)}`
              );
            }),
        });
        assert.strictEqual(vBigObf._tag, "Passed", JSON.stringify(vBigObf));

        const tsAliasBodies = [
          "const FEE_BPS = 30n;\nexport const f = (a: bigint) => a * FEE_BPS;",
          "const A = 100n;\nconst B = A;\nconst C = B;\nexport const f = (x: bigint) => x * C;",
          "export const f = (a: bigint) => a * LATER_BPS;\nconst LATER_BPS = 30n;",
          "const ONE = 1;\nconst THREE = ONE + ONE + ONE;\nexport const f = (a: number) => a * THREE;",
          "const [fee, scale] = [30, 10_000];\nexport const f = (a: number) => (a * fee) / scale;",
          "const FEES = { taker: 30 };\nexport const f = (a: number) => a * FEES.taker;",
          "export const f = (a: number) => { let k = 0; k = 30; return a * k; };",
        ] as const;
        const vAlias = yield* exhaustive({
          axes: {
            pad: [0, 2] as const,
            body: tsAliasBodies,
          },
          prop: ({ pad, body }) =>
            Effect.sync(() => {
              const verdict = runGate([
                {
                  path: "src/math/alias.ts",
                  source: `${tsPad(pad)}${body}\n`,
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

        const tsShadowBodies = [
          "const config = { feeBps: 30n };\nexport const f = (a: bigint) => a * config.feeBps;",
          "const mint = { decimals: 6 };\nexport const f = (a: bigint) => a * (10n ** BigInt(mint.decimals));",
        ] as const;
        const vShadow = yield* exhaustive({
          axes: {
            pad: [0, 2] as const,
            body: tsShadowBodies,
          },
          prop: ({ pad, body }) =>
            Effect.sync(() => {
              const verdict = runGate([
                {
                  path: "src/math/shadow.ts",
                  source: `${tsPad(pad)}${body}\n`,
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

  it.effect(
    "catches every adversarial Rust AST magic constant and bypass with exact witnesses",
    () =>
      Effect.gen(function* () {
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

  it.effect(
    "fails closed on unparseable files, unsupported targets, empty math scope, and restricted trivial policies",
    () =>
      Effect.gen(function* () {
        const unparseable: ReadonlyArray<readonly [string, string]> = [
          ["src/math/broken.ts", "export const fee = (a: bigint => a * ;"],
          ["src/math/broken.js", "export function f( { return 1; }"],
          ["src/math/dup.ts", "export const ok = 1;\nexport const ok = 1;\n"],
          ["src/math/octal.ts", "export const x = 0_1;\n"],
          ["programs/vault/math/broken.rs", "pub fn f(a: u64 -> u64 { a + }"],
        ];
        const vParse = yield* exhaustive({
          axes: { item: unparseable },
          prop: ({ item }) =>
            Effect.sync(() => {
              const [file, source] = item;
              const verdict = runGate([{ path: file, source }]);
              assertValidVerdict(verdict);
              assert.isFalse(verdict.accepted, file);
              assert.deepStrictEqual(
                codesOf(verdict),
                ["unparseable-source"],
                file
              );
              assert.isDefined(verdict.violations[0]?.span, file);
            }),
        });
        assert.strictEqual(vParse._tag, "Passed", JSON.stringify(vParse));

        const unsupported: ReadonlyArray<C.ZeroMagicConstantSource> = [
          { path: "src/math/fee.py", source: "fee = amount * 30\n" },
          { path: "src/math/fee.sol", source: "contract F { uint x = 30; }\n" },
          { path: "src/math/fee.go", source: "package math\n" },
          { path: "src/math/README", source: "plain text\n" },
          {
            path: "src/math/mismatch.ts",
            source: "pub fn f(x: u64) -> u64 { x }\n",
            language: "rust",
          },
          {
            path: "programs/vault/math/mismatch.rs",
            source: "export const x = 1;\n",
            language: "typescript",
          },
        ];
        const vUnsup = yield* exhaustive({
          axes: { entry: unsupported },
          prop: ({ entry }) =>
            Effect.sync(() => {
              const verdict = runGate([entry]);
              assertValidVerdict(verdict);
              assert.isFalse(verdict.accepted, entry.path);
              assert.deepStrictEqual(
                codesOf(verdict),
                ["unsupported-target"],
                entry.path
              );
            }),
        });
        assert.strictEqual(vUnsup._tag, "Passed", JSON.stringify(vUnsup));

        const emptyDefault = runGate([
          { path: "src/other/file.ts", source: "export const x = 1;\n" },
        ]);
        assertValidVerdict(emptyDefault);
        assert.isFalse(emptyDefault.accepted);
        assert.deepStrictEqual(codesOf(emptyDefault), ["empty-math-scope"]);

        const emptyAllowed = runGate(
          [{ path: "src/other/file.ts", source: "export const x = 1;\n" }],
          defaultPolicy(["src/math/**"], { requireNonEmptyMatches: false })
        );
        assertValidVerdict(emptyAllowed);
        assert.isTrue(emptyAllowed.accepted);

        const narrowPolicy = defaultPolicy(["src/math/**"], {
          allowedTrivialIdentities: ["0", "1"],
        });
        const vNarrow = runGate(
          [
            {
              path: "src/math/narrow.ts",
              source:
                "export const half = (x: number) => x / 2;\nexport const neg = (x: number) => x * -1;\n",
            },
          ],
          narrowPolicy
        );
        assertValidVerdict(vNarrow);
        assert.isFalse(vNarrow.accepted);
        assert.strictEqual(vNarrow.violations.length, 2);

        const diagsWithMath = W.collectDiagnostics({
          filename: "src/math/fee.ts",
          source: "export const fee = (a: bigint) => (a * 30n) / 10_000n;\n",
          mathPaths: ["src/math/**"],
        });
        assert.isAbove(diagsWithMath.length, 0);
        assert.isTrue(
          Arr.every(diagsWithMath, (d) => d.code === "PROOFSEAM_MAGIC_CONSTANT")
        );

        const diagsWithoutMath = W.collectDiagnostics({
          filename: "src/math/fee.ts",
          source: "export const fee = (a: bigint) => (a * 30n) / 10_000n;\n",
        });
        assert.strictEqual(diagsWithoutMath.length, 0);
      }),
    TIMEOUT
  );

  it.effect(
    "fuzzes randomized TS and Rust arithmetic formulas against a sound reference oracle",
    () =>
      Effect.gen(function* () {
        const trivialSet = new Set(["0", "1", "2", "-1"]);
        const nums = [
          "0",
          "1",
          "2",
          "-1",
          "3",
          "6",
          "10",
          "30",
          "100",
          "10000",
          "10_000",
          "0x2710",
          "1e6",
          "0.05",
          "-5",
        ] as const;
        const ops = ["+", "-", "*"] as const;
        let sawAccepted = 0;
        let sawRejected = 0;

        const verdict = yield* checkTape({
          seed: 0x289_0001,
          runs: 300,
          gen: (t) => ({
            lang: t.pick(["ts", "rust"] as const) ?? "ts",
            mode:
              t.pick(["literal", "fold", "alias", "governed"] as const) ??
              "literal",
            n1: t.pick(nums) ?? "1",
            n2: t.pick(nums) ?? "2",
            op: t.pick(ops) ?? "*",
          }),
          prop: ({ lang, mode, n1, n2, op }) =>
            Effect.sync(() => {
              const isTriv = (s: string) => trivialSet.has(s);
              let source = "";
              let expectedPass = false;
              if (lang === "ts") {
                if (mode === "governed") {
                  source = `export const f = (x: number, config: { k: number }) => x ${op} config.k;\n`;
                  expectedPass = true;
                } else if (mode === "literal") {
                  source = `export const f = (x: number) => x ${op} (${n1});\n`;
                  expectedPass = isTriv(n1);
                } else if (mode === "fold") {
                  source = `export const f = (x: number) => x ${op} (${n1} ${op} ${n2});\n`;
                  expectedPass = false;
                } else {
                  source = `const K = ${n1};\nexport const f = (x: number) => x ${op} K;\n`;
                  expectedPass = isTriv(n1);
                }
                const res = runGate([{ path: "src/math/fuzz.ts", source }]);
                assertValidVerdict(res);
                assert.strictEqual(res.accepted, expectedPass, source);
              } else {
                const isFloat =
                  Str.includes(".")(n1) ||
                  Str.includes("e")(n1) ||
                  Str.includes(".")(n2) ||
                  Str.includes("e")(n2);
                const ty = isFloat ? "f64" : "i64";
                const cast = (s: string) =>
                  isFloat &&
                  !Str.includes(".")(s) &&
                  !Str.includes("e")(s) &&
                  !Str.startsWith("0x")(s)
                    ? `${s}.0`
                    : s;
                const a1 = cast(n1);
                const a2 = cast(n2);
                const rsTriv = (s: string) =>
                  s === "0" ||
                  s === "1" ||
                  s === "2" ||
                  s === "-1" ||
                  s === "0.0" ||
                  s === "1.0" ||
                  s === "2.0" ||
                  s === "-1.0";
                if (mode === "governed") {
                  source = `pub fn f(x: ${ty}, config: &Cfg) -> ${ty} { x ${op} config.k }\n`;
                  expectedPass = true;
                } else if (mode === "literal") {
                  if (isFloat && Str.startsWith("0x")(a1)) return;
                  source = `pub fn f(x: ${ty}) -> ${ty} { x ${op} (${a1}) }\n`;
                  expectedPass = rsTriv(a1);
                } else if (mode === "fold") {
                  if (
                    isFloat &&
                    (Str.startsWith("0x")(a1) || Str.startsWith("0x")(a2))
                  )
                    return;
                  source = `pub fn f(x: ${ty}) -> ${ty} { x ${op} (${a1} ${op} ${a2}) }\n`;
                  expectedPass = false;
                } else {
                  if (isFloat && Str.startsWith("0x")(a1)) return;
                  source = `const K: ${ty} = ${a1};\npub fn f(x: ${ty}) -> ${ty} { x ${op} K }\n`;
                  expectedPass = rsTriv(a1);
                }
                const res = runGate([
                  { path: "programs/vault/math/fuzz.rs", source },
                ]);
                assertValidVerdict(res);
                assert.strictEqual(res.accepted, expectedPass, source);
              }
              if (expectedPass) sawAccepted += 1;
              else sawRejected += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.isAbove(sawAccepted, 20);
        assert.isAbove(sawRejected, 100);
      }),
    TIMEOUT
  );
});
