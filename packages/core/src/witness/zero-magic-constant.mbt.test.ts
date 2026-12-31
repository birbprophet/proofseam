import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import {
  parseJsSync,
  parseSourceSync,
  resolveJsxFallback,
} from "./js-parse.ts";
import * as W from "./zero-magic-constant.ts";
import {
  assertValidVerdict,
  checkImport,
  RS_FILE,
} from "./zero-magic-harness.fake.ts";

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

const singlePolicy = (
  files: ReadonlyArray<C.ZeroMagicConstantSource>
): C.ZeroMagicConstantPolicy => {
  const rust = Arr.some(files, (f) => Str.startsWith("programs/")(f.path));
  return defaultPolicy([rust ? "programs/**/math/*.rs" : "src/math/**"]);
};

const runGate = (
  files: ReadonlyArray<C.ZeroMagicConstantSource>,
  policy: C.ZeroMagicConstantPolicy = singlePolicy(files)
): C.ZeroMagicConstantVerdict =>
  W.evaluateZeroMagicConstantGate({
    schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
    policy,
    files,
  });

const lines = (count: number, line: (k: string) => string) =>
  Arr.join(
    Arr.makeBy(count, (k) => line(String(k))),
    "\n"
  );

const GOVERNED = ["@acme/governed", "crate::config", "src/config"] as const;

const codesOf = (
  verdict: C.ZeroMagicConstantVerdict
): ReadonlyArray<C.ZeroMagicConstantViolationCode> =>
  Arr.dedupe(Arr.map(verdict.violations, (v) => v.code));

const TS_FILE = "src/math/case.ts";

interface Expectation {
  readonly file: typeof TS_FILE | typeof RS_FILE;
  readonly source: string;
  readonly code: C.ZeroMagicConstantViolationCode | "accepted";
}

const expecting =
  (file: Expectation["file"], code: Expectation["code"]) =>
  (source: string): Expectation => ({ file, code, source });

const prepareRust = Effect.promise(() => W.prepareRustAnalyzer());

const checkExpectations = (
  cases: ReadonlyArray<Expectation>,
  extra: Partial<C.ZeroMagicConstantPolicy> = {
    governedConfigModules: GOVERNED,
  }
) =>
  Effect.gen(function* () {
    if (Arr.some(cases, ({ file }) => file === RS_FILE)) yield* prepareRust;
    const verdict = yield* exhaustive({
      axes: { item: cases, pad: [0, 2] as const },
      prop: ({ item, pad }) =>
        Effect.sync(() => {
          const { file, source, code } = item;
          const res = runGate(
            [{ path: file, source: `${Str.repeat(pad)("\n")}${source}\n` }],
            { ...singlePolicy([{ path: file, source }]), ...extra }
          );
          assertValidVerdict(res);
          assert.deepStrictEqual(
            codesOf(res),
            code === "accepted" ? [] : [code],
            `${source}: ${JSON.stringify(res.violations)}`
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

describe("@proofseam/core Zero-Magic-Constant Rust analyzer lifecycle MBT", () => {
  it.effect(
    "refuses Rust while unavailable and recovers on demand",
    () =>
      Effect.gen(function* () {
        const clean = {
          path: RS_FILE,
          source: "pub fn f(x: u64) -> u64 { x }",
        };
        const refusal = () => {
          const verdict = runGate([clean]);
          assertValidVerdict(verdict);
          return codesOf(verdict);
        };
        assert.deepStrictEqual(refusal(), ["analyzer-unavailable"]);
        const verdict = yield* exhaustive({
          axes: { failure: ["reject", "throw"] as const },
          prop: ({ failure }) =>
            Effect.gen(function* () {
              const status = yield* Effect.promise(() =>
                W.prepareRustAnalyzer(() => {
                  if (failure === "throw") throw new Error("asset missing");
                  return Promise.reject(new Error("asset missing"));
                })
              );
              assert.deepStrictEqual(status, {
                ready: false,
                message: "asset missing",
              });
              assert.deepStrictEqual(refusal(), ["analyzer-unavailable"]);
              assert.include(
                runGate([clean]).violations[0]?.message ?? "",
                "asset missing"
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        const ready = yield* Effect.promise(() => W.prepareRustAnalyzer());
        assert.deepStrictEqual(ready, { ready: true });
        assert.deepStrictEqual(refusal(), []);
      }),
    TIMEOUT
  );
});

describe("@proofseam/core Zero-Magic-Constant Formula Gate MBT", () => {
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
                `${ext}: ${JSON.stringify(verdict.violations)}`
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

  it.effect(
    "fails closed on unparseable files, unsupported targets, empty math scope, and restricted trivial policies",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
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

        const globs = [
          "src/math/**",
          "src/risk/*.ts",
          "programs/**/math/*.rs",
        ] as const;
        const vScope = yield* exhaustive({
          axes: {
            math: [false, true] as const,
            risk: [false, true] as const,
            rust: [false, true] as const,
          },
          prop: ({ math, risk, rust }) =>
            Effect.sync(() => {
              const present = [math, risk, rust];
              const files = [
                { path: "src/math/a.ts", source: "export const a = 1;\n" },
                { path: "src/risk/b.ts", source: "export const b = 1;\n" },
                { path: RS_FILE, source: "pub fn f(x: u64) -> u64 { x }\n" },
              ];
              const res = runGate(
                [
                  ...Arr.filter(files, (_, i) => present[i] === true),
                  { path: "src/ui/c.ts", source: "export const c = 9;\n" },
                ],
                defaultPolicy([...globs])
              );
              assertValidVerdict(res);
              const idle = Arr.filter(globs, (_, i) => present[i] !== true);
              assert.strictEqual(res.accepted, idle.length === 0);
              assert.strictEqual(res.violations.length, idle.length);
              for (const glob of idle)
                assert.isTrue(
                  Arr.some(
                    res.violations,
                    (v) =>
                      v.code === "empty-math-scope" &&
                      Str.endsWith(`: ${glob}`)(v.message)
                  ),
                  glob
                );
            }),
        });
        assert.strictEqual(vScope._tag, "Passed", JSON.stringify(vScope));

        const vRemoved = yield* exhaustive({
          axes: {
            policy: [
              { requireNonEmptyMatches: false },
              { governedConfigModules: ["./config"] },
              { governedConfigModules: ["../config"] },
            ],
          },
          prop: ({ policy }) =>
            Effect.sync(() => {
              const res = W.evaluateZeroMagicConstantGateJson(
                JSON.stringify({
                  schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
                  policy: { mathPaths: ["src/math/**"], ...policy },
                  files: [],
                })
              );
              assertValidVerdict(res);
              assert.deepStrictEqual(codesOf(res), ["invalid-input"]);
            }),
        });
        assert.strictEqual(vRemoved._tag, "Passed", JSON.stringify(vRemoved));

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

        const { collectDiagnostics } = yield* Effect.promise(
          () => import("./dx.ts")
        );
        const diagsWithMath = collectDiagnostics({
          filename: "src/math/fee.ts",
          source: "export const fee = (a: bigint) => (a * 30n) / 10_000n;\n",
          mathPaths: ["src/math/**"],
        });
        assert.isAbove(diagsWithMath.length, 0);
        assert.isTrue(
          Arr.every(diagsWithMath, (d) => d.code === "PROOFSEAM_MAGIC_CONSTANT")
        );

        const refusalSources = [
          ["src/math/fee.sol", "contract F {}"],
          ["src/math/fee.ts", "export const f = (a => ;"],
        ] as const;
        const vRefusal = yield* exhaustive({
          axes: { entry: refusalSources },
          prop: ({ entry }) =>
            Effect.sync(() => {
              const [filename, source] = entry;
              const found = collectDiagnostics({
                filename,
                source,
                mathPaths: ["src/math/**"],
              });
              const codes = Arr.map(found, (d) => d.code);
              assert.include(codes, "PROOFSEAM_ANALYZER_REFUSAL");
              assert.notInclude(codes, "PROOFSEAM_MAGIC_CONSTANT");
              assert.isTrue(
                Result.isFailure(
                  C.makeBaselineManifest([
                    { file: filename, codes: ["PROOFSEAM_ANALYZER_REFUSAL"] },
                  ])
                )
              );
            }),
        });
        assert.strictEqual(vRefusal._tag, "Passed", JSON.stringify(vRefusal));

        const diagsWithoutMath = collectDiagnostics({
          filename: "src/math/fee.ts",
          source: "export const fee = (a: bigint) => (a * 30n) / 10_000n;\n",
        });
        assert.strictEqual(diagsWithoutMath.length, 0);
      }),
    TIMEOUT
  );

  it.effect(
    "inspects defaults and computed keys in every binding pattern position",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            "export function fee({ rate = 999 }, amount) { return amount * rate; }",
            "export const f = ([rate = 999], a) => a * rate;",
            "export const f = ({ a: { b = 999 } }, x) => x * b;",
            "export const f = ({ a = 999 } = {}, x) => x * a;",
            "export const f = ({ [key(999)]: v }, a) => a * v;",
            "const { [`x${999}`]: v } = o;",
            "const { a: { b = 999 } } = o;",
            "const [...[rate = 999]] = o;",
            "try { g(); } catch ({ rate = 999 }) { g(rate); }",
            "for (const { rate = 999 } of xs) g(rate);",
            "for (const [rate = 999] in xs) g(rate);",
            "for (let { rate = 999 } = o; ; ) g(rate);",
            "let r; for ({ r = 999 } of xs) g(r);",
            "let r; ({ r = 999 } = o);",
            "class A { constructor(private rate = 999) {} }",
            "class A { m({ rate = 999 }) { return rate; } }",
            "class A { [key(999)] = 1; }",
            "class A extends mixin(999) {}",
            "const A = class { [key(999)]() {} };",
            "switch (x) { case 1: { const { r = 999 } = o; g(r); } }",
          ],
          expecting(TS_FILE, "hardcoded-magic-constant")
        ),
        ...Arr.map(
          [
            "export const f = ({ rate = 1 }, a) => a * rate;",
            "export const f = ({ [key(1)]: v }, a) => a * v;",
            "for (const { rate = 0 } of xs) g(rate);",
            "try { g(); } catch ({ rate = 2 }) { g(rate); }",
            "class A { constructor(private rate = 1) {} }",
          ],
          expecting(TS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );

  it.effect(
    "inspects const generic arguments in every Rust type position and refuses unsupported ones",
    () =>
      checkExpectations([
        ...Arr.map(
          [
            "fn f(a: u64) -> u64 { scale::<10000>(a) }",
            "fn f(a: u64) -> u64 { a.scale::<10000>() }",
            "fn f(a: u64) -> u64 { S::<10000>::g(a) }",
            "fn f(a: u64) -> u64 { <S<10000>>::g(a) }",
            "fn f(a: u64) -> u64 { <S<10000> as T>::g(a) }",
            "struct S;\nimpl S { const V: u64 = 1; }\nfn f(a: u64) -> u64 { a * S::<10000>::V }",
            "fn f(a: u64) -> S { S::<10000> { a } }",
            "fn f(a: usize) -> usize { a * size_of::<[u8; 10000]>() }",
            "fn f(a: S<10000>) -> u64 { a.x }",
            "fn f(a: u64) -> S<10000> { g(a) }",
            "fn f<const N: u64 = 10000>(a: u64) -> u64 { a }",
            "fn f(a: u64) where S: T<10000> {}",
            "fn f(a: u64) { let x: S<10000> = g(a); }",
            "fn f(a: u64) { let g = |x: S<10000>| x; }",
            "fn f(a: u64) { let x = a as W<10000>; }",
            "struct Q<const N: u64 = 10000> { x: u64 }",
            "struct Q { x: S<10000> }",
            "struct Q(S<10000>);",
            "enum E { A(S<10000>) }",
            "type A = S<10000>;",
            "impl S<10000> {}",
            "impl T<10000> for S {}",
            "trait T: S<10000> {}",
            "trait T { fn f(a: S<10000>); }",
            "trait T { type X: S<10000>; }",
            "fn f(a: u64) -> u64 { let Some(x) = y else { return a * 10000 }; x }",
          ],
          expecting(RS_FILE, "hardcoded-magic-constant")
        ),
        ...Arr.map(
          [
            "fn f(a: u64) -> u64 { scale::<{ 100 * 100 }>(a) }",
            "fn f(a: u64) -> u64 { scale::<0x10>(a) }",
            "fn f(a: u64) -> u64 { scale::<m!(3)>(a) }",
            "fn f(a: u64) -> u64 { scale::<'x'>(a) }",
            "const FEE: u64 = 2 + 1;\nfn f(a: u64) -> u64 { a }",
          ],
          expecting(RS_FILE, "obfuscated-constant-expression")
        ),
        ...Arr.map(
          [
            "mod c { pub const FEE: u64 = g(); }\nfn f(a: u64) -> u64 { scale::<c::FEE>(a) }",
          ],
          expecting(RS_FILE, "aliased-magic-constant")
        ),
        ...Arr.map(
          ["fn f(a: u64) -> u64 { scale::<-5>(a) }"],
          expecting(RS_FILE, "unparseable-source")
        ),
        ...Arr.map(
          [
            "fn f(a: u64) -> u64 { scale::<2>(a) }",
            "fn f(a: u64) -> u64 { scale::<true, u64, _>(a) }",
            "fn f<const N: usize>(a: u64) -> u64 { g::<N>(a) + g::<{ N }>(a) }",
            "fn f(k: [u8; 32], v: Vec<S<1>>, w: Vec<[u8; 32]>) -> Option<u64> { g(k, v, w) }",
          ],
          expecting(RS_FILE, "accepted")
        ),
      ]),
    TIMEOUT
  );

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

  it.effect(
    "fuzzes randomized TS and Rust arithmetic formulas against a sound reference oracle",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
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
        const checkedLanguages = new Set<string>();
        const completedCells = new Set<string>();
        const completedByMode = new Map<string, number>();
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
                checkedLanguages.add(lang);
                const modeKey = `${lang}:${mode}`;
                completedCells.add(`${modeKey}:${String(expectedPass)}`);
                completedByMode.set(
                  modeKey,
                  (completedByMode.get(modeKey) ?? 0) + 1
                );
                if (expectedPass) sawAccepted += 1;
                else sawRejected += 1;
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
                const skipHexFloat =
                  isFloat &&
                  ((mode !== "governed" && Str.startsWith("0x")(a1)) ||
                    (mode === "fold" && Str.startsWith("0x")(a2)));
                if (!skipHexFloat) {
                  if (mode === "governed") {
                    source = `pub fn f(x: ${ty}, config: &Cfg) -> ${ty} { x ${op} config.k }\n`;
                    expectedPass = true;
                  } else if (mode === "literal") {
                    source = `pub fn f(x: ${ty}) -> ${ty} { x ${op} (${a1}) }\n`;
                    expectedPass = rsTriv(a1);
                  } else if (mode === "fold") {
                    source = `pub fn f(x: ${ty}) -> ${ty} { x ${op} (${a1} ${op} ${a2}) }\n`;
                    expectedPass = false;
                  } else {
                    source = `const K: ${ty} = ${a1};\npub fn f(x: ${ty}) -> ${ty} { x ${op} K }\n`;
                    expectedPass = rsTriv(a1);
                  }
                  const res = runGate([
                    { path: "programs/vault/math/fuzz.rs", source },
                  ]);
                  assertValidVerdict(res);
                  assert.strictEqual(res.accepted, expectedPass, source);
                  checkedLanguages.add(lang);
                  const modeKey = `${lang}:${mode}`;
                  completedCells.add(`${modeKey}:${String(expectedPass)}`);
                  completedByMode.set(
                    modeKey,
                    (completedByMode.get(modeKey) ?? 0) + 1
                  );
                  if (expectedPass) sawAccepted += 1;
                  else sawRejected += 1;
                }
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...checkedLanguages], ["ts", "rust"]);
        assert.sameMembers(
          [...completedCells],
          [
            "ts:governed:true",
            "ts:literal:true",
            "ts:literal:false",
            "ts:fold:false",
            "ts:alias:true",
            "ts:alias:false",
            "rust:governed:true",
            "rust:literal:true",
            "rust:literal:false",
            "rust:fold:false",
            "rust:alias:true",
            "rust:alias:false",
          ]
        );
        for (const modeKey of [
          "ts:governed",
          "ts:literal",
          "ts:fold",
          "ts:alias",
          "rust:governed",
          "rust:literal",
          "rust:fold",
          "rust:alias",
        ])
          assert.isAtLeast(completedByMode.get(modeKey) ?? 0, 15, modeKey);
        assert.isAtLeast(sawAccepted + sawRejected, 280);
        assert.isAbove(sawAccepted, 20);
        assert.isAbove(sawRejected, 100);
      }),
    TIMEOUT
  );

  it.effect(
    "imports without WASM and refuses Rust before either language",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            first: ["rs"] as const,
            second: ["rs", "ts"] as const,
          },
          prop: ({ first, second }) => checkImport([first, second]),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "bounds resolver work per lookup across globs and members",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
        const stepsPer = { glob: 3, member: 1 } as const;
        const sourceOf = (kind: "glob" | "member", count: number) =>
          kind === "glob"
            ? `${lines(count, (k) => `use anchor_lang::m${k}::*;`)}\nfn f(a: u64) -> u64 { a * FEE }`
            : `enum E { A }\nuse E::*;\n${lines(count, (k) => `impl S${k} { fn g() {} }`)}\nfn f(a: u64) -> u64 { a * identity!(fee) }`;
        const perLookup = yield* exhaustive({
          axes: {
            kind: ["glob", "member"] as const,
            count: [7_000, 21_000, 1, 50, 6_000, 11_000] as const,
          },
          prop: ({ kind, count }) =>
            Effect.sync(() => {
              const source = sourceOf(kind, count);
              const res = runGate([{ path: RS_FILE, source }]);
              assertValidVerdict(res);
              assert.strictEqual(
                res.accepted,
                count * stepsPer[kind] <= 20_000,
                `${kind} ${String(count)}`
              );
            }),
        });
        assert.strictEqual(perLookup._tag, "Passed", perLookup._tag);
      }),
    TIMEOUT
  );

  it.effect(
    "refuses names read after the resolver has spent its work for the file",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
        const uses = lines(50_000, (k) => `use crate::m${k}::*;`);
        const afterwards = yield* exhaustive({
          axes: { names: [200, 1] as const, macro: [false, true] as const },
          prop: ({ names, macro }) =>
            Effect.sync(() => {
              const reads = lines(names, (k) => `g(FEE${k});`);
              const read = macro ? "id!(b * ONE)" : "b * ONE";
              const head = `${uses}\nconst ONE: u64 = 1;\nfn f(b: u64) -> u64 { g(${read});\n`;
              const res = runGate([
                { path: RS_FILE, source: `${head}${reads}\n${read} }\n` },
              ]);
              assertValidVerdict(res);
              const refused = (name: string) =>
                Arr.map(
                  Arr.filter(res.violations, (v) => v.expression === name),
                  (v) => (v.span?.start ?? 0) > head.length
                );
              const expected = names === 1 ? [] : [true];
              assert.deepStrictEqual(refused("ONE"), expected);
              assert.deepStrictEqual(refused("b"), expected);
            }),
        });
        assert.strictEqual(
          afterwards._tag,
          "Passed",
          JSON.stringify(afterwards)
        );
      }),
    TIMEOUT
  );

  it.effect(
    "shares parsed ASTs lazily with exact parity and fails closed on origin mismatch",
    () =>
      Effect.gen(function* () {
        const { collectDiagnostics, collectFormulaDiagnostics } =
          yield* Effect.promise(() => import("./dx.ts"));
        const moduleCases = [
          {
            name: "empty",
            source: "export const x = 1;\n",
            staticImports: 0,
            staticExports: 0,
            dynamicImports: 0,
            hasGetter: true,
          },
          {
            name: "static-value-and-type",
            source:
              'import { a } from "./a.ts";\nimport type { T } from "./t.ts";\nexport { b } from "./b.ts";\nexport type { U } from "./u.ts";\nexport * from "./c.ts";\n',
            staticImports: 2,
            staticExports: 3,
            dynamicImports: 0,
            hasGetter: true,
          },
          {
            name: "dynamic-import",
            source:
              'export const load = () => import("./lazy.ts");\nexport const plain = 1;\n',
            staticImports: 0,
            staticExports: 0,
            dynamicImports: 1,
            hasGetter: true,
          },
          {
            name: "syntax-error",
            source: "export const x = (;\n",
            staticImports: 0,
            staticExports: 0,
            dynamicImports: 0,
            hasGetter: false,
          },
        ] as const;
        const modVerdict = yield* exhaustive({
          axes: { item: moduleCases },
          prop: ({ item }) =>
            Effect.sync(() => {
              const parsed = parseJsSync({
                filename: "src/mod.ts",
                source: item.source,
              });
              const desc = Object.getOwnPropertyDescriptor(parsed, "module");
              assert.strictEqual(
                typeof desc?.get === "function",
                item.hasGetter
              );
              const first = parsed.module;
              assert.strictEqual(first, parsed.module);
              assert.strictEqual(
                first.staticImports.length,
                item.staticImports
              );
              assert.strictEqual(
                first.staticExports.length,
                item.staticExports
              );
              assert.strictEqual(
                first.dynamicImports.length,
                item.dynamicImports
              );
            }),
        });
        assert.strictEqual(
          modVerdict._tag,
          "Passed",
          JSON.stringify(modVerdict)
        );

        const mathPaths = ["src/math/**"] as const;
        const policy = C.resolveZeroMagicConstantPolicy({ mathPaths });
        const fixtures = {
          cleanJs: "export const add = (a, b) => a + b;\n",
          nondet: "export const stamp = () => Date.now();\n",
          unsafe: 'export const two = eval("1 + 1");\n',
          magicBig:
            "export const fee = (amount) => (amount * 30n) / 10_000n;\n",
          shebang:
            '#!/usr/bin/env node\n"use strict";\nexport const stamp = () => Date.now();\n',
          jsx: "export const view = () => <div />;\n",
          broken: "export const broken = (;\n",
        } as const;
        const parityVerdict = yield* exhaustive({
          axes: {
            ext: [
              ".ts",
              ".tsx",
              ".mts",
              ".cts",
              ".js",
              ".jsx",
              ".mjs",
              ".cjs",
            ] as const,
            fixture: [
              "cleanJs",
              "nondet",
              "unsafe",
              "magicBig",
              "shebang",
              "jsx",
              "broken",
            ] as const,
            math: [false, true] as const,
          },
          prop: ({ ext, fixture, math }) =>
            Effect.sync(() => {
              const filename = `src/math/sample${ext}`;
              const source = fixtures[fixture];
              const scoped = math ? { mathPaths } : {};
              const parsed = parseJsSync({ filename, source });
              assert.strictEqual(
                parseJsSync({ filename, source, parsed }),
                parsed
              );
              assert.deepStrictEqual(
                collectDiagnostics({ filename, source, parsed, ...scoped }),
                collectDiagnostics({ filename, source, ...scoped })
              );
              if (math) {
                const resolved = resolveJsxFallback({
                  filename,
                  source,
                  parsed,
                });
                assert.deepStrictEqual(
                  collectFormulaDiagnostics({
                    filename,
                    source,
                    parsed: resolved,
                    mathPaths,
                  }),
                  collectFormulaDiagnostics({ filename, source, mathPaths })
                );
                assert.deepStrictEqual(
                  W.analyzeZeroMagicConstantSource({
                    file: filename,
                    source,
                    policy,
                    parsed: resolved,
                  }),
                  W.analyzeZeroMagicConstantSource({
                    file: filename,
                    source,
                    policy,
                  })
                );
              }
            }),
        });
        assert.strictEqual(
          parityVerdict._tag,
          "Passed",
          JSON.stringify(parityVerdict)
        );

        const cleanSource = "export const ok = (x: number) => x;\n";
        const brokenSource = "export const broken = (;\n";
        const filename = "src/math/reuse.ts";
        const cleanParsed = parseJsSync({ filename, source: cleanSource });
        const cloned = { ...cleanParsed };
        const jsxSource =
          'export const view = () => <div data={eval("1 + 1")} />;\n';
        const jsxFallback = parseSourceSync({
          filename: "src/math/view.js",
          source: jsxSource,
        });
        const mismatchVerdict = yield* exhaustive({
          axes: {
            kind: [
              "source",
              "clone",
              "path",
              "mode",
              "jsx-fallback",
              "getter-race",
              "program-swap",
            ] as const,
          },
          prop: ({ kind }) =>
            Effect.sync(() => {
              if (kind === "source" || kind === "clone") {
                const supplied = kind === "source" ? cleanParsed : cloned;
                const diags = collectDiagnostics({
                  filename,
                  source: brokenSource,
                  parsed: supplied,
                  mathPaths,
                });
                assert.deepStrictEqual(
                  diags,
                  collectDiagnostics({
                    filename,
                    source: brokenSource,
                    mathPaths,
                  })
                );
                assert.isTrue(
                  Arr.some(
                    diags,
                    (d) => d.code === "PROOFSEAM_ANALYZER_REFUSAL"
                  )
                );
                assert.deepStrictEqual(
                  W.analyzeZeroMagicConstantSource({
                    file: filename,
                    source: brokenSource,
                    policy,
                    parsed: supplied,
                  }),
                  W.analyzeZeroMagicConstantSource({
                    file: filename,
                    source: brokenSource,
                    policy,
                  })
                );
                return;
              }
              if (kind === "path") {
                assert.notStrictEqual(
                  parseJsSync({
                    filename: "src/math/other.ts",
                    source: cleanSource,
                    parsed: cleanParsed,
                  }),
                  cleanParsed
                );
                return;
              }
              if (kind === "mode") {
                assert.notStrictEqual(
                  parseJsSync({
                    filename: "src/math/reuse.js",
                    source: cleanSource,
                    parsed: cleanParsed,
                  }),
                  cleanParsed
                );
                return;
              }
              if (kind === "getter-race") {
                let reads = 0;
                const racing = {
                  filename,
                  get source() {
                    reads += 1;
                    return reads === 1 ? cleanSource : brokenSource;
                  },
                };
                const parsedRace = parseJsSync(racing);
                assert.strictEqual(reads, 1);
                assert.strictEqual(parsedRace.errors.length, 0);
                const diags = collectDiagnostics({
                  filename,
                  source: brokenSource,
                  parsed: parsedRace,
                  mathPaths,
                });
                assert.deepStrictEqual(
                  diags,
                  collectDiagnostics({
                    filename,
                    source: brokenSource,
                    mathPaths,
                  })
                );
                assert.isTrue(
                  Arr.some(
                    diags,
                    (d) => d.code === "PROOFSEAM_ANALYZER_REFUSAL"
                  )
                );
                return;
              }
              if (kind === "program-swap") {
                const brokenParsed = parseJsSync({
                  filename,
                  source: brokenSource,
                });
                const originalProgram = cleanParsed.program;
                assert.isTrue(Object.isFrozen(cleanParsed));
                assert.isTrue(Object.isFrozen(cleanParsed.errors));
                assert.throws(() => {
                  Object.assign(cleanParsed, {
                    program: brokenParsed.program,
                  });
                });
                assert.strictEqual(cleanParsed.program, originalProgram);
                return;
              }
              assert.strictEqual(jsxFallback.errors.length, 0);
              const strictJs = parseJsSync({
                filename: "src/math/view.js",
                source: jsxSource,
                parsed: jsxFallback,
              });
              assert.notStrictEqual(strictJs, jsxFallback);
              assert.isAbove(strictJs.errors.length, 0);
            }),
        });
        assert.strictEqual(
          mismatchVerdict._tag,
          "Passed",
          JSON.stringify(mismatchVerdict)
        );
      }),
    TIMEOUT
  );
});
