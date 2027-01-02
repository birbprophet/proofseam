import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import type * as C from "../../contract/zero-magic-constant.ts";
import { exhaustive } from "../../exhaustive.fake.ts";
import { assertValidVerdict } from "../zero-magic-harness.fake.ts";
import { it, TIMEOUT, zmcOps } from "./shared.fake.ts";

const { runGate } = zmcOps;

export const registerAdversarialTsTests = () => {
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
};
