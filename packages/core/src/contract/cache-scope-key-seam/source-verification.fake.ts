import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import {
  assertValidVerdict,
  codesOf,
  VALID_ALERT_DEDUP,
  VALID_INPUT,
  VALID_QUOTE_CACHE,
} from "./fixtures.fake.ts";

export const registerSourceVerification = (): void => {
  it.effect(
    "verifies source builders, discriminator identifiers, and forbidden literals outside comments and strings",
    () =>
      Effect.sync(() => {
        const withSource: C.CacheScopeKeyInput = {
          ...VALID_INPUT,
          entries: [
            {
              ...VALID_QUOTE_CACHE,
              source: {
                path: "src/cache.ts",
                target: "ts",
                builderSymbol: "buildQuoteKey",
                requiredSymbols: ["quotePrefix", "buildQuoteKey"],
                forbiddenLiterals: ["mainnet-beta", "devnet-static"],
              },
            },
            {
              ...VALID_ALERT_DEDUP,
              source: {
                path: "src/alert.rs",
                target: "rust",
                builderSymbol: "dedup_key",
              },
            },
          ],
        };

        const withSourceReversed: C.CacheScopeKeyInput = {
          ...VALID_INPUT,
          entries: [
            {
              ...VALID_QUOTE_CACHE,
              source: {
                path: "src/cache.ts",
                target: "ts",
                builderSymbol: "buildQuoteKey",
                requiredSymbols: ["buildQuoteKey", "quotePrefix"],
                forbiddenLiterals: ["devnet-static", "mainnet-beta"],
              },
            },
            {
              ...VALID_ALERT_DEDUP,
              source: {
                path: "src/alert.rs",
                target: "rust",
                builderSymbol: "dedup_key",
              },
            },
          ],
        };

        const validTs =
          "export const buildQuoteKey = (network: string, program: string, pool: string) => `${quotePrefix}:${network}:${program}:${pool}`;\n// mainnet-beta comment ok\n";
        const validRs =
          'pub fn dedup_key(network: &str, program: &str, severity: &str, sign: &str) -> String { format!("{}:{}:{}:{}", network, program, severity, sign) }\n';

        const paths = C.cacheScopeKeySourcePaths(withSource);
        assert.deepStrictEqual(paths, ["src/alert.rs", "src/cache.ts"]);

        const okA = C.evaluateCacheScopeKeySeamWithSources({
          input: withSource,
          sources: [
            { path: "src/cache.ts", content: validTs },
            { path: "src/alert.rs", content: validRs },
          ],
        });
        const okB = C.evaluateCacheScopeKeySeamWithSources({
          input: withSourceReversed,
          sources: [
            { path: "src/alert.rs", content: validRs },
            { path: "src/cache.ts", content: validTs },
          ],
        });
        assertValidVerdict(okA);
        assert.isTrue(okA.accepted, JSON.stringify(okA));
        assert.strictEqual(okA.totals.checkedSources, 2);
        assert.strictEqual(okA.inputDigest, okB.inputDigest);
        assert.strictEqual(okA.sourcesDigest, okB.sourcesDigest);
        assert.strictEqual(okA.verdictDigest, okB.verdictDigest);

        const commentOnly = C.evaluateCacheScopeKeySeamWithSources({
          input: withSource,
          sources: [
            {
              path: "src/cache.ts",
              content:
                "export const buildQuoteKey = (network: string, program: string) => `${quotePrefix}:${network}:${program}`;\n// pool\nconst x = 'pool';\n",
            },
            { path: "src/alert.rs", content: validRs },
          ],
        });
        assertValidVerdict(commentOnly);
        assert.isFalse(commentOnly.accepted);
        assert.isTrue(
          Arr.some(
            commentOnly.violations,
            (f) =>
              f.code === "source-missing-discriminator" &&
              f.dimension === "pool"
          )
        );

        const missingBuilder = C.evaluateCacheScopeKeySeamWithSources({
          input: withSource,
          sources: [
            {
              path: "src/cache.ts",
              content:
                "export const other = (network: string, program: string, pool: string) => `${quotePrefix}:${network}:${program}:${pool}`;\n",
            },
            { path: "src/alert.rs", content: validRs },
          ],
        });
        assertValidVerdict(missingBuilder);
        assert.isFalse(missingBuilder.accepted);
        assert.include(codesOf(missingBuilder), "unwired-builder-symbol");

        const hardcodedLit = C.evaluateCacheScopeKeySeamWithSources({
          input: withSource,
          sources: [
            {
              path: "src/cache.ts",
              content:
                "export const buildQuoteKey = (network: string, program: string, pool: string) => `${quotePrefix}:mainnet-beta:${network}:${program}:${pool}`;\n",
            },
            { path: "src/alert.rs", content: validRs },
          ],
        });
        assertValidVerdict(hardcodedLit);
        assert.isFalse(hardcodedLit.accepted);
        assert.include(codesOf(hardcodedLit), "source-hardcoded-discriminator");

        const templateRejectedSources = [
          "export const buildQuoteKey = (network: string, program: string, pool: string) => `https://mainnet-beta/${quotePrefix}:${network}:${program}:${pool}`;\n",
          "export const buildQuoteKey = (network: string, program: string, pool: string) => `\\`https://mainnet-beta/${quotePrefix}:${network}:${program}:${pool}\\``;\n",
          "export const buildQuoteKey = (network: string, program: string, pool: string) => `${quotePrefix}:${network}:${program}:${pool}\\${ /* mainnet-beta */ }`;\n",
          "export const buildQuoteKey = (network: string, program: string, pool: string) => `${/* ok */ `https://mainnet-beta/${quotePrefix}:${network}:${program}:${pool}`}`;\n",
          'export const buildQuoteKey = (network: string, program: string, pool: string) => `${{ k: "}" }.k}https://mainnet-beta/${quotePrefix}:${network}:${program}:${pool}`;\n',
          'export const buildQuoteKey = (network: string, program: string, pool: string) => `${network.replace(/https:\\/\\//, "")}:${quotePrefix}:${program}:${pool}:mainnet-beta`;\n',
        ];
        for (const content of templateRejectedSources) {
          const res = C.evaluateCacheScopeKeySeamWithSources({
            input: withSource,
            sources: [
              { path: "src/cache.ts", content },
              { path: "src/alert.rs", content: validRs },
            ],
          });
          assertValidVerdict(res);
          assert.isFalse(res.accepted, content);
          assert.include(
            codesOf(res),
            "source-hardcoded-discriminator",
            content
          );
        }

        const templateAcceptedSources = [
          "export const buildQuoteKey = (network: string, program: string, pool: string) => `${quotePrefix}:${/* mainnet-beta */ network}:${program}:${pool}`;\n",
          "export const buildQuoteKey = (network: string, program: string, pool: string) => `${quotePrefix}:${\n// mainnet-beta\nnetwork}:${program}:${pool}`;\n",
          "export const buildQuoteKey = (network: string, program: string, pool: string) => `${/* mainnet-beta */ `${quotePrefix}:${network}:${program}:${pool}`}`;\n",
          "export const buildQuoteKey = (network: string, program: string, pool: string) => `${quotePrefix}:${network}:${program}:${pool}\\\\`; // mainnet-beta\n",
          'export const buildQuoteKey = (network: string, program: string, pool: string) => `${quotePrefix}:${network}:${program}:${pool}\\\\${ /* mainnet-beta */ "" }`;\n',
        ];
        for (const content of templateAcceptedSources) {
          const res = C.evaluateCacheScopeKeySeamWithSources({
            input: withSource,
            sources: [
              { path: "src/cache.ts", content },
              { path: "src/alert.rs", content: validRs },
            ],
          });
          assertValidVerdict(res);
          assert.isTrue(res.accepted, `${content} => ${JSON.stringify(res)}`);
        }

        const missingSource = C.evaluateCacheScopeKeySeamWithSources({
          input: withSource,
          sources: [
            { path: "src/cache.ts", content: null },
            { path: "src/alert.rs", content: validRs },
          ],
        });
        assertValidVerdict(missingSource);
        assert.isFalse(missingSource.accepted);
        assert.include(codesOf(missingSource), "unresolved-source");

        const unicodeAdj = C.evaluateCacheScopeKeySeamWithSources({
          input: withSource,
          sources: [
            {
              path: "src/cache.ts",
              content:
                "export const buildQuoteKey = (network: string, program: string) => `${quotePrefix}:${network}:${program}:${pool\\u0041}`;\n",
            },
            { path: "src/alert.rs", content: validRs },
          ],
        });
        assertValidVerdict(unicodeAdj);
        assert.isFalse(unicodeAdj.accepted);
        assert.include(codesOf(unicodeAdj), "source-missing-discriminator");

        const dupSources = C.evaluateCacheScopeKeySeamWithSources({
          input: withSource,
          sources: [
            { path: "src/cache.ts", content: validTs },
            { path: "src/cache.ts", content: validTs },
          ],
        });
        assertValidVerdict(dupSources);
        assert.isFalse(dupSources.accepted);
        assert.include(codesOf(dupSources), "invalid-input");

        const oversizedSource = C.evaluateCacheScopeKeySeamWithSources({
          input: withSource,
          sources: [
            {
              path: "src/cache.ts",
              content: Str.repeat(C.MAX_CACHE_SCOPE_SOURCE_CHARS + 1)("a"),
            },
          ],
        });
        assertValidVerdict(oversizedSource);
        assert.isFalse(oversizedSource.accepted);
        assert.include(codesOf(oversizedSource), "invalid-input");

        const loneSurrogate = "\ud800";
        const d1 = C.computeCacheScopeKeySourcesDigest([
          { path: "src/cache.ts", content: loneSurrogate },
        ]);
        const d2 = C.computeCacheScopeKeySourcesDigest([
          { path: "src/cache.ts", content: "\ud801" },
        ]);
        assert.notStrictEqual(d1, d2);

        const wasmOk = C.evaluateCacheScopeKeySeamWithSources({
          input: {
            ...VALID_INPUT,
            dimensions: [{ name: "network", role: "scope" }],
            scopes: [{ id: "ws", requiredDimensions: ["network"] }],
            entries: [
              {
                id: "wk",
                kind: "cache-key",
                scopeId: "ws",
                encoding: "canonical-json",
                components: [
                  {
                    name: "network",
                    dimension: "network",
                    binding: "dynamic",
                    sourceSymbol: "$network",
                  },
                ],
                source: {
                  path: "src/k.wat",
                  target: "wasm",
                  builderSymbol: "$build_key",
                },
              },
            ],
          },
          sources: [
            {
              path: "src/k.wat",
              content: ";; network\n(func $build_key (param $network i32))\n",
            },
          ],
        });
        assertValidVerdict(wasmOk);
        assert.isTrue(wasmOk.accepted);

        const rustNestedComment = C.evaluateCacheScopeKeySeamWithSources({
          input: withSource,
          sources: [
            { path: "src/cache.ts", content: validTs },
            {
              path: "src/alert.rs",
              content:
                'pub fn dedup_key(network: &str, program: &str, severity: &str) { /* outer /* inner */ sign */ let _ = r#"sign"#; }\n',
            },
          ],
        });
        assertValidVerdict(rustNestedComment);
        assert.isFalse(rustNestedComment.accepted);
        assert.include(
          codesOf(rustNestedComment),
          "source-missing-discriminator"
        );
      })
  );
};
