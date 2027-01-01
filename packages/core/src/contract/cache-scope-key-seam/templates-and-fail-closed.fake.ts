import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  assertValidVerdict,
  codesOf,
  VALID_ALERT_DEDUP,
  VALID_DIMENSIONS,
  VALID_INPUT,
  VALID_QUOTE_CACHE,
  VALID_SCOPES,
} from "./fixtures.fake.ts";

export const registerTemplatesAndDelimiters = (): void => {
  it.effect(
    "rejects raw concatenation, delimiter collisions, and ambiguous key templates",
    () =>
      Effect.gen(function* () {
        const cases = [
          "raw-concat",
          "missing-delimiter",
          "delimiter-mismatch",
          "adjacent-placeholders",
          "constant-contains-delimiter",
          "unclosed-brace",
          "stray-brace",
          "empty-placeholder",
          "unknown-placeholder",
        ] as const;

        const verdict = yield* exhaustive({
          axes: { fault: cases },
          prop: ({ fault }) =>
            Effect.sync(() => {
              let entry: C.CacheScopeEntry = VALID_QUOTE_CACHE;
              let expected: C.CacheScopeKeyViolationCode =
                "delimiter-collision-hazard";
              switch (fault) {
                case "raw-concat":
                  entry = {
                    id: "quote-cache",
                    kind: "cache-key",
                    scopeId: "quote-cache-scope",
                    encoding: "raw-concat",
                    components: VALID_QUOTE_CACHE.components,
                  };
                  expected = "delimiter-collision-hazard";
                  break;
                case "missing-delimiter":
                  entry = {
                    id: "quote-cache",
                    kind: "cache-key",
                    scopeId: "quote-cache-scope",
                    encoding: "delimiter",
                    components: VALID_QUOTE_CACHE.components,
                  };
                  expected = "missing-delimiter";
                  break;
                case "delimiter-mismatch":
                  entry = {
                    ...VALID_QUOTE_CACHE,
                    delimiter: ":",
                    template: "quote-${network}-${program}-${pool}",
                  };
                  expected = "delimiter-collision-hazard";
                  break;
                case "adjacent-placeholders":
                  entry = {
                    ...VALID_QUOTE_CACHE,
                    encoding: "hash-framed",
                    template: "quote:${network}${program}:${pool}",
                  };
                  expected = "delimiter-collision-hazard";
                  break;
                case "constant-contains-delimiter":
                  entry = {
                    ...VALID_QUOTE_CACHE,
                    delimiter: ":",
                    template: "quote:${prefix}:${network}:${program}:${pool}",
                    components: [
                      {
                        name: "prefix",
                        binding: "constant",
                        constantValue: "v1:prod",
                      },
                      ...VALID_QUOTE_CACHE.components,
                    ],
                  };
                  expected = "delimiter-collision-hazard";
                  break;
                case "unclosed-brace":
                  entry = {
                    ...VALID_QUOTE_CACHE,
                    template: "quote:${network",
                  };
                  expected = "ambiguous-template";
                  break;
                case "stray-brace":
                  entry = {
                    ...VALID_QUOTE_CACHE,
                    template: "quote:${network}}:${program}:${pool}",
                  };
                  expected = "ambiguous-template";
                  break;
                case "empty-placeholder":
                  entry = {
                    ...VALID_QUOTE_CACHE,
                    template: "quote:${}:${network}:${program}:${pool}",
                  };
                  expected = "ambiguous-template";
                  break;
                case "unknown-placeholder":
                  entry = {
                    ...VALID_QUOTE_CACHE,
                    template: "quote:${network}:${program}:${pool}:${tenant}",
                  };
                  expected = "ambiguous-template";
                  break;
              }
              const v = C.evaluateCacheScopeKeySeam({
                ...VALID_INPUT,
                entries: [entry, VALID_ALERT_DEDUP],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted, fault);
              assert.include(
                codesOf(v),
                expected,
                `${fault}: ${JSON.stringify(v)}`
              );
              if (fault === "unclosed-brace") {
                assert.isTrue(
                  Arr.some(v.violations, (f) =>
                    Str.includes("unclosed placeholder")(f.message)
                  ),
                  JSON.stringify(v)
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const singleCompDelim = C.evaluateCacheScopeKeySeam({
          schemaVersion: C.CACHE_SCOPE_KEY_SCHEMA_VERSION,
          seamId: "single-scope",
          dimensions: [{ name: "network", role: "scope" }],
          scopes: [{ id: "s1", requiredDimensions: ["network"] }],
          entries: [
            {
              id: "single-key",
              kind: "cache-key",
              scopeId: "s1",
              encoding: "delimiter",
              delimiter: ":",
              template: "k:${network}",
              components: [
                { name: "network", dimension: "network", binding: "dynamic" },
              ],
            },
          ],
        });
        assertValidVerdict(singleCompDelim);
        assert.isTrue(singleCompDelim.accepted);

        const multiGapDelim = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [
            {
              ...VALID_QUOTE_CACHE,
              delimiter: ":",
              template: "quote::${network}::${program}::${pool}",
            },
            VALID_ALERT_DEDUP,
          ],
        });
        assertValidVerdict(multiGapDelim);
        assert.isTrue(multiGapDelim.accepted);
      })
  );
};

export const registerFailClosedInputs = (): void => {
  it.effect(
    "fails closed on vacuous, duplicate, unknown, malformed, excess, and prototype-pollution inputs",
    () =>
      Effect.sync(() => {
        const badJsonCases = [
          '{"schemaVersion":"cache-scope-key-seam/1","seamId":"x","dimensions":[],"scopes":[],"entries":[],"extra":1}',
          '{"schemaVersion":"cache-scope-key-seam/1","seamId":"x","dimensions":[],"scopes":[],"entries":[],"__proto__":{"p":1}}',
          '{"schemaVersion":"cache-scope-key-seam/1","seamId":"x","dimensions":[],"scopes":[],"entries":[],"constructor":{"p":1}}',
          '{"schemaVersion":"cache-scope-key-seam/1","seamId":"x","dimensions":[],"scopes":[],"entries":[],"prototype":{"p":1}}',
          '{"schemaVersion":"cache-scope-key-seam/1","seamId":"x","seamId":"y","dimensions":[],"scopes":[],"entries":[]}',
          '{"schemaVersion":"cache-scope-key-seam/1","seamId":"x","\\u0073eamId":"y","dimensions":[],"scopes":[],"entries":[]}',
          '{"schemaVersion":"cache-scope-key-seam/1","seamId":"x","dimensions":[],"scopes":[],"entries":[],"n":1e309}',
          '{"schemaVersion":"cache-scope-key-seam/1","seamId":"x","dimensions":[],"scopes":[],"entries":[],"n":-0}',
        ];
        for (const raw of badJsonCases) {
          const dec = C.decodeCacheScopeKeyInputJson(raw);
          assert.isTrue(Result.isFailure(dec), raw);
          const v = C.evaluateCacheScopeKeySeamJson(raw);
          assertValidVerdict(v);
          assert.isFalse(v.accepted, raw);
          assert.include(codesOf(v), "invalid-input", raw);
        }

        const pollutedObj = {
          ...VALID_INPUT,
        };
        Object.defineProperty(pollutedObj, "__proto__", {
          value: { polluted: true },
          enumerable: false,
        });
        const pollutedVerdict = C.evaluateCacheScopeKeySeam(pollutedObj);
        assertValidVerdict(pollutedVerdict);
        assert.isFalse(pollutedVerdict.accepted);
        assert.include(codesOf(pollutedVerdict), "invalid-input");

        const vacuous = C.evaluateCacheScopeKeySeam({
          schemaVersion: C.CACHE_SCOPE_KEY_SCHEMA_VERSION,
          seamId: "vacuous",
          dimensions: [],
          scopes: [],
          entries: [],
        });
        assertValidVerdict(vacuous);
        assert.isFalse(vacuous.accepted);
        assert.include(codesOf(vacuous), "empty-dimensions");
        assert.include(codesOf(vacuous), "empty-scopes");
        assert.include(codesOf(vacuous), "empty-entries");

        const dupIds = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          dimensions: [
            ...VALID_DIMENSIONS,
            { name: "network", role: "scope" },
          ],
          scopes: [
            ...VALID_SCOPES,
            { id: "quote-cache-scope", requiredDimensions: ["network"] },
            {
              id: "dup-req-scope",
              requiredDimensions: ["network", "network"],
            },
          ],
          entries: [VALID_QUOTE_CACHE, VALID_QUOTE_CACHE, VALID_ALERT_DEDUP],
        });
        assertValidVerdict(dupIds);
        assert.isFalse(dupIds.accepted);
        assert.include(codesOf(dupIds), "duplicate-dimension");
        assert.include(codesOf(dupIds), "duplicate-scope");
        assert.include(codesOf(dupIds), "duplicate-entry");

        const unknownRefs = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          scopes: [
            ...VALID_SCOPES,
            { id: "bad-scope", requiredDimensions: ["ghost_dim"] },
          ],
          entries: [
            { ...VALID_QUOTE_CACHE, id: "bad-s", scopeId: "missing-scope" },
            {
              ...VALID_QUOTE_CACHE,
              components: [
                {
                  name: "network",
                  dimension: "missing_dim",
                  binding: "dynamic",
                },
                { name: "program", dimension: "program", binding: "dynamic" },
                { name: "pool", dimension: "pool", binding: "dynamic" },
              ],
            },
          ],
        });
        assertValidVerdict(unknownRefs);
        assert.isFalse(unknownRefs.accepted);
        assert.include(codesOf(unknownRefs), "unknown-scope");
        assert.include(codesOf(unknownRefs), "unknown-dimension");

        const badComps = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [
            {
              ...VALID_QUOTE_CACHE,
              components: [
                { name: "network", dimension: "network", binding: "constant" },
                {
                  name: "program",
                  dimension: "program",
                  binding: "dynamic",
                  constantValue: "x",
                },
                { name: "pool", dimension: "pool", binding: "dynamic" },
              ],
            },
            {
              id: "empty-cache",
              kind: "cache-key",
              scopeId: "quote-cache-scope",
              encoding: "canonical-json",
              components: [],
            },
          ],
        });
        assertValidVerdict(badComps);
        assert.isFalse(badComps.accepted);
        assert.include(codesOf(badComps), "malformed-entry");
        assert.include(codesOf(badComps), "hardcoded-discriminator");

        const badPath = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [
            {
              ...VALID_QUOTE_CACHE,
              source: { path: "../escape.ts", target: "ts" },
            },
            VALID_ALERT_DEDUP,
          ],
        });
        assertValidVerdict(badPath);
        assert.isFalse(badPath.accepted);
        assert.include(codesOf(badPath), "invalid-input");

        const badRefusal = C.refuseCacheScopeKey("   ");
        assertValidVerdict(badRefusal);
        assert.isFalse(badRefusal.accepted);
        assert.strictEqual(badRefusal.seamId, "<input>");
        assert.strictEqual(
          badRefusal.violations[0]?.message,
          "Cache scope key input was refused"
        );

        const overLen = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          dimensions: [
            {
              name: Str.repeat(C.MAX_CACHE_SCOPE_SYMBOL_LENGTH + 1)("a"),
              role: "scope",
            },
          ],
        });
        assertValidVerdict(overLen);
        assert.isFalse(overLen.accepted);
        assert.include(codesOf(overLen), "invalid-input");
      })
  );
};
