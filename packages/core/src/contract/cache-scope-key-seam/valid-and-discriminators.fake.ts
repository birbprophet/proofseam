import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";

import {
  assertValidVerdict,
  codesOf,
  VALID_ALERT_DEDUP,
  VALID_DIMENSIONS,
  VALID_INPUT,
  VALID_QUOTE_CACHE,
  VALID_SCOPES,
} from "./fixtures.fake.ts";

export const registerValidAndDiscriminators = (): void => {
  it.effect(
    "accepts complete multi-scope cache keys and dedup fingerprints with permutation-invariant digests",
    () =>
      Effect.gen(function* () {
        const base = C.evaluateCacheScopeKeySeam(VALID_INPUT);
        assertValidVerdict(base);
        assert.isTrue(base.accepted, JSON.stringify(base));
        assert.strictEqual(base.totals.dimensions, 5);
        assert.strictEqual(base.totals.scopes, 2);
        assert.strictEqual(base.totals.entries, 2);
        assert.strictEqual(base.totals.cacheKeys, 1);
        assert.strictEqual(base.totals.dedupFingerprints, 1);
        assert.strictEqual(base.totals.checkedSources, 0);
        assert.isNull(base.sourcesDigest);

        const encodings = [
          "delimiter",
          "length-prefixed",
          "canonical-json",
          "hash-framed",
        ] as const;

        const encVerdict = yield* exhaustive({
          axes: { encoding: encodings },
          prop: ({ encoding }) =>
            Effect.sync(() => {
              const entry: C.CacheScopeEntry =
                encoding === "delimiter"
                  ? VALID_QUOTE_CACHE
                  : {
                      id: "quote-cache",
                      kind: "cache-key",
                      scopeId: "quote-cache-scope",
                      encoding,
                      components: VALID_QUOTE_CACHE.components,
                    };
              const v = C.evaluateCacheScopeKeySeam({
                ...VALID_INPUT,
                entries: [entry, VALID_ALERT_DEDUP],
              });
              assertValidVerdict(v);
              assert.isTrue(v.accepted, `${encoding}: ${JSON.stringify(v)}`);
            }),
        });
        assert.strictEqual(
          encVerdict._tag,
          "Passed",
          JSON.stringify(encVerdict)
        );

        const permVerdict = yield* checkTape({
          seed: 0xca5e_0001,
          runs: 60,
          gen: (t) => ({
            revDims: t.int(0, 1) === 1,
            revScopes: t.int(0, 1) === 1,
            revReq: t.int(0, 1) === 1,
            revEntries: t.int(0, 1) === 1,
            revComps: t.int(0, 1) === 1,
            revTrans: t.int(0, 1) === 1,
          }),
          prop: ({
            revDims,
            revScopes,
            revReq,
            revEntries,
            revComps,
            revTrans,
          }) =>
            Effect.sync(() => {
              const dims = revDims
                ? Arr.reverse(VALID_DIMENSIONS)
                : VALID_DIMENSIONS;
              const scopes = Arr.map(
                revScopes ? Arr.reverse(VALID_SCOPES) : VALID_SCOPES,
                (s) => {
                  const reversed = Arr.reverse(s.requiredDimensions);
                  return {
                    ...s,
                    requiredDimensions:
                      revReq && Arr.isReadonlyArrayNonEmpty(reversed)
                        ? reversed
                        : s.requiredDimensions,
                  };
                }
              );
              const entries = Arr.map(
                revEntries
                  ? Arr.reverse([VALID_QUOTE_CACHE, VALID_ALERT_DEDUP])
                  : [VALID_QUOTE_CACHE, VALID_ALERT_DEDUP],
                (e) => ({
                  ...e,
                  components: revComps
                    ? Arr.reverse(e.components)
                    : e.components,
                  ...(e.stateTransitions === undefined
                    ? {}
                    : {
                        stateTransitions: revTrans
                          ? Arr.reverse(e.stateTransitions)
                          : e.stateTransitions,
                      }),
                })
              );
              const permuted = C.evaluateCacheScopeKeySeam({
                ...VALID_INPUT,
                dimensions: dims,
                scopes,
                entries,
              });
              assertValidVerdict(permuted);
              assert.isTrue(permuted.accepted);
              assert.strictEqual(permuted.inputDigest, base.inputDigest);
              assert.strictEqual(permuted.verdictDigest, base.verdictDigest);
              assert.deepStrictEqual(
                permuted.checkedDimensions,
                base.checkedDimensions
              );
              assert.deepStrictEqual(
                permuted.checkedScopes,
                base.checkedScopes
              );
              assert.deepStrictEqual(
                permuted.checkedEntries,
                base.checkedEntries
              );
            }),
        });
        assert.strictEqual(
          permVerdict._tag,
          "Passed",
          JSON.stringify(permVerdict)
        );

        const roundtrip = C.evaluateCacheScopeKeySeamJson(
          JSON.stringify(VALID_INPUT)
        );
        assertValidVerdict(roundtrip);
        assert.strictEqual(roundtrip.verdictDigest, base.verdictDigest);

        assert.isFalse(
          S.is(C.CacheScopeKeyVerdict)({
            ...base,
            accepted: false,
          })
        );
      })
  );

  it.effect(
    "rejects omitted, hardcoded, shadowed, and template-dropped discriminators across network, program, and pool",
    () =>
      Effect.gen(function* () {
        const omitAxis = ["network", "program", "pool"] as const;
        const omitVerdict = yield* exhaustive({
          axes: { missing: omitAxis },
          prop: ({ missing }) =>
            Effect.sync(() => {
              const kept = Arr.filter(
                VALID_QUOTE_CACHE.components,
                (c) => c.dimension !== missing
              );
              const tpl = `quote:${Arr.join(
                Arr.map(kept, (c) => `\${${c.name}}`),
                ":"
              )}`;
              const v = C.evaluateCacheScopeKeySeam({
                ...VALID_INPUT,
                entries: [
                  { ...VALID_QUOTE_CACHE, template: tpl, components: kept },
                  VALID_ALERT_DEDUP,
                ],
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "missing-discriminator");
              assert.isTrue(
                Arr.some(
                  v.violations,
                  (f) =>
                    f.code === "missing-discriminator" &&
                    f.dimension === missing
                )
              );
            }),
        });
        assert.strictEqual(
          omitVerdict._tag,
          "Passed",
          JSON.stringify(omitVerdict)
        );

        const hardcoded = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [
            {
              ...VALID_QUOTE_CACHE,
              components: [
                {
                  name: "network",
                  dimension: "network",
                  binding: "constant",
                  constantValue: "mainnet-beta",
                },
                { name: "program", dimension: "program", binding: "dynamic" },
                { name: "pool", dimension: "pool", binding: "dynamic" },
              ],
            },
            VALID_ALERT_DEDUP,
          ],
        });
        assertValidVerdict(hardcoded);
        assert.isFalse(hardcoded.accepted);
        assert.include(codesOf(hardcoded), "hardcoded-discriminator");

        const shadowedDim = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [
            {
              ...VALID_QUOTE_CACHE,
              template: "quote:${net_a}:${net_b}:${program}:${pool}",
              components: [
                { name: "net_a", dimension: "network", binding: "dynamic" },
                { name: "net_b", dimension: "network", binding: "dynamic" },
                { name: "program", dimension: "program", binding: "dynamic" },
                { name: "pool", dimension: "pool", binding: "dynamic" },
              ],
            },
            VALID_ALERT_DEDUP,
          ],
        });
        assertValidVerdict(shadowedDim);
        assert.isFalse(shadowedDim.accepted);
        assert.include(codesOf(shadowedDim), "shadowed-discriminator");

        const dupCompName = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [
            {
              ...VALID_QUOTE_CACHE,
              components: [
                ...VALID_QUOTE_CACHE.components,
                { name: "pool", dimension: "pool", binding: "dynamic" },
              ],
            },
            VALID_ALERT_DEDUP,
          ],
        });
        assertValidVerdict(dupCompName);
        assert.isFalse(dupCompName.accepted);
        assert.include(codesOf(dupCompName), "shadowed-discriminator");

        const dupTemplatePlaceholder = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [
            {
              ...VALID_QUOTE_CACHE,
              template: "quote:${network}:${network}:${program}:${pool}",
            },
            VALID_ALERT_DEDUP,
          ],
        });
        assertValidVerdict(dupTemplatePlaceholder);
        assert.isFalse(dupTemplatePlaceholder.accepted);
        assert.include(
          codesOf(dupTemplatePlaceholder),
          "shadowed-discriminator"
        );

        const droppedFromTemplate = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [
            {
              ...VALID_QUOTE_CACHE,
              template: "quote:${network}:${pool}",
            },
            VALID_ALERT_DEDUP,
          ],
        });
        assertValidVerdict(droppedFromTemplate);
        assert.isFalse(droppedFromTemplate.accepted);
        assert.isTrue(
          Arr.some(
            droppedFromTemplate.violations,
            (f) =>
              f.code === "missing-discriminator" && f.dimension === "program"
          )
        );

        const droppedOptionalFromTemplate = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [
            {
              ...VALID_QUOTE_CACHE,
              template: "quote:${network}:${program}:${pool}",
              components: [
                ...VALID_QUOTE_CACHE.components,
                { name: "extra", binding: "dynamic" },
              ],
            },
            VALID_ALERT_DEDUP,
          ],
        });
        assertValidVerdict(droppedOptionalFromTemplate);
        assert.isFalse(droppedOptionalFromTemplate.accepted);
        assert.include(
          codesOf(droppedOptionalFromTemplate),
          "ambiguous-template"
        );
      })
  );
};
