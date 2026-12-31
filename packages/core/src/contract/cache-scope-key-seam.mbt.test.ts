import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const VALID_DIMENSIONS: ReadonlyArray<C.CacheScopeDimension> = [
  { name: "network", role: "scope" },
  { name: "program", role: "scope" },
  { name: "pool", role: "entity" },
  { name: "severity", role: "severity" },
  { name: "sign", role: "sign" },
];

const VALID_SCOPES: ReadonlyArray<C.CacheScopeProfile> = [
  {
    id: "quote-cache-scope",
    requiredDimensions: ["network", "program", "pool"],
  },
  {
    id: "alert-dedup-scope",
    requiredDimensions: ["network", "program"],
  },
];

const VALID_QUOTE_CACHE: C.CacheScopeEntry = {
  id: "quote-cache",
  kind: "cache-key",
  scopeId: "quote-cache-scope",
  encoding: "delimiter",
  delimiter: ":",
  template: "quote:${network}:${program}:${pool}",
  components: [
    { name: "network", dimension: "network", binding: "dynamic" },
    { name: "program", dimension: "program", binding: "dynamic" },
    { name: "pool", dimension: "pool", binding: "dynamic" },
  ],
};

const VALID_ALERT_DEDUP: C.CacheScopeEntry = {
  id: "balance-alert",
  kind: "dedup-fingerprint",
  scopeId: "alert-dedup-scope",
  encoding: "delimiter",
  delimiter: "|",
  template: "alert|${network}|${program}|${severity}|${sign}",
  components: [
    { name: "network", dimension: "network", binding: "dynamic" },
    { name: "program", dimension: "program", binding: "dynamic" },
    { name: "severity", dimension: "severity", binding: "dynamic" },
    { name: "sign", dimension: "sign", binding: "dynamic" },
  ],
  stateTransitions: [
    { state: "surplus_state", severity: "surplus", sign: "positive" },
    { state: "deficit_state", severity: "deficit", sign: "negative" },
    { state: "warn_drift", severity: "warn", sign: "negative" },
    { state: "critical_breach", severity: "critical", sign: "negative" },
  ],
};

const VALID_INPUT: C.CacheScopeKeyInput = {
  schemaVersion: C.CACHE_SCOPE_KEY_SCHEMA_VERSION,
  seamId: "multi-scope-worker",
  dimensions: VALID_DIMENSIONS,
  scopes: VALID_SCOPES,
  entries: [VALID_QUOTE_CACHE, VALID_ALERT_DEDUP],
};

const codesOf = (v: C.CacheScopeKeyVerdict): ReadonlyArray<string> =>
  Arr.map(v.violations, (f) => f.code);

const assertValidVerdict = (v: C.CacheScopeKeyVerdict): void => {
  assert.isTrue(S.is(C.CacheScopeKeyVerdict)(v), JSON.stringify(v));
  assert.strictEqual(v.accepted, v.violations.length === 0);
};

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
      assert.strictEqual(encVerdict._tag, "Passed", JSON.stringify(encVerdict));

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
                components: revComps ? Arr.reverse(e.components) : e.components,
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
            assert.deepStrictEqual(permuted.checkedScopes, base.checkedScopes);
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
                  f.code === "missing-discriminator" && f.dimension === missing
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
      assert.include(codesOf(dupTemplatePlaceholder), "shadowed-discriminator");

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
          (f) => f.code === "missing-discriminator" && f.dimension === "program"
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

it.effect(
  "enforces severity and sign separation on alert dedup fingerprints to prevent surplus masking deficit",
  () =>
    Effect.sync(() => {
      const constantFp = C.evaluateCacheScopeKeySeam({
        schemaVersion: C.CACHE_SCOPE_KEY_SCHEMA_VERSION,
        seamId: "const-dedup",
        dimensions: [
          { name: "severity", role: "severity" },
          { name: "sign", role: "sign" },
        ],
        scopes: [{ id: "alert-s", requiredDimensions: ["severity"] }],
        entries: [
          {
            id: "bal-alert",
            kind: "dedup-fingerprint",
            scopeId: "alert-s",
            encoding: "delimiter",
            delimiter: ":",
            template: "balance-alert",
            components: [
              {
                name: "severity",
                dimension: "severity",
                binding: "constant",
                constantValue: "info",
              },
            ],
            stateTransitions: [
              { state: "surplus", severity: "surplus", sign: "positive" },
              { state: "deficit", severity: "deficit", sign: "negative" },
            ],
          },
        ],
      });
      assertValidVerdict(constantFp);
      assert.isFalse(constantFp.accepted);
      assert.include(codesOf(constantFp), "hardcoded-discriminator");
      assert.include(codesOf(constantFp), "constant-dedup-fingerprint");

      const blindSeverity = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          VALID_QUOTE_CACHE,
          {
            id: "balance-alert",
            kind: "dedup-fingerprint",
            scopeId: "alert-dedup-scope",
            encoding: "delimiter",
            delimiter: "|",
            template: "alert|${network}|${program}",
            components: [
              { name: "network", dimension: "network", binding: "dynamic" },
              { name: "program", dimension: "program", binding: "dynamic" },
            ],
            stateTransitions: [
              { state: "ok_info", severity: "info" },
              { state: "crit_breach", severity: "critical" },
            ],
          },
        ],
      });
      assertValidVerdict(blindSeverity);
      assert.isFalse(blindSeverity.accepted);
      assert.include(codesOf(blindSeverity), "severity-blind-fingerprint");

      const blindSurplusDeficit = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          VALID_QUOTE_CACHE,
          {
            id: "balance-alert",
            kind: "dedup-fingerprint",
            scopeId: "alert-dedup-scope",
            encoding: "delimiter",
            delimiter: "|",
            template: "alert|${network}|${program}",
            components: [
              { name: "network", dimension: "network", binding: "dynamic" },
              { name: "program", dimension: "program", binding: "dynamic" },
            ],
            stateTransitions: [
              { state: "surplus_bal", severity: "surplus" },
              { state: "deficit_bal", severity: "deficit" },
            ],
          },
        ],
      });
      assertValidVerdict(blindSurplusDeficit);
      assert.isFalse(blindSurplusDeficit.accepted);
      assert.include(
        codesOf(blindSurplusDeficit),
        "severity-blind-fingerprint"
      );

      const signSeparatedSurplusDeficit = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          VALID_QUOTE_CACHE,
          {
            id: "balance-alert",
            kind: "dedup-fingerprint",
            scopeId: "alert-dedup-scope",
            encoding: "delimiter",
            delimiter: "|",
            template: "alert|${network}|${program}|${sign}",
            components: [
              { name: "network", dimension: "network", binding: "dynamic" },
              { name: "program", dimension: "program", binding: "dynamic" },
              { name: "sign", dimension: "sign", binding: "dynamic" },
            ],
            stateTransitions: [
              { state: "surplus_bal", severity: "surplus", sign: "positive" },
              { state: "deficit_bal", severity: "deficit", sign: "negative" },
            ],
          },
        ],
      });
      assertValidVerdict(signSeparatedSurplusDeficit);
      assert.isTrue(signSeparatedSurplusDeficit.accepted);

      const signSeparatedPosNeg = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          VALID_QUOTE_CACHE,
          {
            id: "balance-alert",
            kind: "dedup-fingerprint",
            scopeId: "alert-dedup-scope",
            encoding: "delimiter",
            delimiter: "|",
            template: "alert|${network}|${program}|${sign}",
            components: [
              { name: "network", dimension: "network", binding: "dynamic" },
              { name: "program", dimension: "program", binding: "dynamic" },
              { name: "sign", dimension: "sign", binding: "dynamic" },
            ],
            stateTransitions: [
              { state: "pos_bal", severity: "positive", sign: "positive" },
              { state: "neg_bal", severity: "negative", sign: "negative" },
            ],
          },
        ],
      });
      assertValidVerdict(signSeparatedPosNeg);
      assert.isTrue(signSeparatedPosNeg.accepted);

      const severitySeparatedNoSign = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          VALID_QUOTE_CACHE,
          {
            id: "balance-alert",
            kind: "dedup-fingerprint",
            scopeId: "alert-dedup-scope",
            encoding: "delimiter",
            delimiter: "|",
            template: "alert|${network}|${program}|${severity}",
            components: [
              { name: "network", dimension: "network", binding: "dynamic" },
              { name: "program", dimension: "program", binding: "dynamic" },
              { name: "severity", dimension: "severity", binding: "dynamic" },
            ],
            stateTransitions: [
              { state: "surplus_bal", severity: "surplus" },
              { state: "deficit_bal", severity: "deficit" },
            ],
          },
        ],
      });
      assertValidVerdict(severitySeparatedNoSign);
      assert.isTrue(severitySeparatedNoSign.accepted);

      const sameSignOppositeSeverity = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          VALID_QUOTE_CACHE,
          {
            id: "balance-alert",
            kind: "dedup-fingerprint",
            scopeId: "alert-dedup-scope",
            encoding: "delimiter",
            delimiter: "|",
            template: "alert|${network}|${program}|${sign}",
            components: [
              { name: "network", dimension: "network", binding: "dynamic" },
              { name: "program", dimension: "program", binding: "dynamic" },
              { name: "sign", dimension: "sign", binding: "dynamic" },
            ],
            stateTransitions: [
              { state: "a", severity: "surplus", sign: "positive" },
              { state: "b", severity: "deficit", sign: "positive" },
            ],
          },
        ],
      });
      assertValidVerdict(sameSignOppositeSeverity);
      assert.isFalse(sameSignOppositeSeverity.accepted);
      assert.include(
        codesOf(sameSignOppositeSeverity),
        "severity-blind-fingerprint"
      );
      assert.include(codesOf(sameSignOppositeSeverity), "malformed-entry");

      const signOnlyMissingBothSigns = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          VALID_QUOTE_CACHE,
          {
            id: "balance-alert",
            kind: "dedup-fingerprint",
            scopeId: "alert-dedup-scope",
            encoding: "delimiter",
            delimiter: "|",
            template: "alert|${network}|${program}|${sign}",
            components: [
              { name: "network", dimension: "network", binding: "dynamic" },
              { name: "program", dimension: "program", binding: "dynamic" },
              { name: "sign", dimension: "sign", binding: "dynamic" },
            ],
            stateTransitions: [
              { state: "surplus_bal", severity: "surplus" },
              { state: "deficit_bal", severity: "deficit" },
            ],
          },
        ],
      });
      assertValidVerdict(signOnlyMissingBothSigns);
      assert.isFalse(signOnlyMissingBothSigns.accepted);
      assert.include(
        codesOf(signOnlyMissingBothSigns),
        "severity-blind-fingerprint"
      );

      const signOnlyPartialMissingSign = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          VALID_QUOTE_CACHE,
          {
            id: "balance-alert",
            kind: "dedup-fingerprint",
            scopeId: "alert-dedup-scope",
            encoding: "delimiter",
            delimiter: "|",
            template: "alert|${network}|${program}|${sign}",
            components: [
              { name: "network", dimension: "network", binding: "dynamic" },
              { name: "program", dimension: "program", binding: "dynamic" },
              { name: "sign", dimension: "sign", binding: "dynamic" },
            ],
            stateTransitions: [
              { state: "surplus_bal", severity: "surplus", sign: "positive" },
              { state: "deficit_bal", severity: "deficit" },
            ],
          },
        ],
      });
      assertValidVerdict(signOnlyPartialMissingSign);
      assert.isFalse(signOnlyPartialMissingSign.accepted);
      assert.include(
        codesOf(signOnlyPartialMissingSign),
        "severity-blind-fingerprint"
      );

      const signOnlyThirdMissingSign = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          VALID_QUOTE_CACHE,
          {
            id: "balance-alert",
            kind: "dedup-fingerprint",
            scopeId: "alert-dedup-scope",
            encoding: "delimiter",
            delimiter: "|",
            template: "alert|${network}|${program}|${sign}",
            components: [
              { name: "network", dimension: "network", binding: "dynamic" },
              { name: "program", dimension: "program", binding: "dynamic" },
              { name: "sign", dimension: "sign", binding: "dynamic" },
            ],
            stateTransitions: [
              { state: "surplus_bal", severity: "surplus", sign: "positive" },
              { state: "deficit_neg", severity: "deficit", sign: "negative" },
              { state: "deficit_unproven", severity: "deficit" },
            ],
          },
        ],
      });
      assertValidVerdict(signOnlyThirdMissingSign);
      assert.isFalse(signOnlyThirdMissingSign.accepted);
      assert.include(
        codesOf(signOnlyThirdMissingSign),
        "severity-blind-fingerprint"
      );

      const contradictoryWithSeverity = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          VALID_QUOTE_CACHE,
          {
            id: "balance-alert",
            kind: "dedup-fingerprint",
            scopeId: "alert-dedup-scope",
            encoding: "delimiter",
            delimiter: "|",
            template: "alert|${network}|${program}|${severity}",
            components: [
              { name: "network", dimension: "network", binding: "dynamic" },
              { name: "program", dimension: "program", binding: "dynamic" },
              { name: "severity", dimension: "severity", binding: "dynamic" },
            ],
            stateTransitions: [
              { state: "a", severity: "surplus", sign: "positive" },
              { state: "b", severity: "deficit", sign: "positive" },
            ],
          },
        ],
      });
      assertValidVerdict(contradictoryWithSeverity);
      assert.isFalse(contradictoryWithSeverity.accepted);
      assert.include(codesOf(contradictoryWithSeverity), "malformed-entry");

      const contradictoryCases = [
        {
          state: "s_neg",
          severity: "surplus" as const,
          sign: "negative" as const,
        },
        {
          state: "d_pos",
          severity: "deficit" as const,
          sign: "positive" as const,
        },
        {
          state: "p_neg",
          severity: "positive" as const,
          sign: "negative" as const,
        },
        {
          state: "n_pos",
          severity: "negative" as const,
          sign: "positive" as const,
        },
        {
          state: "z_pos",
          severity: "zero" as const,
          sign: "positive" as const,
        },
      ];
      for (const badT of contradictoryCases) {
        const res = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [
            VALID_QUOTE_CACHE,
            {
              ...VALID_ALERT_DEDUP,
              stateTransitions: [badT],
            },
          ],
        });
        assertValidVerdict(res);
        assert.isFalse(res.accepted, badT.state);
        assert.include(codesOf(res), "malformed-entry", badT.state);
      }

      const signBlindSameSeverity = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          VALID_QUOTE_CACHE,
          {
            id: "balance-alert",
            kind: "dedup-fingerprint",
            scopeId: "alert-dedup-scope",
            encoding: "delimiter",
            delimiter: "|",
            template: "alert|${network}|${program}|${severity}",
            components: [
              { name: "network", dimension: "network", binding: "dynamic" },
              { name: "program", dimension: "program", binding: "dynamic" },
              { name: "severity", dimension: "severity", binding: "dynamic" },
            ],
            stateTransitions: [
              { state: "pos_warn", severity: "warn", sign: "positive" },
              { state: "neg_warn", severity: "warn", sign: "negative" },
            ],
          },
        ],
      });
      assertValidVerdict(signBlindSameSeverity);
      assert.isFalse(signBlindSameSeverity.accepted);
      assert.include(codesOf(signBlindSameSeverity), "sign-blind-fingerprint");

      const mixedSignPresence = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          VALID_QUOTE_CACHE,
          {
            id: "balance-alert",
            kind: "dedup-fingerprint",
            scopeId: "alert-dedup-scope",
            encoding: "delimiter",
            delimiter: "|",
            template: "alert|${network}|${program}|${severity}",
            components: [
              { name: "network", dimension: "network", binding: "dynamic" },
              { name: "program", dimension: "program", binding: "dynamic" },
              { name: "severity", dimension: "severity", binding: "dynamic" },
            ],
            stateTransitions: [
              { state: "pos_warn", severity: "warn", sign: "positive" },
              { state: "unknown_warn", severity: "warn" },
            ],
          },
        ],
      });
      assertValidVerdict(mixedSignPresence);
      assert.isFalse(mixedSignPresence.accepted);
      assert.include(codesOf(mixedSignPresence), "sign-blind-fingerprint");

      const emptyTrans = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          VALID_QUOTE_CACHE,
          { ...VALID_ALERT_DEDUP, stateTransitions: [] },
        ],
      });
      assertValidVerdict(emptyTrans);
      assert.isFalse(emptyTrans.accepted);
      assert.include(codesOf(emptyTrans), "malformed-entry");

      const dupTrans = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          VALID_QUOTE_CACHE,
          {
            ...VALID_ALERT_DEDUP,
            stateTransitions: [
              { state: "deficit_state", severity: "deficit", sign: "negative" },
              { state: "deficit_state", severity: "surplus", sign: "positive" },
            ],
          },
        ],
      });
      assertValidVerdict(dupTrans);
      assert.isFalse(dupTrans.accepted);
      assert.include(codesOf(dupTrans), "duplicate-transition");
    })
);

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
            f.code === "source-missing-discriminator" && f.dimension === "pool"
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
        assert.include(codesOf(res), "source-hardcoded-discriminator", content);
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
        dimensions: [...VALID_DIMENSIONS, { name: "network", role: "scope" }],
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
              { name: "network", dimension: "missing_dim", binding: "dynamic" },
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

it.effect(
  "produces permutation-invariant diagnostics and verdict digests for schema-invalid manifests and exports public barrel API",
  () =>
    Effect.gen(function* () {
      assert.strictEqual(
        C.CACHE_SCOPE_KEY_SCHEMA_VERSION,
        "cache-scope-key-seam/1"
      );
      assert.isFunction(C.decodeCacheScopeKeyInput);
      assert.isFunction(C.decodeCacheScopeKeyInputJson);
      assert.isFunction(C.evaluateCacheScopeKeySeam);
      assert.isFunction(C.evaluateCacheScopeKeySeamJson);
      assert.isFunction(C.evaluateCacheScopeKeySeamWithSources);
      assert.isFunction(C.computeCacheScopeKeyInputDigest);
      assert.isFunction(C.computeCacheScopeKeySourcesDigest);
      assert.isFunction(C.cacheScopeKeySourcePaths);
      assert.isFunction(C.refuseCacheScopeKey);

      const entryA = {
        id: "entry-a",
        kind: "cache-key",
        scopeId: "quote-cache-scope",
        encoding: "canonical-json",
        components: [
          { name: "network", dimension: "network", binding: "dynamic" },
        ],
      };
      const entryBadEnc = {
        ...entryA,
        id: "entry-b",
        encoding: "oops",
      };
      const entryBadKind = {
        ...entryA,
        id: "entry-c",
        kind: "not-a-kind",
      };
      const entryBadComp = {
        ...entryA,
        id: "entry-d",
        components: [
          { name: "network", dimension: "network", binding: "dynamic" },
          { name: "program", dimension: "program", binding: "oops" },
        ],
      };

      const makeComps = (n: number) =>
        Arr.makeBy(n, (idx) => ({
          name: `c${String(idx)}`,
          binding: "dynamic" as const,
        }));
      const makeTrans = (n: number) =>
        Arr.makeBy(n, (idx) => ({
          state: `s${String(idx)}`,
          severity: "surplus" as const,
        }));

      const overCompsA = {
        ...entryA,
        id: "over-a",
        components: makeComps(C.MAX_CACHE_SCOPE_COMPONENTS + 1),
      };
      const overCompsB = {
        ...entryA,
        id: "over-b",
        components: makeComps(C.MAX_CACHE_SCOPE_COMPONENTS + 1),
      };
      const overTransA = {
        ...entryA,
        id: "trans-a",
        stateTransitions: makeTrans(C.MAX_CACHE_SCOPE_TRANSITIONS + 1),
      };

      const badEncAB = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [entryA, entryBadEnc],
      });
      const badEncBA = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [entryBadEnc, entryA],
      });
      assertValidVerdict(badEncAB);
      assertValidVerdict(badEncBA);
      assert.isFalse(badEncAB.accepted);
      assert.include(
        badEncAB.violations[0]?.message ?? "",
        "entries[*].encoding"
      );
      assert.notInclude(badEncAB.violations[0]?.message ?? "", "entries[0]");
      assert.notInclude(badEncAB.violations[0]?.message ?? "", "entries[1]");
      assert.deepStrictEqual(badEncAB.violations, badEncBA.violations);
      assert.strictEqual(badEncAB.verdictDigest, badEncBA.verdictDigest);

      const overAB = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [overCompsA, overCompsB],
      });
      const overBA = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [overCompsB, overCompsA],
      });
      assertValidVerdict(overAB);
      assertValidVerdict(overBA);
      assert.isFalse(overAB.accepted);
      assert.include(
        overAB.violations[0]?.message ?? "",
        "entry over-a exceeds"
      );
      assert.include(
        overAB.violations[0]?.message ?? "",
        "entry over-b exceeds"
      );
      assert.deepStrictEqual(overAB.violations, overBA.violations);
      assert.strictEqual(overAB.verdictDigest, overBA.verdictDigest);

      const scenarios = [
        "bad-encoding",
        "two-65-components",
        "mixed-encoding-and-kind",
        "nested-bad-component",
        "mixed-components-and-transitions",
      ] as const;

      const scenarioPairs = {
        "bad-encoding": [entryA, entryBadEnc],
        "two-65-components": [overCompsA, overCompsB],
        "mixed-encoding-and-kind": [entryBadEnc, entryBadKind],
        "nested-bad-component": [entryA, entryBadComp],
        "mixed-components-and-transitions": [overCompsA, overTransA],
      } as const;

      const invVerdict = yield* exhaustive({
        axes: { scenario: scenarios },
        prop: ({ scenario }) =>
          Effect.sync(() => {
            const pair = scenarioPairs[scenario];
            const forward = C.evaluateCacheScopeKeySeam({
              ...VALID_INPUT,
              entries: [pair[0], pair[1]],
            });
            const reverse = C.evaluateCacheScopeKeySeam({
              ...VALID_INPUT,
              entries: [pair[1], pair[0]],
            });
            assertValidVerdict(forward);
            assertValidVerdict(reverse);
            assert.isFalse(forward.accepted, scenario);
            assert.include(codesOf(forward), "invalid-input", scenario);
            assert.deepStrictEqual(
              forward.violations,
              reverse.violations,
              scenario
            );
            assert.strictEqual(
              forward.verdictDigest,
              reverse.verdictDigest,
              scenario
            );
          }),
      });
      assert.strictEqual(invVerdict._tag, "Passed", JSON.stringify(invVerdict));

      const tapeVerdict = yield* checkTape({
        seed: 0xca5e_0571,
        runs: 40,
        gen: (t) => ({
          rev: t.int(0, 1) === 1,
          pick: t.int(0, 2),
        }),
        prop: ({ rev, pick }) =>
          Effect.sync(() => {
            const itemSets = [
              [entryA, entryBadEnc, entryBadKind],
              [overCompsA, overCompsB, overTransA],
              [entryA, entryBadComp, entryBadEnc],
            ] as const;
            const items = itemSets[pick] ?? itemSets[0];
            const ordered = rev ? Arr.reverse(items) : items;
            const baseline = C.evaluateCacheScopeKeySeam({
              ...VALID_INPUT,
              entries: items,
            });
            const actual = C.evaluateCacheScopeKeySeam({
              ...VALID_INPUT,
              entries: ordered,
            });
            assertValidVerdict(actual);
            assert.isFalse(actual.accepted);
            assert.deepStrictEqual(actual.violations, baseline.violations);
            assert.strictEqual(actual.verdictDigest, baseline.verdictDigest);
          }),
      });
      assert.strictEqual(
        tapeVerdict._tag,
        "Passed",
        JSON.stringify(tapeVerdict)
      );

      const dupBad = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [
          { ...entryBadEnc, id: "b1" },
          { ...entryBadEnc, id: "b2" },
        ],
      });
      assertValidVerdict(dupBad);
      assert.deepStrictEqual(dupBad.violations, badEncAB.violations);
      assert.strictEqual(dupBad.verdictDigest, badEncAB.verdictDigest);

      const entryCtor = { ...entryA, id: "ctor-entry", constructor: 0 };
      const entryProto = { ...entryA, id: "proto-entry", prototype: 0 };
      const ctorThenProto = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [entryCtor, entryProto],
      });
      const protoThenCtor = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [entryProto, entryCtor],
      });
      assertValidVerdict(ctorThenProto);
      assertValidVerdict(protoThenCtor);
      assert.isFalse(ctorThenProto.accepted);
      assert.include(codesOf(ctorThenProto), "invalid-input");
      assert.include(
        ctorThenProto.violations[0]?.message ?? "",
        "constructor, prototype"
      );
      assert.deepStrictEqual(
        ctorThenProto.violations,
        protoThenCtor.violations
      );
      assert.strictEqual(
        ctorThenProto.verdictDigest,
        protoThenCtor.verdictDigest
      );

      const nestedAB = {
        ...entryA,
        constructor: { prototype: 0 },
      };
      const nestedBA = {
        ...entryA,
        prototype: { constructor: 0 },
      };
      const nestedResAB = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [nestedAB],
      });
      const nestedResBA = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [nestedBA],
      });
      assertValidVerdict(nestedResAB);
      assertValidVerdict(nestedResBA);
      assert.deepStrictEqual(nestedResAB.violations, nestedResBA.violations);
      assert.strictEqual(nestedResAB.verdictDigest, nestedResBA.verdictDigest);

      const withAllThree = (order: ReadonlyArray<string>) => {
        const entries = Arr.map(order, (k, idx) => {
          const obj = {
            ...entryA,
            id: `e-${String(idx)}`,
          };
          Object.defineProperty(obj, k, { value: 0, enumerable: false });
          return obj;
        });
        return C.evaluateCacheScopeKeySeam({ ...VALID_INPUT, entries });
      };
      const permOrders = [
        ["__proto__", "constructor", "prototype"],
        ["__proto__", "prototype", "constructor"],
        ["constructor", "__proto__", "prototype"],
        ["constructor", "prototype", "__proto__"],
        ["prototype", "__proto__", "constructor"],
        ["prototype", "constructor", "__proto__"],
      ] as const;
      const baseAllThree = withAllThree(permOrders[0]);
      assertValidVerdict(baseAllThree);
      assert.isFalse(baseAllThree.accepted);
      assert.include(
        baseAllThree.violations[0]?.message ?? "",
        "__proto__, constructor, prototype"
      );
      for (const order of permOrders) {
        const actual = withAllThree(order);
        assertValidVerdict(actual);
        assert.deepStrictEqual(actual.violations, baseAllThree.violations);
        assert.strictEqual(actual.verdictDigest, baseAllThree.verdictDigest);
      }

      const singleCtor = C.evaluateCacheScopeKeySeam({
        ...VALID_INPUT,
        entries: [entryCtor],
      });
      assertValidVerdict(singleCtor);
      assert.isFalse(singleCtor.accepted);
      assert.include(
        singleCtor.violations[0]?.message ?? "",
        "Forbidden prototype-pollution key: constructor"
      );
    })
);
