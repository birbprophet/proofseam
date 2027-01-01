import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";

import {
  assertValidVerdict,
  codesOf,
  VALID_ALERT_DEDUP,
  VALID_INPUT,
  VALID_QUOTE_CACHE,
} from "./fixtures.fake.ts";

export const registerDedupSeveritySign = (): void => {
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
        assert.include(
          codesOf(signBlindSameSeverity),
          "sign-blind-fingerprint"
        );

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
                {
                  state: "deficit_state",
                  severity: "deficit",
                  sign: "negative",
                },
                {
                  state: "deficit_state",
                  severity: "surplus",
                  sign: "positive",
                },
              ],
            },
          ],
        });
        assertValidVerdict(dupTrans);
        assert.isFalse(dupTrans.accepted);
        assert.include(codesOf(dupTrans), "duplicate-transition");
      })
  );
};
