import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";

import {
  BURN_FIXTURE,
  CLUSTER_FIXTURE,
  codesOf,
  RENT_FIXTURE,
  VALID_INPUT,
  VALID_THEOREM,
} from "./fixtures.fake.ts";

export const assertR1QuotesAndFreshnessHardening = (): void => {
  const a = () => {
    const b = () => {
      const c = () => {
        const quoteCases = [
          [
            "doubleSpaceStringRejected",
            "a b",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a b" },
            },
            'runtime.cluster == "a  b"',
            false,
          ],
          [
            "adjacentQuotedLiteralsRejected",
            'a" "b',
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: 'a" "b' },
            },
            'runtime.cluster == "a" "b"',
            false,
          ],
          [
            "singleSpaceStringAccepted",
            "a b",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a b" },
            },
            'runtime.cluster == "a b"',
            true,
          ],
          [
            "escapedQuotesStringAccepted",
            'a" "b',
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: 'a" "b' },
            },
            'runtime.cluster == "a\\" \\"b"',
            true,
          ],
          [
            "parenWrappedDoubleSpaceRejected",
            "a b",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a b" },
            },
            'runtime.cluster == ("a  b")',
            false,
          ],
          [
            "escapedTabStringAccepted",
            "a\tb",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a\tb" },
            },
            'runtime.cluster == "a\\tb"',
            true,
          ],
          [
            "invalidEscapeRejected",
            "a\\z",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a\\z" },
            },
            'runtime.cluster == "a\\z"',
            false,
          ],
          [
            "oneOfDoubleSpaceRejected",
            "a b",
            {
              kind: "one-of" as const,
              values: [
                { kind: "string" as const, value: "a b" },
                { kind: "string" as const, value: "c" },
              ],
            },
            'runtime.cluster in {"a  b", "c"}',
            false,
          ],
          [
            "oneOfAdjacentQuotedRejected",
            'a" "b',
            {
              kind: "one-of" as const,
              values: [
                { kind: "string" as const, value: 'a" "b' },
                { kind: "string" as const, value: "c" },
              ],
            },
            'runtime.cluster in {"a" "b", "c"}',
            false,
          ],
          [
            "quotedParensAccepted",
            "a) (b",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a) (b" },
            },
            'runtime.cluster == ("a) (b")',
            true,
          ],
          [
            "outerParensWithQuotedStringAccepted",
            "a b",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a b" },
            },
            '(runtime.cluster == "a b")',
            true,
          ],
          [
            "escapedBackslashBeforeCloseAccepted",
            "a\\",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a\\" },
            },
            'runtime.cluster == "a\\\\"',
            true,
          ],
        ] as const;

        for (const [
          label,
          recorded,
          constraint,
          assumedExpression,
          ok,
        ] of quoteCases) {
          const res = C.evaluateHostPremiseWitnessSeam({
            ...VALID_INPUT,
            fixtures: [
              ...VALID_INPUT.fixtures,
              {
                ...CLUSTER_FIXTURE,
                fixtureId: "fx_quote_case",
                recordedValue: { kind: "string", value: recorded },
              },
            ],
            theorems: [
              {
                theorem: VALID_THEOREM.theorem,
                hostPremises: [
                  {
                    premiseId: "p_quote",
                    parameter: "runtime.cluster",
                    constraint,
                    assumedExpression,
                    witnessFixtureId: "fx_quote_case",
                  },
                ],
                completenessPremises: VALID_THEOREM.completenessPremises,
                ...(VALID_THEOREM.target === undefined
                  ? {}
                  : { target: VALID_THEOREM.target }),
              },
            ],
          });
          assert.strictEqual(res.accepted, ok, label);
          if (!ok)
            assert.sameMembers(codesOf(res), ["malformed-constraint"], label);
        }

        const { referenceSlot: _omitRef, ...noRefGlobal } = VALID_INPUT;
        const missingRefGlobal = C.evaluateHostPremiseWitnessSeam(noRefGlobal);
        assert.isFalse(missingRefGlobal.accepted);
        assert.sameMembers(codesOf(missingRefGlobal), ["host-fixture-stale"]);

        const {
          referenceSlot: _omitRef2,
          maxFixtureAgeSlots: _omitGlobal,
          ...noRefPerFixture
        } = VALID_INPUT;
        const missingRefPerFixture =
          C.evaluateHostPremiseWitnessSeam(noRefPerFixture);
        assert.isFalse(missingRefPerFixture.accepted);
        assert.sameMembers(codesOf(missingRefPerFixture), [
          "host-fixture-stale",
        ]);

        const badA = { ...RENT_FIXTURE, snapshotHash: "not-a-hash" };
        const badB = { ...BURN_FIXTURE, slotOrBlock: -1 };
        const inv1 = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          fixtures: [badA, badB],
        });
        const inv2 = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          fixtures: [badB, badA],
        });
        assert.isFalse(inv1.accepted);
        assert.sameMembers(codesOf(inv1), ["invalid-input"]);
        assert.strictEqual(inv1.verdictDigest, inv2.verdictDigest);
        assert.include(inv1.violations[0]?.message ?? "", "[*]");

        const rawBad1 =
          '{"schemaVersion":"host-premise-witness-seam/1","seamId":"s","fixtures":[{"__proto__":{"a":1}},{"slotOrBlock":-0}],"theoremCatalog":[],"theorems":[]}';
        const rawBad2 =
          '{"schemaVersion":"host-premise-witness-seam/1","seamId":"s","fixtures":[{"slotOrBlock":-0},{"__proto__":{"a":1}}],"theoremCatalog":[],"theorems":[]}';
        const g1 = C.evaluateHostPremiseWitnessSeamJson(rawBad1);
        const g2 = C.evaluateHostPremiseWitnessSeamJson(rawBad2);
        assert.isFalse(g1.accepted);
        assert.strictEqual(g1.verdictDigest, g2.verdictDigest);
      };
      c();
    };
    b();
  };
  a();
};
