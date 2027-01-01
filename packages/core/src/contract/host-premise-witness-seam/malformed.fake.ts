import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  BOOK_INV_THEOREM,
  BURN_FIXTURE,
  CLUSTER_FIXTURE,
  codesOf,
  CORE_INV_THEOREM,
  FEATURE_FIXTURE,
  RENT_FIXTURE,
  SOBER_THEOREM,
  SOLVENT_THEOREM,
  VALID_INPUT,
  VALID_THEOREM,
} from "./fixtures.fake.ts";
import { assertR1ClosureAndExprHardening } from "./r1-closure-expr.fake.ts";
import { assertR1QuotesAndFreshnessHardening } from "./r1-quotes-freshness.fake.ts";
import { assertR1TargetAndLeanHardening } from "./r1-target-lean.fake.ts";

export const registerMalformedAndR1Tests = (): void => {
  it.effect(
    "fails closed on vacuous, duplicate, unknown, prototype-pollution, and malformed inputs",
    () =>
      Effect.sync(() => {
        const emptyThm = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theorems: [],
        });
        assert.isFalse(emptyThm.accepted);
        assert.sameMembers(codesOf(emptyThm), ["empty-theorems"]);

        const emptyFix = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          fixtures: [],
        });
        assert.isFalse(emptyFix.accepted);
        assert.include(codesOf(emptyFix), "empty-fixtures");

        const emptyCat = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theoremCatalog: [],
        });
        assert.isFalse(emptyCat.accepted);
        assert.include(codesOf(emptyCat), "empty-theorem-catalog");

        const dupFix = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          fixtures: [
            RENT_FIXTURE,
            RENT_FIXTURE,
            BURN_FIXTURE,
            CLUSTER_FIXTURE,
            FEATURE_FIXTURE,
          ],
        });
        assert.sameMembers(codesOf(dupFix), [
          "duplicate-fixture",
          "host-constant-unwitnessed",
        ]);

        const dupCat = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theoremCatalog: [
            SOLVENT_THEOREM,
            SOLVENT_THEOREM,
            SOBER_THEOREM,
            BOOK_INV_THEOREM,
            CORE_INV_THEOREM,
          ],
        });
        assert.sameMembers(codesOf(dupCat), ["duplicate-theorem"]);

        const dupThm = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theorems: [VALID_THEOREM, VALID_THEOREM],
        });
        assert.sameMembers(codesOf(dupThm), ["duplicate-theorem"]);

        const firstHp = VALID_THEOREM.hostPremises[0];
        assert.isDefined(firstHp);
        const dupHp = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theorems: [
            {
              ...VALID_THEOREM,
              hostPremises: [
                firstHp,
                firstHp,
                ...VALID_THEOREM.hostPremises.slice(1),
              ],
            },
          ],
        });
        assert.sameMembers(codesOf(dupHp), [
          "duplicate-host-premise",
          "host-constant-unwitnessed",
        ]);

        const firstCp = VALID_THEOREM.completenessPremises[0];
        assert.isDefined(firstCp);
        const dupCp = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theorems: [
            {
              ...VALID_THEOREM,
              completenessPremises: [
                firstCp,
                firstCp,
                ...VALID_THEOREM.completenessPremises.slice(1),
              ],
            },
          ],
        });
        assert.sameMembers(codesOf(dupCp), ["duplicate-completeness-premise"]);

        const rawValid = JSON.stringify(VALID_INPUT);
        const badJsonCases = [
          `{"extra":true,${Str.slice(1)(rawValid)}`,
          `{"__proto__":{"polluted":true},${Str.slice(1)(rawValid)}`,
          `{"constructor":{"x":1},${Str.slice(1)(rawValid)}`,
          `{"prototype":{"x":1},${Str.slice(1)(rawValid)}`,
          `{"seamId":"dup",${Str.slice(1)(rawValid)}`,
          `{"referenceSlot":-0,${Str.slice(1)(rawValid)}`,
          JSON.stringify({
            ...VALID_INPUT,
            fixtures: [
              {
                ...RENT_FIXTURE,
                recordedValue: { kind: "number", value: "-0.0" },
              },
              BURN_FIXTURE,
              CLUSTER_FIXTURE,
              FEATURE_FIXTURE,
            ],
          }),
          JSON.stringify({
            ...VALID_INPUT,
            fixtures: [
              {
                ...RENT_FIXTURE,
                recordedValue: { kind: "number", value: "NaN" },
              },
              BURN_FIXTURE,
              CLUSTER_FIXTURE,
              FEATURE_FIXTURE,
            ],
          }),
          JSON.stringify({
            ...VALID_INPUT,
            fixtures: [
              {
                ...RENT_FIXTURE,
                recordedValue: { kind: "number", value: "1/0" },
              },
              BURN_FIXTURE,
              CLUSTER_FIXTURE,
              FEATURE_FIXTURE,
            ],
          }),
          JSON.stringify({
            ...VALID_INPUT,
            theorems: [{ ...VALID_THEOREM, sourcePath: "../escape.lean" }],
          }),
          JSON.stringify({
            ...VALID_INPUT,
            theorems: [
              {
                ...VALID_THEOREM,
                theorem: Str.repeat(C.MAX_HOST_PREMISE_SYMBOL_LENGTH + 1)("x"),
              },
            ],
          }),
          JSON.stringify({
            ...VALID_INPUT,
            fixtures: Arr.makeBy(C.MAX_HOST_PREMISE_RAW_ITEMS + 1, (i) => ({
              ...RENT_FIXTURE,
              fixtureId: `fx_${String(i)}`,
            })),
          }),
        ];

        for (const raw of badJsonCases) {
          const dec = C.decodeHostPremiseWitnessInputJson(raw);
          assert.isTrue(Result.isFailure(dec), raw);
          const v = C.evaluateHostPremiseWitnessSeamJson(raw);
          assert.isFalse(v.accepted, raw);
          assert.sameMembers(codesOf(v), ["invalid-input"], raw);
          assert.isNull(v.inputDigest, raw);
        }

        const nestedProto =
          '{"schemaVersion":"host-premise-witness-seam/1","seamId":"s","fixtures":[{"__proto__":{"a":1}}],"theoremCatalog":[],"theorems":[]}';
        const nestedRes = C.evaluateHostPremiseWitnessSeamJson(nestedProto);
        assert.isFalse(nestedRes.accepted);
        assert.include(
          nestedRes.violations[0]?.message ?? "",
          "forbidden prototype-pollution key"
        );
        assert.include(nestedRes.violations[0]?.message ?? "", "__proto__");

        const forgedVerdict = S.decodeResult(C.HostPremiseWitnessVerdict)({
          ...C.evaluateHostPremiseWitnessSeam(VALID_INPUT),
          accepted: true,
          violations: [
            {
              code: "empty-theorems",
              theorem: "<input>",
              subject: "theorems",
              message: "forged violation",
            },
          ],
        });
        assert.isTrue(Result.isFailure(forgedVerdict));

        const refused = C.refuseHostPremiseWitness("   ");
        assert.isFalse(refused.accepted);
        assert.sameMembers(codesOf(refused), ["invalid-input"]);
        assert.strictEqual(refused.seamId, "<input>");
        assert.strictEqual(
          refused.violations[0]?.message,
          "Host premise witness input was refused"
        );
      })
  );

  it.effect(
    "enforces R1 soundness hardening for target grammar, Lean declarations, transitive closure, premises, freshness, duplicate sources, and canonical invalid digests",
    () =>
      Effect.sync(() => {
        assertR1TargetAndLeanHardening();
        assertR1ClosureAndExprHardening();
        assertR1QuotesAndFreshnessHardening();
      })
  );
};
