import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  ALIAS_OBLIGATION,
  BATCH_ENTRYPOINT,
  makeValidInput,
  PDA_OBLIGATION,
  refinementOps,
  SETTLE_ENTRYPOINT,
  SETTLE_TRANSITION,
  STATE_OBLIGATION,
  WITHDRAW_ENTRYPOINT,
  WITHDRAW_PDA_DISCHARGE,
  WITHDRAW_TRANSITION,
} from "./fixtures.fake.ts";

const { makePairwiseThreeAccountInput } = refinementOps;

export const registerPairwiseDisjointnessTests = (): void => {
  it.effect(
    "enforces complete structural pairwise disjointness and permutation-invariant digests on conflicting duplicates",
    () =>
      Effect.gen(function* () {
        const pairwiseCases = {
          allThreePairsAccepted: [
            makePairwiseThreeAccountInput([
              ["a", "b"],
              ["c", "a"],
              ["c", "b"],
            ]),
            true,
            [],
          ],
          incompleteTwoOfThreeRejected: [
            makePairwiseThreeAccountInput([
              ["a", "b"],
              ["a", "c"],
            ]),
            false,
            ["precondition-partially-discharged"],
          ],
          omittedPairsRejected: [
            makePairwiseThreeAccountInput(undefined),
            false,
            ["precondition-partially-discharged"],
          ],
          selfPairInDischargeRejected: [
            makePairwiseThreeAccountInput([
              ["a", "a"],
              ["a", "b"],
              ["a", "c"],
              ["b", "c"],
            ]),
            false,
            ["malformed-discharge"],
          ],
          selfPairInObligationRejected: [
            makePairwiseThreeAccountInput(
              [
                ["a", "b"],
                ["a", "c"],
              ],
              [
                ["a", "a"],
                ["a", "b"],
                ["a", "c"],
              ]
            ),
            false,
            ["malformed-obligation"],
          ],
          unknownPairInObligationRejected: [
            makePairwiseThreeAccountInput(
              [
                ["a", "b"],
                ["a", "c"],
              ],
              [
                ["a", "b"],
                ["a", "ghost"],
              ]
            ),
            false,
            ["malformed-obligation", "precondition-partially-discharged"],
          ],
          duplicateUnorderedPairInObligationRejected: [
            makePairwiseThreeAccountInput(
              [
                ["a", "b"],
                ["a", "c"],
              ],
              [
                ["a", "b"],
                ["b", "a"],
                ["a", "c"],
              ]
            ),
            false,
            ["malformed-obligation"],
          ],
          explicitSelectedTwoPairsAccepted: [
            makePairwiseThreeAccountInput(
              [
                ["b", "a"],
                ["c", "a"],
              ],
              [
                ["a", "b"],
                ["a", "c"],
              ]
            ),
            true,
            [],
          ],
          undeclaredVerifiedAccountRejected: [
            makePairwiseThreeAccountInput(
              [
                ["a", "b"],
                ["a", "c"],
                ["b", "c"],
              ],
              undefined,
              ["a", "b", "c", "ghost"]
            ),
            false,
            ["malformed-discharge"],
          ],
        } satisfies Readonly<
          Record<
            string,
            readonly [
              C.RefinementPreconditionInput,
              boolean,
              ReadonlyArray<C.RefinementPreconditionViolationCode>,
            ]
          >
        >;

        const pairwiseNames = [
          "allThreePairsAccepted",
          "incompleteTwoOfThreeRejected",
          "omittedPairsRejected",
          "selfPairInDischargeRejected",
          "selfPairInObligationRejected",
          "unknownPairInObligationRejected",
          "duplicateUnorderedPairInObligationRejected",
          "explicitSelectedTwoPairsAccepted",
          "undeclaredVerifiedAccountRejected",
        ] as const satisfies ReadonlyArray<keyof typeof pairwiseCases>;

        const pairwiseVerdict = yield* exhaustive({
          axes: { name: pairwiseNames },
          prop: ({ name }) =>
            Effect.sync(() => {
              const [input, ok, codes] = pairwiseCases[name];
              const judged = C.evaluateRefinementPreconditionSeam(input);
              assert.strictEqual(judged.accepted, ok, name);
              assert.sameMembers(
                Arr.dedupe(Arr.map(judged.violations, (v) => v.code)),
                [...codes],
                name
              );
              if (name === "incompleteTwoOfThreeRejected") {
                assert.deepStrictEqual(
                  judged.violations[0]?.missingDisjointPairs,
                  [["b", "c"]]
                );
              }
              if (name === "undeclaredVerifiedAccountRejected") {
                assert.strictEqual(judged.totals.dischargedPairs, 0);
              }
            }),
        });
        assert.strictEqual(
          pairwiseVerdict._tag,
          "Passed",
          JSON.stringify(pairwiseVerdict)
        );

        const largeAccounts = Arr.makeBy(
          400,
          (i) => `acc_${Str.padStart(3, "0")(String(i))}`
        );
        const [firstLarge, ...restLarge] = largeAccounts;
        assert.isDefined(firstLarge);
        const largeNonEmpty: readonly [string, ...Array<string>] = [
          firstLarge,
          ...restLarge,
        ];
        const reversedLarge = Arr.reverse(largeAccounts);
        const [firstRev, ...restRev] = reversedLarge;
        assert.isDefined(firstRev);
        const largeReversedNonEmpty: readonly [string, ...Array<string>] = [
          firstRev,
          ...restRev,
        ];
        const makeLargeAliasingInput = (
          accounts: readonly [string, ...Array<string>],
          includeDischarge: boolean
        ): C.RefinementPreconditionInput => ({
          schemaVersion: C.REFINEMENT_PRECONDITION_SCHEMA_VERSION,
          seamId: "large-aliasing-400",
          transitions: [
            {
              transition: "batch_settle",
              theorem: "Protocol.Next.step_batch_settle",
              preconditions: [
                {
                  id: "pairwise_400",
                  kind: "account-aliasing-disjointness",
                  predicate: "pairwise distinct(acc_000..acc_399)",
                  requiredChecks: ["pairwise_distinct"],
                  accounts,
                },
              ],
            },
          ],
          entrypoints: [
            {
              entrypoint: "src/batch_settle.rs#handle_batch_settle",
              transition: "batch_settle",
              target: "solana",
              discharges: includeDischarge
                ? [
                    {
                      obligationId: "pairwise_400",
                      kind: "account-aliasing-disjointness",
                      status: "discharged",
                      unconditional: true,
                      checkedAtEntrypoint: true,
                      dischargedChecks: ["pairwise_distinct"],
                      verifiedAccounts: [...accounts],
                      verifiedDisjointPairs: [],
                    },
                  ]
                : [],
            },
          ],
        });
        const largeVerdict = C.evaluateRefinementPreconditionSeam(
          makeLargeAliasingInput(largeNonEmpty, true)
        );
        const largeReversedVerdict = C.evaluateRefinementPreconditionSeam(
          makeLargeAliasingInput(largeReversedNonEmpty, true)
        );
        assert.isFalse(largeVerdict.accepted);
        assert.isTrue(S.is(C.RefinementPreconditionVerdict)(largeVerdict));
        assert.strictEqual(largeVerdict.totals.dischargedPairs, 0);
        assert.strictEqual(
          largeVerdict.violations[0]?.code,
          "precondition-partially-discharged"
        );
        assert.strictEqual(
          largeVerdict.violations[0]?.missingDisjointPairs?.length,
          C.MAX_MISSING_DISJOINT_PAIRS
        );
        assert.deepStrictEqual(
          largeVerdict.violations[0]?.missingDisjointPairs?.[0],
          ["acc_000", "acc_001"]
        );
        assert.deepStrictEqual(
          largeVerdict.violations[0]?.missingDisjointPairs?.[
            C.MAX_MISSING_DISJOINT_PAIRS - 1
          ],
          [
            "acc_000",
            `acc_${Str.padStart(3, "0")(String(C.MAX_MISSING_DISJOINT_PAIRS))}`,
          ]
        );
        assert.deepStrictEqual(largeVerdict, largeReversedVerdict);
        const largeMissingVerdict = C.evaluateRefinementPreconditionSeam(
          makeLargeAliasingInput(largeNonEmpty, false)
        );
        assert.isFalse(largeMissingVerdict.accepted);
        assert.strictEqual(
          largeMissingVerdict.violations[0]?.code,
          "precondition-missing"
        );
        assert.strictEqual(
          largeMissingVerdict.violations[0]?.missingDisjointPairs?.length,
          C.MAX_MISSING_DISJOINT_PAIRS
        );

        const base = makeValidInput();
        const conflictingDuplicates = {
          dischargeUnconditionalConflict: [
            {
              ...base,
              entrypoints: Arr.map(base.entrypoints, (ep, idx) =>
                idx !== 0
                  ? ep
                  : {
                      ...ep,
                      discharges: [
                        ...ep.discharges,
                        { ...WITHDRAW_PDA_DISCHARGE, unconditional: false },
                      ],
                    }
              ),
            },
            {
              ...base,
              entrypoints: Arr.map(base.entrypoints, (ep, idx) =>
                idx !== 0
                  ? ep
                  : {
                      ...ep,
                      discharges: [
                        { ...WITHDRAW_PDA_DISCHARGE, unconditional: false },
                        ...ep.discharges,
                      ],
                    }
              ),
            },
            ["duplicate-discharge"],
          ],
          dischargePartialConflict: [
            {
              ...base,
              entrypoints: Arr.map(base.entrypoints, (ep, idx) =>
                idx !== 0
                  ? ep
                  : {
                      ...ep,
                      discharges: [
                        ...ep.discharges,
                        { ...WITHDRAW_PDA_DISCHARGE, status: "partial" },
                      ],
                    }
              ),
            },
            {
              ...base,
              entrypoints: Arr.map(base.entrypoints, (ep, idx) =>
                idx !== 0
                  ? ep
                  : {
                      ...ep,
                      discharges: [
                        { ...WITHDRAW_PDA_DISCHARGE, status: "partial" },
                        ...ep.discharges,
                      ],
                    }
              ),
            },
            ["duplicate-discharge"],
          ],
          obligationConflict: [
            {
              ...base,
              transitions: [
                {
                  ...WITHDRAW_TRANSITION,
                  preconditions: [
                    PDA_OBLIGATION,
                    {
                      ...PDA_OBLIGATION,
                      predicate: "alternate predicate",
                      kind: "custom",
                    },
                    ALIAS_OBLIGATION,
                    STATE_OBLIGATION,
                  ],
                },
                SETTLE_TRANSITION,
              ],
            },
            {
              ...base,
              transitions: [
                {
                  ...WITHDRAW_TRANSITION,
                  preconditions: [
                    {
                      ...PDA_OBLIGATION,
                      predicate: "alternate predicate",
                      kind: "custom",
                    },
                    PDA_OBLIGATION,
                    ALIAS_OBLIGATION,
                    STATE_OBLIGATION,
                  ],
                },
                SETTLE_TRANSITION,
              ],
            },
            ["duplicate-obligation"],
          ],
          transitionConflict: [
            {
              ...base,
              transitions: [
                WITHDRAW_TRANSITION,
                {
                  ...WITHDRAW_TRANSITION,
                  theorem: "Protocol.Next.step_withdraw_alt",
                  preconditions: [STATE_OBLIGATION],
                },
                SETTLE_TRANSITION,
              ],
            },
            {
              ...base,
              transitions: [
                {
                  ...WITHDRAW_TRANSITION,
                  theorem: "Protocol.Next.step_withdraw_alt",
                  preconditions: [STATE_OBLIGATION],
                },
                WITHDRAW_TRANSITION,
                SETTLE_TRANSITION,
              ],
            },
            ["duplicate-transition"],
          ],
          entrypointConflict: [
            {
              ...base,
              entrypoints: [
                WITHDRAW_ENTRYPOINT,
                { ...WITHDRAW_ENTRYPOINT, target: "rust", discharges: [] },
                BATCH_ENTRYPOINT,
                SETTLE_ENTRYPOINT,
              ],
            },
            {
              ...base,
              entrypoints: [
                { ...WITHDRAW_ENTRYPOINT, target: "rust", discharges: [] },
                WITHDRAW_ENTRYPOINT,
                BATCH_ENTRYPOINT,
                SETTLE_ENTRYPOINT,
              ],
            },
            ["duplicate-entrypoint"],
          ],
        } satisfies Readonly<
          Record<
            string,
            readonly [
              C.RefinementPreconditionInput,
              C.RefinementPreconditionInput,
              ReadonlyArray<C.RefinementPreconditionViolationCode>,
            ]
          >
        >;

        const conflictNames = [
          "dischargeUnconditionalConflict",
          "dischargePartialConflict",
          "obligationConflict",
          "transitionConflict",
          "entrypointConflict",
        ] as const satisfies ReadonlyArray<keyof typeof conflictingDuplicates>;

        const conflictVerdict = yield* exhaustive({
          axes: { name: conflictNames },
          prop: ({ name }) =>
            Effect.sync(() => {
              const [left, right, expectedCodes] = conflictingDuplicates[name];
              const vLeft = C.evaluateRefinementPreconditionSeam(left);
              const vRight = C.evaluateRefinementPreconditionSeam(right);
              assert.isFalse(vLeft.accepted, name);
              assert.isFalse(vRight.accepted, name);
              assert.strictEqual(vLeft.inputDigest, vRight.inputDigest, name);
              assert.strictEqual(
                vLeft.verdictDigest,
                vRight.verdictDigest,
                name
              );
              assert.deepStrictEqual(vLeft, vRight, name);
              assert.sameMembers(
                Arr.dedupe(Arr.map(vLeft.violations, (v) => v.code)),
                [...expectedCodes],
                name
              );
            }),
        });
        assert.strictEqual(
          conflictVerdict._tag,
          "Passed",
          JSON.stringify(conflictVerdict)
        );
      })
  );
};
