import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  ALIAS_OBLIGATION,
  BATCH_ENTRYPOINT,
  EPOCH_OBLIGATION,
  makeValidInput,
  PDA_OBLIGATION,
  refinementOps,
  SETTLE_ENTRYPOINT,
  SETTLE_TRANSITION,
  SIGNER_OBLIGATION,
  STATE_OBLIGATION,
  WITHDRAW_ENTRYPOINT,
  WITHDRAW_TRANSITION,
} from "./fixtures.fake.ts";

const { withFirstDischarge } = refinementOps;

export const registerVacuousAndMalformedTests = (): void => {
  it.effect(
    "fails closed on vacuous, duplicate, unmatched, aliasing, and malformed inputs",
    () =>
      Effect.gen(function* () {
        const base = makeValidInput();
        const rawValid = JSON.stringify(base);
        const oversizedSymbol = Str.repeat(100_000)("x");
        const cases = {
          emptyTransitions: [
            { ...base, transitions: [] },
            false,
            ["empty-transitions", "unmatched-runtime-transition"],
          ],
          emptyEntrypoints: [
            { ...base, entrypoints: [] },
            false,
            ["empty-entrypoints", "unhandled-formal-transition"],
          ],
          bothEmpty: [
            { ...base, transitions: [], entrypoints: [] },
            false,
            ["empty-transitions", "empty-entrypoints"],
          ],
          duplicateTransition: [
            {
              ...base,
              transitions: [...base.transitions, WITHDRAW_TRANSITION],
            },
            false,
            ["duplicate-transition"],
          ],
          duplicateObligation: [
            {
              ...base,
              transitions: [
                {
                  ...WITHDRAW_TRANSITION,
                  preconditions: [
                    PDA_OBLIGATION,
                    PDA_OBLIGATION,
                    ALIAS_OBLIGATION,
                    STATE_OBLIGATION,
                  ],
                },
                SETTLE_TRANSITION,
              ],
            },
            false,
            ["duplicate-obligation"],
          ],
          duplicateEntrypoint: [
            {
              ...base,
              entrypoints: [...base.entrypoints, WITHDRAW_ENTRYPOINT],
            },
            false,
            ["duplicate-entrypoint"],
          ],
          duplicateRequiredChecks: [
            {
              ...base,
              transitions: [
                {
                  ...WITHDRAW_TRANSITION,
                  preconditions: [
                    {
                      ...PDA_OBLIGATION,
                      requiredChecks: [
                        "owner==program",
                        "owner==program",
                        "discriminator==VAULT",
                        "pda==find_program_address(seeds,program)",
                      ],
                    },
                    ALIAS_OBLIGATION,
                    STATE_OBLIGATION,
                  ],
                },
                SETTLE_TRANSITION,
              ],
            },
            false,
            ["malformed-obligation"],
          ],
          duplicateAccounts: [
            {
              ...base,
              transitions: [
                {
                  ...WITHDRAW_TRANSITION,
                  preconditions: [
                    PDA_OBLIGATION,
                    {
                      ...ALIAS_OBLIGATION,
                      accounts: ["vault", "vault", "fee_vault", "authority"],
                    },
                    STATE_OBLIGATION,
                  ],
                },
                SETTLE_TRANSITION,
              ],
            },
            false,
            ["malformed-obligation"],
          ],
          misplacedObligationDisjointPairs: [
            {
              ...base,
              transitions: [
                WITHDRAW_TRANSITION,
                {
                  ...SETTLE_TRANSITION,
                  preconditions: [
                    {
                      ...SIGNER_OBLIGATION,
                      accounts: ["authority", "vault"],
                      disjointPairs: [["authority", "vault"]],
                    },
                    EPOCH_OBLIGATION,
                  ],
                },
              ],
            },
            false,
            ["malformed-obligation", "precondition-partially-discharged"],
          ],
          misplacedObligationPdaSeeds: [
            {
              ...base,
              transitions: [
                WITHDRAW_TRANSITION,
                {
                  ...SETTLE_TRANSITION,
                  preconditions: [
                    SIGNER_OBLIGATION,
                    { ...EPOCH_OBLIGATION, pdaSeeds: ["epoch"] },
                  ],
                },
              ],
            },
            false,
            ["malformed-obligation"],
          ],
          aliasingMissingAccounts: [
            {
              ...base,
              transitions: [
                {
                  ...WITHDRAW_TRANSITION,
                  preconditions: [
                    PDA_OBLIGATION,
                    {
                      id: ALIAS_OBLIGATION.id,
                      kind: "account-aliasing-disjointness",
                      predicate: ALIAS_OBLIGATION.predicate,
                      requiredChecks: ALIAS_OBLIGATION.requiredChecks,
                    },
                    STATE_OBLIGATION,
                  ],
                },
                SETTLE_TRANSITION,
              ],
            },
            false,
            ["insufficient-aliasing-accounts"],
          ],
          aliasingOneAccount: [
            {
              ...base,
              transitions: [
                {
                  ...WITHDRAW_TRANSITION,
                  preconditions: [
                    PDA_OBLIGATION,
                    {
                      id: ALIAS_OBLIGATION.id,
                      kind: "account-aliasing-disjointness",
                      predicate: ALIAS_OBLIGATION.predicate,
                      requiredChecks: ALIAS_OBLIGATION.requiredChecks,
                      accounts: ["vault"],
                    },
                    STATE_OBLIGATION,
                  ],
                },
                SETTLE_TRANSITION,
              ],
            },
            false,
            ["insufficient-aliasing-accounts", "malformed-discharge"],
          ],
          unhandledFormalTransition: [
            {
              ...base,
              entrypoints: [WITHDRAW_ENTRYPOINT, BATCH_ENTRYPOINT],
            },
            false,
            ["unhandled-formal-transition"],
          ],
          unmatchedRuntimeTransition: [
            {
              ...base,
              entrypoints: [
                ...base.entrypoints,
                {
                  entrypoint: "programs/vault/src/admin.rs#handle_migrate",
                  transition: "migrate",
                  target: "solana",
                  discharges: [],
                },
              ],
            },
            false,
            ["unmatched-runtime-transition"],
          ],
          oversizedGuardSymbol: [
            withFirstDischarge((d) => ({ ...d, guardSymbol: oversizedSymbol })),
            false,
            ["invalid-input"],
          ],
          oversizedEntrypointSymbol: [
            {
              ...base,
              entrypoints: [
                { ...WITHDRAW_ENTRYPOINT, symbol: oversizedSymbol },
                BATCH_ENTRYPOINT,
                SETTLE_ENTRYPOINT,
              ],
            },
            false,
            ["invalid-input"],
          ],
          notObject: ["bad", false, ["invalid-input"]],
          wrongVersion: [
            { ...base, schemaVersion: "refinement-precondition-seam/2" },
            false,
            ["invalid-input"],
          ],
          unknownProperty: [{ ...base, extra: true }, false, ["invalid-input"]],
          escapedSourcePath: [
            {
              ...base,
              entrypoints: [
                { ...WITHDRAW_ENTRYPOINT, sourcePath: "../escape.rs" },
                BATCH_ENTRYPOINT,
                SETTLE_ENTRYPOINT,
              ],
            },
            false,
            ["invalid-input"],
          ],
          blankSeamId: [{ ...base, seamId: "   " }, false, ["invalid-input"]],
          invalidJson: ["{", true, ["invalid-input"]],
          duplicateJsonKey: [
            `{"seamId":"dup",${Str.slice(1)(rawValid)}`,
            true,
            ["invalid-input"],
          ],
          inexactJsonNumber: [
            `{"probe":9007199254740993,${Str.slice(1)(rawValid)}`,
            true,
            ["invalid-input"],
          ],
        } satisfies Readonly<
          Record<
            string,
            readonly [
              unknown,
              boolean,
              ReadonlyArray<C.RefinementPreconditionViolationCode>,
            ]
          >
        >;

        const names = [
          "emptyTransitions",
          "emptyEntrypoints",
          "bothEmpty",
          "duplicateTransition",
          "duplicateObligation",
          "duplicateEntrypoint",
          "duplicateRequiredChecks",
          "duplicateAccounts",
          "misplacedObligationDisjointPairs",
          "misplacedObligationPdaSeeds",
          "aliasingMissingAccounts",
          "aliasingOneAccount",
          "unhandledFormalTransition",
          "unmatchedRuntimeTransition",
          "oversizedGuardSymbol",
          "oversizedEntrypointSymbol",
          "notObject",
          "wrongVersion",
          "unknownProperty",
          "escapedSourcePath",
          "blankSeamId",
          "invalidJson",
          "duplicateJsonKey",
          "inexactJsonNumber",
        ] as const satisfies ReadonlyArray<keyof typeof cases>;

        const verdict = yield* exhaustive({
          axes: { name: names },
          prop: ({ name }) =>
            Effect.sync(() => {
              const [payload, isRawJson, expectedCodes] = cases[name];
              const judged = isRawJson
                ? C.evaluateRefinementPreconditionSeamJson(String(payload))
                : C.evaluateRefinementPreconditionSeam(payload);
              assert.isFalse(judged.accepted, name);
              assert.isTrue(
                S.is(C.RefinementPreconditionVerdict)(judged),
                name
              );
              assert.sameMembers(
                Arr.dedupe(Arr.map(judged.violations, (v) => v.code)),
                [...expectedCodes],
                name
              );
              if (expectedCodes[0] === "invalid-input") {
                assert.isNull(judged.inputDigest, name);
                assert.isNull(judged.sourcesDigest, name);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const refused = C.refuseRefinementPrecondition("");
        assert.isFalse(refused.accepted);
        assert.strictEqual(refused.violations[0]?.code, "invalid-input");
        assert.isTrue(S.is(C.RefinementPreconditionVerdict)(refused));

        const forgedAccepted = {
          ...refused,
          accepted: true,
        };
        assert.isFalse(S.is(C.RefinementPreconditionVerdict)(forgedAccepted));
        const forgedRejected = {
          ...C.evaluateRefinementPreconditionSeam(base),
          accepted: false,
        };
        assert.isFalse(S.is(C.RefinementPreconditionVerdict)(forgedRejected));
        assert.isTrue(
          Result.isFailure(C.decodeRefinementPreconditionInputJson("{"))
        );
      })
  );
};
