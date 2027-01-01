import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";

import {
  makeValidInput,
  refinementOps,
  WITHDRAW_PDA_DISCHARGE,
  withFirstDischarge,
} from "./fixtures.fake.ts";

const { withDischargeAt } = refinementOps;

export const registerDischargeFaultTests = (): void => {
  it.effect(
    "fails closed on every discharge fault across all five obligation kinds and all handlers",
    () =>
      Effect.gen(function* () {
        const baseline = C.evaluateRefinementPreconditionSeam(makeValidInput());
        const cases = {
          valid: [makeValidInput(), []],
          missingOmitted: [
            withFirstDischarge(() => undefined),
            ["precondition-missing"],
          ],
          missingExplicit: [
            withFirstDischarge((d) => ({ ...d, status: "missing" })),
            ["precondition-missing"],
          ],
          partialOwnerDiscOnly: [
            withFirstDischarge((d) => ({
              ...d,
              dischargedChecks: ["owner==program", "discriminator==VAULT"],
            })),
            ["precondition-partially-discharged"],
          ],
          partialMissingAccount: [
            withDischargeAt(0, 1, (d) => ({
              ...d,
              verifiedAccounts: ["vault", "authority"],
            })),
            ["precondition-partially-discharged"],
          ],
          partialStatusOnly: [
            withFirstDischarge((d) => ({ ...d, status: "partial" })),
            ["precondition-partially-discharged"],
          ],
          partialMissingDisjointPair: [
            withDischargeAt(0, 1, (d) => ({
              ...d,
              verifiedDisjointPairs: [["vault", "fee_vault"]],
            })),
            ["precondition-partially-discharged"],
          ],
          partialPdaSeedsOrder: [
            withFirstDischarge((d) => ({
              ...d,
              verifiedPdaSeeds: ["owner", "vault"],
            })),
            ["precondition-partially-discharged"],
          ],
          partialPdaSeedsMissing: [
            withFirstDischarge((d) => {
              const { verifiedPdaSeeds: _drop, ...rest } = d;
              return rest;
            }),
            ["precondition-partially-discharged"],
          ],
          partialProgramIdMismatch: [
            withFirstDischarge((d) => ({
              ...d,
              verifiedProgramId: "OtherProgram11111111111111111111111111111",
            })),
            ["precondition-partially-discharged"],
          ],
          duplicateVerifiedAccounts: [
            withDischargeAt(0, 1, (d) => ({
              ...d,
              verifiedAccounts: ["vault", "vault", "fee_vault", "authority"],
            })),
            ["malformed-discharge"],
          ],
          dischargeSelfDisjointPair: [
            withDischargeAt(0, 1, (d) => ({
              ...d,
              verifiedDisjointPairs: [
                ["vault", "fee_vault"],
                ["vault", "authority"],
                ["vault", "vault"],
              ],
            })),
            ["malformed-discharge"],
          ],
          dischargeDuplicateUnorderedPair: [
            withDischargeAt(0, 1, (d) => ({
              ...d,
              verifiedDisjointPairs: [
                ["vault", "fee_vault"],
                ["fee_vault", "vault"],
                ["vault", "authority"],
              ],
            })),
            ["malformed-discharge"],
          ],
          dischargeUnknownPairAccount: [
            withDischargeAt(0, 1, (d) => ({
              ...d,
              verifiedDisjointPairs: [
                ["vault", "fee_vault"],
                ["vault", "authority"],
                ["vault", "ghost"],
              ],
            })),
            ["malformed-discharge"],
          ],
          dischargeMisplacedDisjointPairs: [
            withDischargeAt(2, 0, (d) => ({
              ...d,
              verifiedDisjointPairs: [["authority", "vault"]],
            })),
            ["malformed-discharge"],
          ],
          dischargeMisplacedPdaSeeds: [
            withDischargeAt(2, 1, (d) => ({
              ...d,
              verifiedPdaSeeds: ["vault"],
            })),
            ["malformed-discharge"],
          ],
          conditionalStatus: [
            withFirstDischarge((d) => ({ ...d, status: "conditional" })),
            ["precondition-conditionally-skipped"],
          ],
          conditionalFlag: [
            withFirstDischarge((d) => ({ ...d, unconditional: false })),
            ["precondition-conditionally-skipped"],
          ],
          unverifiedStatus: [
            withFirstDischarge((d) => ({ ...d, status: "unverified" })),
            ["precondition-unverified"],
          ],
          deferredCheck: [
            withFirstDischarge((d) => ({ ...d, checkedAtEntrypoint: false })),
            ["discharge-not-at-entrypoint"],
          ],
          kindMismatch: [
            withFirstDischarge((d) => ({
              ...d,
              kind: "state-binding-invariant",
            })),
            ["malformed-discharge", "precondition-kind-mismatch"],
          ],
          kindMismatchClean: [
            withDischargeAt(2, 0, (d) => ({
              ...d,
              kind: "custom",
            })),
            ["precondition-kind-mismatch"],
          ],
          unmatchedObligation: [
            {
              ...makeValidInput(),
              entrypoints: Arr.map(makeValidInput().entrypoints, (ep, idx) =>
                idx !== 2
                  ? ep
                  : {
                      ...ep,
                      discharges: [
                        ...ep.discharges,
                        {
                          obligationId: "ghost_obligation",
                          kind: "custom",
                          status: "discharged",
                          unconditional: true,
                          checkedAtEntrypoint: true,
                          dischargedChecks: ["ghost"],
                        },
                      ],
                    }
              ),
            },
            ["unmatched-discharge-obligation"],
          ],
          duplicateDischarge: [
            {
              ...makeValidInput(),
              entrypoints: Arr.map(makeValidInput().entrypoints, (ep, idx) =>
                idx !== 0
                  ? ep
                  : {
                      ...ep,
                      discharges: [...ep.discharges, WITHDRAW_PDA_DISCHARGE],
                    }
              ),
            },
            ["duplicate-discharge"],
          ],
          combinedFaults: [
            withDischargeAt(0, 2, (d) => ({
              ...d,
              kind: "custom",
              status: "conditional",
              unconditional: false,
              checkedAtEntrypoint: false,
              dischargedChecks: ["version==1"],
              verifiedAccounts: [],
            })),
            [
              "discharge-not-at-entrypoint",
              "precondition-conditionally-skipped",
              "precondition-kind-mismatch",
              "precondition-partially-discharged",
            ],
          ],
        } satisfies Readonly<
          Record<
            string,
            readonly [
              C.RefinementPreconditionInput,
              ReadonlyArray<C.RefinementPreconditionViolationCode>,
            ]
          >
        >;

        const names = [
          "valid",
          "missingOmitted",
          "missingExplicit",
          "partialOwnerDiscOnly",
          "partialMissingAccount",
          "partialStatusOnly",
          "partialMissingDisjointPair",
          "partialPdaSeedsOrder",
          "partialPdaSeedsMissing",
          "partialProgramIdMismatch",
          "duplicateVerifiedAccounts",
          "dischargeSelfDisjointPair",
          "dischargeDuplicateUnorderedPair",
          "dischargeUnknownPairAccount",
          "dischargeMisplacedDisjointPairs",
          "dischargeMisplacedPdaSeeds",
          "conditionalStatus",
          "conditionalFlag",
          "unverifiedStatus",
          "deferredCheck",
          "kindMismatch",
          "kindMismatchClean",
          "unmatchedObligation",
          "duplicateDischarge",
          "combinedFaults",
        ] as const satisfies ReadonlyArray<keyof typeof cases>;

        const verdict = yield* exhaustive({
          axes: { name: names },
          prop: ({ name }) =>
            Effect.sync(() => {
              const [input, expectedCodes] = cases[name];
              const judged = C.evaluateRefinementPreconditionSeam(input);
              assert.isTrue(S.is(C.RefinementPreconditionVerdict)(judged));
              assert.strictEqual(judged.accepted, expectedCodes.length === 0);
              assert.sameMembers(
                Arr.dedupe(Arr.map(judged.violations, (v) => v.code)),
                [...expectedCodes],
                name
              );
              if (name === "valid") {
                assert.strictEqual(judged.totals.dischargedPairs, 8);
              } else {
                assert.notStrictEqual(
                  judged.verdictDigest,
                  baseline.verdictDigest,
                  name
                );
                if (name !== "unmatchedObligation") {
                  assert.isBelow(
                    judged.totals.dischargedPairs,
                    judged.totals.checkedPairs,
                    name
                  );
                }
              }
              if (name === "partialOwnerDiscOnly") {
                assert.deepStrictEqual(judged.violations[0]?.missingChecks, [
                  "pda==find_program_address(seeds,program)",
                ]);
                assert.strictEqual(
                  judged.violations[0]?.entrypoint,
                  "programs/vault/src/batch.rs#handle_batch_withdraw"
                );
              }
              if (name === "partialMissingAccount") {
                assert.deepStrictEqual(judged.violations[0]?.missingAccounts, [
                  "fee_vault",
                ]);
              }
              if (name === "partialMissingDisjointPair") {
                assert.deepStrictEqual(
                  judged.violations[0]?.missingDisjointPairs,
                  [["authority", "vault"]]
                );
              }
              if (name === "missingOmitted" || name === "missingExplicit") {
                assert.deepStrictEqual(judged.violations[0]?.missingChecks, [
                  "discriminator==VAULT",
                  "owner==program",
                  "pda==find_program_address(seeds,program)",
                ]);
                assert.deepStrictEqual(judged.violations[0]?.missingAccounts, [
                  "vault",
                ]);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const handlerSlots = [
          [0, 0],
          [0, 1],
          [0, 2],
          [1, 0],
          [1, 1],
          [1, 2],
          [2, 0],
          [2, 1],
        ] as const;

        const matrixFaults = [
          "omit",
          "explicitMissing",
          "conditional",
          "unconditionalFalse",
          "partial",
          "unverified",
          "deferred",
          "dropCheck",
        ] as const;

        const crossKindVerdict = yield* exhaustive({
          axes: {
            slot: handlerSlots,
            fault: matrixFaults,
          },
          prop: ({ slot, fault }) =>
            Effect.sync(() => {
              const [epIdx, dIdx] = slot;
              const mutated = withDischargeAt(epIdx, dIdx, (d) => {
                if (fault === "omit") return undefined;
                if (fault === "explicitMissing")
                  return { ...d, status: "missing" };
                if (fault === "conditional")
                  return { ...d, status: "conditional" };
                if (fault === "unconditionalFalse")
                  return { ...d, unconditional: false };
                if (fault === "partial") return { ...d, status: "partial" };
                if (fault === "unverified")
                  return { ...d, status: "unverified" };
                if (fault === "deferred")
                  return { ...d, checkedAtEntrypoint: false };
                return {
                  ...d,
                  dischargedChecks: d.dischargedChecks.slice(1),
                };
              });
              const judged = C.evaluateRefinementPreconditionSeam(mutated);
              assert.isFalse(judged.accepted, `${epIdx}:${dIdx}:${fault}`);
              assert.strictEqual(judged.totals.dischargedPairs, 7);
              assert.isTrue(S.is(C.RefinementPreconditionVerdict)(judged));
            }),
        });
        assert.strictEqual(
          crossKindVerdict._tag,
          "Passed",
          JSON.stringify(crossKindVerdict)
        );
      })
  );
};
