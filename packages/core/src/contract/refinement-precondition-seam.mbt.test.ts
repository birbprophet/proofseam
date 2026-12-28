import { assert, describe, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const STATEMENT_HASH = C.sha256Digest("Protocol.Next.step_withdraw");
const EVIDENCE_HASH = C.sha256Digest("assert_canonical_vault_pda:v1");
const VAULT_PROGRAM_ID = "Vault11111111111111111111111111111111111111";

const PDA_OBLIGATION: C.ProofPreconditionObligation = {
  id: "pda_vault",
  kind: "canonical-pda-derivation",
  predicate: "pda = find_program_address([b'vault', owner], program_id)",
  requiredChecks: [
    "owner==program",
    "discriminator==VAULT",
    "pda==find_program_address(seeds,program)",
  ],
  accounts: ["vault"],
  pdaSeeds: ["vault", "owner"],
  programId: VAULT_PROGRAM_ID,
  statementDigest: STATEMENT_HASH,
};

const ALIAS_OBLIGATION: C.ProofPreconditionObligation = {
  id: "disjoint_vaults",
  kind: "account-aliasing-disjointness",
  predicate: "vault.key != fee_vault.key /\\ vault.key != authority.key",
  requiredChecks: ["vault.key!=fee_vault.key", "vault.key!=authority.key"],
  accounts: ["vault", "fee_vault", "authority"],
  disjointPairs: [
    ["vault", "fee_vault"],
    ["vault", "authority"],
  ],
};

const STATE_OBLIGATION: C.ProofPreconditionObligation = {
  id: "state_binding",
  kind: "state-binding-invariant",
  predicate: "stateAt s w = some st",
  requiredChecks: ["stateAt(s,w)==some(st)", "version==1", "initialized==true"],
  accounts: ["vault"],
};

const SIGNER_OBLIGATION: C.ProofPreconditionObligation = {
  id: "signer_auth",
  kind: "signer-authority",
  predicate: "authority.is_signer /\\ authority.key = st.authority",
  requiredChecks: ["authority.is_signer", "authority.key==st.authority"],
  accounts: ["authority"],
};

const EPOCH_OBLIGATION: C.ProofPreconditionObligation = {
  id: "epoch_bound",
  kind: "custom",
  predicate: "clock.epoch >= st.settlement_epoch",
  requiredChecks: ["clock.epoch>=st.settlement_epoch"],
};

const WITHDRAW_PDA_DISCHARGE: C.RuntimePreconditionDischarge = {
  obligationId: "pda_vault",
  kind: "canonical-pda-derivation",
  status: "discharged",
  unconditional: true,
  checkedAtEntrypoint: true,
  dischargedChecks: [
    "owner==program",
    "discriminator==VAULT",
    "pda==find_program_address(seeds,program)",
  ],
  verifiedAccounts: ["vault"],
  verifiedPdaSeeds: ["vault", "owner"],
  verifiedProgramId: VAULT_PROGRAM_ID,
  guardSymbol: "assert_canonical_vault_pda",
  sourcePath: "programs/vault/src/guards.rs",
  evidenceDigest: EVIDENCE_HASH,
};

const WITHDRAW_DISCHARGES: ReadonlyArray<C.RuntimePreconditionDischarge> = [
  WITHDRAW_PDA_DISCHARGE,
  {
    obligationId: "disjoint_vaults",
    kind: "account-aliasing-disjointness",
    status: "discharged",
    unconditional: true,
    checkedAtEntrypoint: true,
    dischargedChecks: ["vault.key!=fee_vault.key", "vault.key!=authority.key"],
    verifiedAccounts: ["vault", "fee_vault", "authority"],
    verifiedDisjointPairs: [
      ["vault", "fee_vault"],
      ["vault", "authority"],
    ],
    guardSymbol: "require_disjoint_accounts",
  },
  {
    obligationId: "state_binding",
    kind: "state-binding-invariant",
    status: "discharged",
    unconditional: true,
    checkedAtEntrypoint: true,
    dischargedChecks: [
      "stateAt(s,w)==some(st)",
      "version==1",
      "initialized==true",
    ],
    verifiedAccounts: ["vault"],
    guardSymbol: "load_bound_vault_state",
  },
];

const SETTLE_DISCHARGES: ReadonlyArray<C.RuntimePreconditionDischarge> = [
  {
    obligationId: "signer_auth",
    kind: "signer-authority",
    status: "discharged",
    unconditional: true,
    checkedAtEntrypoint: true,
    dischargedChecks: ["authority.is_signer", "authority.key==st.authority"],
    verifiedAccounts: ["authority"],
    guardSymbol: "require_authority_signer",
  },
  {
    obligationId: "epoch_bound",
    kind: "custom",
    status: "discharged",
    unconditional: true,
    checkedAtEntrypoint: true,
    dischargedChecks: ["clock.epoch>=st.settlement_epoch"],
    guardSymbol: "assert_settlement_epoch",
  },
];

const WITHDRAW_TRANSITION: C.FormalRefinementTransition = {
  transition: "withdraw",
  theorem: "Protocol.Next.step_withdraw",
  moduleName: "Protocol.Next",
  statementHash: STATEMENT_HASH,
  preconditions: [PDA_OBLIGATION, ALIAS_OBLIGATION, STATE_OBLIGATION],
};

const SETTLE_TRANSITION: C.FormalRefinementTransition = {
  transition: "settle",
  theorem: "Protocol.Next.step_settle",
  moduleName: "Protocol.Next",
  preconditions: [SIGNER_OBLIGATION, EPOCH_OBLIGATION],
};

const WITHDRAW_ENTRYPOINT: C.RuntimeEntrypointRecord = {
  entrypoint: "programs/vault/src/withdraw.rs#handle_withdraw",
  transition: "withdraw",
  target: "solana",
  sourcePath: "programs/vault/src/withdraw.rs",
  symbol: "handle_withdraw",
  discharges: WITHDRAW_DISCHARGES,
};

const BATCH_ENTRYPOINT: C.RuntimeEntrypointRecord = {
  entrypoint: "programs/vault/src/batch.rs#handle_batch_withdraw",
  transition: "withdraw",
  target: "rust",
  sourcePath: "programs/vault/src/batch.rs",
  symbol: "handle_batch_withdraw",
  discharges: WITHDRAW_DISCHARGES,
};

const SETTLE_ENTRYPOINT: C.RuntimeEntrypointRecord = {
  entrypoint: "programs/vault/src/settle.rs#handle_settle",
  transition: "settle",
  target: "solana",
  sourcePath: "programs/vault/src/settle.rs",
  symbol: "handle_settle",
  discharges: SETTLE_DISCHARGES,
};

const makeValidInput = (): C.RefinementPreconditionInput => ({
  schemaVersion: C.REFINEMENT_PRECONDITION_SCHEMA_VERSION,
  seamId: "vault-refinement-v1",
  transitions: [WITHDRAW_TRANSITION, SETTLE_TRANSITION],
  entrypoints: [WITHDRAW_ENTRYPOINT, BATCH_ENTRYPOINT, SETTLE_ENTRYPOINT],
});

const GUARDS_SOURCE: C.RefinementPreconditionSource = {
  path: "programs/vault/src/guards.rs",
  content: "pub fn assert_canonical_vault_pda<'a>(x: &'a u8) {}\n",
};

const VALID_SOURCES: ReadonlyArray<C.RefinementPreconditionSource> = [
  GUARDS_SOURCE,
  {
    path: "programs/vault/src/withdraw.rs",
    content:
      "pub fn handle_withdraw() { require_disjoint_accounts(); load_bound_vault_state(); }\n",
  },
  {
    path: "programs/vault/src/batch.rs",
    content:
      "pub fn handle_batch_withdraw() { require_disjoint_accounts(); load_bound_vault_state(); }\n",
  },
  {
    path: "programs/vault/src/settle.rs",
    content:
      "pub fn handle_settle() { require_authority_signer(); assert_settlement_epoch(); }\n",
  },
];

const maybeReverse = <T>(
  xs: ReadonlyArray<T>,
  flip: boolean
): ReadonlyArray<T> => (flip ? Arr.reverse(xs) : xs);

const maybeReverseNonEmpty = <T>(
  xs: readonly [T, ...Array<T>],
  flip: boolean
): readonly [T, ...Array<T>] => {
  const out = flip ? Arr.reverse(xs) : [...xs];
  const [first, ...rest] = out;
  return first === undefined ? xs : [first, ...rest];
};

const flipPair = (
  pair: C.DisjointAccountPair,
  flip: boolean
): C.DisjointAccountPair => (flip ? [pair[1], pair[0]] : pair);

const withDischargeAt = (
  targetEntrypointIndex: number,
  targetDischargeIndex: number,
  mutate: (
    d: C.RuntimePreconditionDischarge
  ) => C.RuntimePreconditionDischarge | undefined
): C.RefinementPreconditionInput => {
  const base = makeValidInput();
  return {
    ...base,
    entrypoints: Arr.map(base.entrypoints, (ep, idx) => {
      if (idx !== targetEntrypointIndex) return ep;
      const out: Array<C.RuntimePreconditionDischarge> = [];
      for (let i = 0; i < ep.discharges.length; i += 1) {
        const cur = ep.discharges[i];
        if (cur === undefined) continue;
        if (i !== targetDischargeIndex) {
          out.push(cur);
        } else {
          const next = mutate(cur);
          if (next !== undefined) out.push(next);
        }
      }
      return { ...ep, discharges: out };
    }),
  };
};

const withFirstDischarge = (
  mutate: (
    d: C.RuntimePreconditionDischarge
  ) => C.RuntimePreconditionDischarge | undefined,
  targetEntrypointIndex = 1
): C.RefinementPreconditionInput =>
  withDischargeAt(targetEntrypointIndex, 0, mutate);

const makePairwiseThreeAccountInput = (
  verifiedDisjointPairs?: ReadonlyArray<C.DisjointAccountPair>,
  disjointPairs?: readonly [
    C.DisjointAccountPair,
    ...Array<C.DisjointAccountPair>,
  ],
  verifiedAccounts: ReadonlyArray<string> = ["a", "b", "c"]
): C.RefinementPreconditionInput => ({
  schemaVersion: C.REFINEMENT_PRECONDITION_SCHEMA_VERSION,
  seamId: "pairwise-three-accounts",
  transitions: [
    {
      transition: "transfer",
      theorem: "Protocol.Next.step_transfer",
      preconditions: [
        {
          id: "pairwise_abc",
          kind: "account-aliasing-disjointness",
          predicate: "pairwise distinct(a, b, c)",
          requiredChecks: ["pairwise_distinct"],
          accounts: ["a", "b", "c"],
          ...(disjointPairs === undefined ? {} : { disjointPairs }),
        },
      ],
    },
  ],
  entrypoints: [
    {
      entrypoint: "src/transfer.rs#handle_transfer",
      transition: "transfer",
      target: "solana",
      discharges: [
        {
          obligationId: "pairwise_abc",
          kind: "account-aliasing-disjointness",
          status: "discharged",
          unconditional: true,
          checkedAtEntrypoint: true,
          dischargedChecks: ["pairwise_distinct"],
          verifiedAccounts,
          ...(verifiedDisjointPairs === undefined
            ? {}
            : { verifiedDisjointPairs }),
        },
      ],
    },
  ],
});

describe("@proofseam/core/contract refinement-precondition seam gate", () => {
  it.effect(
    "accepts fully discharged transitions and preserves canonical digests under permutation",
    () =>
      Effect.gen(function* () {
        const baseline = makeValidInput();
        const baselineVerdict = C.evaluateRefinementPreconditionSeam(baseline);
        assert.isTrue(baselineVerdict.accepted);
        assert.deepStrictEqual(baselineVerdict.violations, []);
        assert.isNotNull(baselineVerdict.inputDigest);
        assert.isNull(baselineVerdict.sourcesDigest);
        assert.deepStrictEqual(baselineVerdict.checkedTransitions, [
          "settle",
          "withdraw",
        ]);
        assert.deepStrictEqual(baselineVerdict.checkedEntrypoints, [
          "programs/vault/src/batch.rs#handle_batch_withdraw",
          "programs/vault/src/settle.rs#handle_settle",
          "programs/vault/src/withdraw.rs#handle_withdraw",
        ]);
        assert.deepStrictEqual(baselineVerdict.totals, {
          transitions: 2,
          obligations: 5,
          entrypoints: 3,
          checkedPairs: 8,
          dischargedPairs: 8,
        });
        assert.isTrue(S.is(C.RefinementPreconditionVerdict)(baselineVerdict));

        const verdict = yield* exhaustive({
          axes: {
            flipTransitions: [false, true],
            flipObligations: [false, true],
            flipChecks: [false, true],
            flipEntrypoints: [false, true],
            flipDischarges: [false, true],
          } as const,
          prop: ({
            flipTransitions,
            flipObligations,
            flipChecks,
            flipEntrypoints,
            flipDischarges,
          }) =>
            Effect.sync(() => {
              const permuted: C.RefinementPreconditionInput = {
                ...baseline,
                transitions: Arr.map(
                  maybeReverse(baseline.transitions, flipTransitions),
                  (t) => ({
                    ...t,
                    preconditions: Arr.map(
                      maybeReverseNonEmpty(t.preconditions, flipObligations),
                      (ob) => ({
                        ...ob,
                        requiredChecks: maybeReverseNonEmpty(
                          ob.requiredChecks,
                          flipChecks
                        ),
                        ...(ob.accounts === undefined
                          ? {}
                          : {
                              accounts: maybeReverseNonEmpty(
                                ob.accounts,
                                flipChecks
                              ),
                            }),
                        ...(ob.disjointPairs === undefined
                          ? {}
                          : {
                              disjointPairs: maybeReverseNonEmpty(
                                Arr.map(ob.disjointPairs, (p) =>
                                  flipPair(p, flipChecks)
                                ) as readonly [
                                  C.DisjointAccountPair,
                                  ...Array<C.DisjointAccountPair>,
                                ],
                                flipChecks
                              ),
                            }),
                      })
                    ),
                  })
                ),
                entrypoints: Arr.map(
                  maybeReverse(baseline.entrypoints, flipEntrypoints),
                  (ep) => ({
                    ...ep,
                    discharges: Arr.map(
                      maybeReverse(ep.discharges, flipDischarges),
                      (d) => ({
                        ...d,
                        dischargedChecks: maybeReverse(
                          d.dischargedChecks,
                          flipChecks
                        ),
                        ...(d.verifiedAccounts === undefined
                          ? {}
                          : {
                              verifiedAccounts: maybeReverse(
                                d.verifiedAccounts,
                                flipChecks
                              ),
                            }),
                        ...(d.verifiedDisjointPairs === undefined
                          ? {}
                          : {
                              verifiedDisjointPairs: maybeReverse(
                                Arr.map(d.verifiedDisjointPairs, (p) =>
                                  flipPair(p, flipChecks)
                                ),
                                flipChecks
                              ),
                            }),
                      })
                    ),
                  })
                ),
              };
              const got = C.evaluateRefinementPreconditionSeam(permuted);
              const fromJson = C.evaluateRefinementPreconditionSeamJson(
                JSON.stringify(permuted)
              );
              assert.deepStrictEqual(got, baselineVerdict);
              assert.deepStrictEqual(fromJson, baselineVerdict);
              assert.strictEqual(
                C.computeRefinementPreconditionInputDigest(permuted),
                baselineVerdict.inputDigest
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
  );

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

  it.effect(
    "verifies declared source paths and guard symbols outside comments, strings, and unicode escapes",
    () =>
      Effect.gen(function* () {
        const base = makeValidInput();
        assert.deepStrictEqual(C.refinementPreconditionSourcePaths(base), [
          "programs/vault/src/batch.rs",
          "programs/vault/src/guards.rs",
          "programs/vault/src/settle.rs",
          "programs/vault/src/withdraw.rs",
        ]);
        const d1 = C.computeRefinementPreconditionSourcesDigest(VALID_SOURCES);
        const d2 = C.computeRefinementPreconditionSourcesDigest(
          Arr.reverse(VALID_SOURCES)
        );
        assert.strictEqual(d1, d2);

        const surrogateDigest = C.computeRefinementPreconditionSourcesDigest([
          { path: "a.ts", content: "guard\ud800" },
        ]);
        const replacementDigest = C.computeRefinementPreconditionSourcesDigest([
          { path: "a.ts", content: "guard\ufffd" },
        ]);
        assert.notStrictEqual(surrogateDigest, replacementDigest);

        const emojiSurrogateA = C.computeRefinementPreconditionSourcesDigest([
          { path: "a.ts", content: "😀\ud800" },
        ]);
        const emojiSurrogateB = C.computeRefinementPreconditionSourcesDigest([
          { path: "a.ts", content: "😀\ud801" },
        ]);
        assert.notStrictEqual(emojiSurrogateA, emojiSurrogateB);

        const surrogatePairVerdict = yield* exhaustive({
          axes: {
            prefix: ["😀", "😀😀", "a😀b"] as const,
            left: ["\ud800", "\ud801", "\udfff"] as const,
            right: ["\ud800", "\ud801", "\udfff"] as const,
          },
          prop: ({ prefix, left, right }) =>
            Effect.sync(() => {
              const dl = C.computeRefinementPreconditionSourcesDigest([
                { path: "a.ts", content: `${prefix}${left}` },
              ]);
              const dr = C.computeRefinementPreconditionSourcesDigest([
                { path: "a.ts", content: `${prefix}${right}` },
              ]);
              if (left === right) assert.strictEqual(dl, dr);
              else assert.notStrictEqual(dl, dr);
            }),
        });
        assert.strictEqual(
          surrogatePairVerdict._tag,
          "Passed",
          JSON.stringify(surrogatePairVerdict)
        );

        const tsBase: C.RefinementPreconditionInput = {
          schemaVersion: C.REFINEMENT_PRECONDITION_SCHEMA_VERSION,
          seamId: "ts-source-seam",
          transitions: [SETTLE_TRANSITION],
          entrypoints: [
            {
              entrypoint: "src/settle.ts#handleSettle",
              transition: "settle",
              target: "ts",
              sourcePath: "src/settle.ts",
              symbol: "handleSettle",
              discharges: SETTLE_DISCHARGES,
            },
          ],
        };

        const replaceGuards = (
          content: string | null
        ): ReadonlyArray<C.RefinementPreconditionSource> =>
          Arr.map(VALID_SOURCES, (s) =>
            s.path === "programs/vault/src/guards.rs" ? { ...s, content } : s
          );

        const cases = {
          valid: [base, VALID_SOURCES, []],
          missingEntrypointSource: [
            base,
            Arr.map(VALID_SOURCES, (s) =>
              s.path === "programs/vault/src/settle.rs"
                ? { ...s, content: null }
                : s
            ),
            ["unresolved-source"],
          ],
          missingDischargeSource: [
            base,
            replaceGuards(null),
            ["unresolved-source"],
          ],
          entrypointSymbolMissing: [
            base,
            Arr.map(VALID_SOURCES, (s) =>
              s.path === "programs/vault/src/settle.rs"
                ? {
                    ...s,
                    content:
                      "pub fn other() { require_authority_signer(); assert_settlement_epoch(); }\n",
                  }
                : s
            ),
            ["unwired-guard-symbol"],
          ],
          entrypointSymbolSubstringOnly: [
            base,
            Arr.map(VALID_SOURCES, (s) =>
              s.path === "programs/vault/src/settle.rs"
                ? {
                    ...s,
                    content:
                      "pub fn handle_settle_v2() { require_authority_signer(); assert_settlement_epoch(); }\n",
                  }
                : s
            ),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardMissingOwnSource: [
            base,
            replaceGuards("pub fn other_guard() {}\n"),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardLineCommentOnly: [
            base,
            replaceGuards("// assert_canonical_vault_pda\n"),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardBlockCommentOnly: [
            base,
            replaceGuards("/* assert_canonical_vault_pda */\n"),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardNestedBlockCommentOnly: [
            base,
            replaceGuards(
              "/* outer /* nested */ assert_canonical_vault_pda */\n"
            ),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardStringLiteralOnly: [
            base,
            replaceGuards(
              'const LABEL: &str = "assert_canonical_vault_pda";\n'
            ),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardRawStringLiteralOnly: [
            base,
            replaceGuards(
              'const LABEL: &str = r#"assert_canonical_vault_pda"#;\n'
            ),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardUnicodeSuffix: [
            base,
            replaceGuards("pub fn assert_canonical_vault_pdaλ() {}\n"),
            ["unwired-guard-symbol"],
          ],
          dischargeGuardUnicodePrefix: [
            base,
            replaceGuards("pub fn λassert_canonical_vault_pda() {}\n"),
            ["unwired-guard-symbol"],
          ],
          tsSingleQuotedStringOnly: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const a = 'require_authority_signer'; assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsTemplateLiteralTextOnly: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const a = `require_authority_signer`; assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsTemplateExpressionAccepted: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const a = `${require_authority_signer()}`; assert_settlement_epoch(); }\n",
              },
            ],
            [],
          ],
          tsEscapedIdentifierSuffix: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { require_authority_signer\\u0061(); assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsEscapedIdentifierPrefix: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { \\u0061require_authority_signer(); assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsBracedEscapedIdentifierPrefix: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { \\u{61}require_authority_signer(); assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsLongZeroPaddedBracedEscapedIdentifierPrefix: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { \\u{000000000000000000000000000000000000000061}require_authority_signer(); assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsRegexLiteralGuardOnly: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const re = /require_authority_signer/; assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsRegexQuoteBeforeStringGuard: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  'export function handleSettle() { const re = /"/; const s = "require_authority_signer"; assert_settlement_epoch(); }\n',
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsRegexQuoteBeforeCommentGuard: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  'export function handleSettle() { const re = /"/; // " require_authority_signer\n assert_settlement_epoch(); }\n',
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsRegexCharClassSlashAndQuote: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  'export function handleSettle() { const re = /[/"]/; const s = "require_authority_signer"; assert_settlement_epoch(); }\n',
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsRegexCharClassFollowedByGuardAccepted: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const re = /[a-z/]/g; require_authority_signer(); assert_settlement_epoch(); }\n",
              },
            ],
            [],
          ],
          tsDivisionAfterValuePreservesGuardAccepted: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const x = a / b; const y = (a + b) / require_authority_signer(); assert_settlement_epoch(); }\n",
              },
            ],
            [],
          ],
          tsDivisionBeforeLineCommentGuardRejected: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const x = a / b; // require_authority_signer\n assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsDoubleQuotedEscapedCrlfStringOnly: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  'export function handleSettle() { const s = "a\\\r\nrequire_authority_signer"; assert_settlement_epoch(); }\n',
              },
            ],
            ["unwired-guard-symbol"],
          ],
          tsSingleQuotedEscapedCrlfStringOnly: [
            tsBase,
            [
              {
                path: "src/settle.ts",
                content:
                  "export function handleSettle() { const s = 'a\\\r\nrequire_authority_signer'; assert_settlement_epoch(); }\n",
              },
            ],
            ["unwired-guard-symbol"],
          ],
          unpairedUtf16SurrogateSource: [
            base,
            replaceGuards("pub fn assert_canonical_vault_pda() {}\ud800"),
            ["invalid-input"],
          ],
          dischargeGuardMissingInheritedSource: [
            base,
            Arr.map(VALID_SOURCES, (s) =>
              s.path === "programs/vault/src/withdraw.rs"
                ? {
                    ...s,
                    content:
                      "pub fn handle_withdraw() { load_bound_vault_state(); }\n",
                  }
                : s
            ),
            ["unwired-guard-symbol"],
          ],
          entrypointSymbolWithoutSourcePath: [
            {
              ...base,
              entrypoints: Arr.map(base.entrypoints, (ep, idx) =>
                idx !== 2
                  ? ep
                  : {
                      entrypoint: ep.entrypoint,
                      transition: ep.transition,
                      target: ep.target,
                      symbol: ep.symbol,
                      discharges: Arr.map(ep.discharges, (d) => ({
                        obligationId: d.obligationId,
                        kind: d.kind,
                        status: d.status,
                        unconditional: d.unconditional,
                        checkedAtEntrypoint: d.checkedAtEntrypoint,
                        dischargedChecks: d.dischargedChecks,
                        ...(d.verifiedAccounts === undefined
                          ? {}
                          : { verifiedAccounts: d.verifiedAccounts }),
                      })),
                    }
              ),
            },
            VALID_SOURCES,
            ["unresolved-source"],
          ],
          guardSymbolWithoutAnySourcePath: [
            {
              ...base,
              entrypoints: Arr.map(base.entrypoints, (ep, idx) =>
                idx !== 2
                  ? ep
                  : {
                      entrypoint: ep.entrypoint,
                      transition: ep.transition,
                      target: ep.target,
                      discharges: ep.discharges,
                    }
              ),
            },
            VALID_SOURCES,
            ["unresolved-source"],
          ],
          duplicateSourcePaths: [
            base,
            [...VALID_SOURCES, GUARDS_SOURCE],
            ["invalid-input"],
          ],
          invalidInputWithSources: [
            { ...base, schemaVersion: "wrong" },
            VALID_SOURCES,
            ["invalid-input"],
          ],
        } satisfies Readonly<
          Record<
            string,
            readonly [
              unknown,
              ReadonlyArray<C.RefinementPreconditionSource>,
              ReadonlyArray<C.RefinementPreconditionViolationCode>,
            ]
          >
        >;

        const names = [
          "valid",
          "missingEntrypointSource",
          "missingDischargeSource",
          "entrypointSymbolMissing",
          "entrypointSymbolSubstringOnly",
          "dischargeGuardMissingOwnSource",
          "dischargeGuardLineCommentOnly",
          "dischargeGuardBlockCommentOnly",
          "dischargeGuardNestedBlockCommentOnly",
          "dischargeGuardStringLiteralOnly",
          "dischargeGuardRawStringLiteralOnly",
          "dischargeGuardUnicodeSuffix",
          "dischargeGuardUnicodePrefix",
          "tsSingleQuotedStringOnly",
          "tsTemplateLiteralTextOnly",
          "tsTemplateExpressionAccepted",
          "tsEscapedIdentifierSuffix",
          "tsEscapedIdentifierPrefix",
          "tsBracedEscapedIdentifierPrefix",
          "tsLongZeroPaddedBracedEscapedIdentifierPrefix",
          "tsRegexLiteralGuardOnly",
          "tsRegexQuoteBeforeStringGuard",
          "tsRegexQuoteBeforeCommentGuard",
          "tsRegexCharClassSlashAndQuote",
          "tsRegexCharClassFollowedByGuardAccepted",
          "tsDivisionAfterValuePreservesGuardAccepted",
          "tsDivisionBeforeLineCommentGuardRejected",
          "tsDoubleQuotedEscapedCrlfStringOnly",
          "tsSingleQuotedEscapedCrlfStringOnly",
          "unpairedUtf16SurrogateSource",
          "dischargeGuardMissingInheritedSource",
          "entrypointSymbolWithoutSourcePath",
          "guardSymbolWithoutAnySourcePath",
          "duplicateSourcePaths",
          "invalidInputWithSources",
        ] as const satisfies ReadonlyArray<keyof typeof cases>;

        const verdict = yield* exhaustive({
          axes: { name: names },
          prop: ({ name }) =>
            Effect.sync(() => {
              const [input, sources, expectedCodes] = cases[name];
              const judged = C.evaluateRefinementPreconditionSeamWithSources({
                input,
                sources,
              });
              assert.isTrue(
                S.is(C.RefinementPreconditionVerdict)(judged),
                name
              );
              assert.strictEqual(
                judged.accepted,
                expectedCodes.length === 0,
                name
              );
              assert.sameMembers(
                Arr.dedupe(Arr.map(judged.violations, (v) => v.code)),
                [...expectedCodes],
                name
              );
              if (expectedCodes[0] === "invalid-input") {
                assert.isNull(judged.sourcesDigest, name);
              } else {
                assert.strictEqual(
                  judged.sourcesDigest,
                  C.computeRefinementPreconditionSourcesDigest(sources),
                  name
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
  );

  it.effect(
    "verdict digest responds deterministically to randomized obligation check drops across all handlers",
    () =>
      Effect.gen(function* () {
        const baseline = makeValidInput();
        const baselineVerdict = C.evaluateRefinementPreconditionSeam(baseline);
        const verdict = yield* checkTape({
          seed: 0x0476_2026,
          runs: 36,
          gen: (t) => {
            const epIdx = t.int(0, 2);
            const maxOb = epIdx === 2 ? 1 : 2;
            const obIdx = t.int(0, maxOb);
            const maxCheck = epIdx === 2 && obIdx === 1 ? 0 : 1;
            return {
              epIdx,
              obIdx,
              dropCheckIdx: t.int(0, maxCheck),
            };
          },
          prop: ({ epIdx, obIdx, dropCheckIdx }) =>
            Effect.sync(() => {
              const mutated: C.RefinementPreconditionInput = {
                ...baseline,
                entrypoints: Arr.map(baseline.entrypoints, (ep, i) =>
                  i !== epIdx
                    ? ep
                    : {
                        ...ep,
                        discharges: Arr.map(ep.discharges, (d, j) =>
                          j !== obIdx
                            ? d
                            : {
                                ...d,
                                dischargedChecks: Arr.filter(
                                  d.dischargedChecks,
                                  (_, k) => k !== dropCheckIdx
                                ),
                              }
                        ),
                      }
                ),
              };
              const judged = C.evaluateRefinementPreconditionSeam(mutated);
              const again = C.evaluateRefinementPreconditionSeam(mutated);
              assert.isFalse(judged.accepted);
              assert.strictEqual(judged.verdictDigest, again.verdictDigest);
              assert.notStrictEqual(
                judged.verdictDigest,
                baselineVerdict.verdictDigest
              );
              assert.strictEqual(
                judged.violations[0]?.code,
                "precondition-partially-discharged"
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
  );
});
