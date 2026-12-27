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
  statementDigest: STATEMENT_HASH,
};

const ALIAS_OBLIGATION: C.ProofPreconditionObligation = {
  id: "disjoint_vaults",
  kind: "account-aliasing-disjointness",
  predicate: "vault.key != fee_vault.key /\\ vault.key != authority.key",
  requiredChecks: ["vault.key!=fee_vault.key", "vault.key!=authority.key"],
  accounts: ["vault", "fee_vault", "authority"],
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
  content: "pub fn assert_canonical_vault_pda() {}\n",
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

const withFirstDischarge = (
  mutate: (
    d: C.RuntimePreconditionDischarge
  ) => C.RuntimePreconditionDischarge | undefined,
  targetEntrypointIndex = 1
): C.RefinementPreconditionInput => {
  const base = makeValidInput();
  return {
    ...base,
    entrypoints: Arr.map(base.entrypoints, (ep, idx) => {
      if (idx !== targetEntrypointIndex) return ep;
      const first = ep.discharges[0];
      const next = first === undefined ? undefined : mutate(first);
      return {
        ...ep,
        discharges: [
          ...(next === undefined ? [] : [next]),
          ...ep.discharges.slice(1),
        ],
      };
    }),
  };
};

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
    "fails closed on every discharge fault across obligations and multi-entrypoint handlers",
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
            {
              ...makeValidInput(),
              entrypoints: Arr.map(makeValidInput().entrypoints, (ep, idx) =>
                idx !== 0
                  ? ep
                  : {
                      ...ep,
                      discharges: Arr.map(ep.discharges, (d) =>
                        d.obligationId !== "disjoint_vaults"
                          ? d
                          : { ...d, verifiedAccounts: ["vault", "authority"] }
                      ),
                    }
              ),
            },
            ["precondition-partially-discharged"],
          ],
          partialStatusOnly: [
            withFirstDischarge((d) => ({ ...d, status: "partial" })),
            ["precondition-partially-discharged"],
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
            withFirstDischarge((d) => ({
              ...d,
              kind: "custom",
              status: "conditional",
              unconditional: false,
              checkedAtEntrypoint: false,
              dischargedChecks: ["owner==program"],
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
          "conditionalStatus",
          "conditionalFlag",
          "unverifiedStatus",
          "deferredCheck",
          "kindMismatch",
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
      })
  );

  it.effect(
    "fails closed on vacuous, duplicate, unmatched, aliasing, and malformed inputs",
    () =>
      Effect.gen(function* () {
        const base = makeValidInput();
        const rawValid = JSON.stringify(base);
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
                    { ...ALIAS_OBLIGATION, accounts: ["vault"] },
                    STATE_OBLIGATION,
                  ],
                },
                SETTLE_TRANSITION,
              ],
            },
            false,
            ["insufficient-aliasing-accounts"],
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
          "aliasingMissingAccounts",
          "aliasingOneAccount",
          "unhandledFormalTransition",
          "unmatchedRuntimeTransition",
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
    "verifies declared source paths and guard symbols on disk with word-boundary precision",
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
            Arr.map(VALID_SOURCES, (s) =>
              s.path === "programs/vault/src/guards.rs"
                ? { ...s, content: null }
                : s
            ),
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
            Arr.map(VALID_SOURCES, (s) =>
              s.path === "programs/vault/src/guards.rs"
                ? { ...s, content: "pub fn other_guard() {}\n" }
                : s
            ),
            ["unwired-guard-symbol"],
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
    "verdict digest responds deterministically to randomized obligation check drops",
    () =>
      Effect.gen(function* () {
        const baseline = makeValidInput();
        const baselineVerdict = C.evaluateRefinementPreconditionSeam(baseline);
        const verdict = yield* checkTape({
          seed: 0x0476_2026,
          runs: 24,
          gen: (t) => ({
            epIdx: t.int(0, 1),
            obIdx: t.int(0, 2),
            dropCheckIdx: t.int(0, 1),
          }),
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
