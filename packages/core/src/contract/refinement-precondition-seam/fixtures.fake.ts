import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";

const STATEMENT_HASH = C.sha256Digest("Protocol.Next.step_withdraw");
const EVIDENCE_HASH = C.sha256Digest("assert_canonical_vault_pda:v1");
const VAULT_PROGRAM_ID = "Vault11111111111111111111111111111111111111";

export const PDA_OBLIGATION: C.ProofPreconditionObligation = {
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

export const ALIAS_OBLIGATION: C.ProofPreconditionObligation = {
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

export const STATE_OBLIGATION: C.ProofPreconditionObligation = {
  id: "state_binding",
  kind: "state-binding-invariant",
  predicate: "stateAt s w = some st",
  requiredChecks: ["stateAt(s,w)==some(st)", "version==1", "initialized==true"],
  accounts: ["vault"],
};

export const SIGNER_OBLIGATION: C.ProofPreconditionObligation = {
  id: "signer_auth",
  kind: "signer-authority",
  predicate: "authority.is_signer /\\ authority.key = st.authority",
  requiredChecks: ["authority.is_signer", "authority.key==st.authority"],
  accounts: ["authority"],
};

export const EPOCH_OBLIGATION: C.ProofPreconditionObligation = {
  id: "epoch_bound",
  kind: "custom",
  predicate: "clock.epoch >= st.settlement_epoch",
  requiredChecks: ["clock.epoch>=st.settlement_epoch"],
};

export const WITHDRAW_PDA_DISCHARGE: C.RuntimePreconditionDischarge = {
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

export const SETTLE_DISCHARGES: ReadonlyArray<C.RuntimePreconditionDischarge> =
  [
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

export const WITHDRAW_TRANSITION: C.FormalRefinementTransition = {
  transition: "withdraw",
  theorem: "Protocol.Next.step_withdraw",
  moduleName: "Protocol.Next",
  statementHash: STATEMENT_HASH,
  preconditions: [PDA_OBLIGATION, ALIAS_OBLIGATION, STATE_OBLIGATION],
};

export const SETTLE_TRANSITION: C.FormalRefinementTransition = {
  transition: "settle",
  theorem: "Protocol.Next.step_settle",
  moduleName: "Protocol.Next",
  preconditions: [SIGNER_OBLIGATION, EPOCH_OBLIGATION],
};

export const WITHDRAW_ENTRYPOINT: C.RuntimeEntrypointRecord = {
  entrypoint: "programs/vault/src/withdraw.rs#handle_withdraw",
  transition: "withdraw",
  target: "solana",
  sourcePath: "programs/vault/src/withdraw.rs",
  symbol: "handle_withdraw",
  discharges: WITHDRAW_DISCHARGES,
};

export const BATCH_ENTRYPOINT: C.RuntimeEntrypointRecord = {
  entrypoint: "programs/vault/src/batch.rs#handle_batch_withdraw",
  transition: "withdraw",
  target: "rust",
  sourcePath: "programs/vault/src/batch.rs",
  symbol: "handle_batch_withdraw",
  discharges: WITHDRAW_DISCHARGES,
};

export const SETTLE_ENTRYPOINT: C.RuntimeEntrypointRecord = {
  entrypoint: "programs/vault/src/settle.rs#handle_settle",
  transition: "settle",
  target: "solana",
  sourcePath: "programs/vault/src/settle.rs",
  symbol: "handle_settle",
  discharges: SETTLE_DISCHARGES,
};

export const makeValidInput = (): C.RefinementPreconditionInput => ({
  schemaVersion: C.REFINEMENT_PRECONDITION_SCHEMA_VERSION,
  seamId: "vault-refinement-v1",
  transitions: [WITHDRAW_TRANSITION, SETTLE_TRANSITION],
  entrypoints: [WITHDRAW_ENTRYPOINT, BATCH_ENTRYPOINT, SETTLE_ENTRYPOINT],
});

export const GUARDS_SOURCE: C.RefinementPreconditionSource = {
  path: "programs/vault/src/guards.rs",
  content: "pub fn assert_canonical_vault_pda<'a>(x: &'a u8) {}\n",
};

export const VALID_SOURCES: ReadonlyArray<C.RefinementPreconditionSource> = [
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

export const refinementOps = {
  flipPair,
  makePairwiseThreeAccountInput,
  maybeReverse,
  maybeReverseNonEmpty,
  withDischargeAt,
  withFirstDischarge,
};
