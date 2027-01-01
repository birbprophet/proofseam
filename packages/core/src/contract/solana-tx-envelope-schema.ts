import * as Arr from "effect/Array";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  WellFormedString as NE,
  Pos,
} from "./text.ts";

export const SOLANA_TX_ENVELOPE_SCHEMA_VERSION =
  "solana-tx-envelope/1" as const;

export const DEFAULT_COMPUTE_BUDGET_PROGRAM_ID =
  "ComputeBudget111111111111111111111111111111" as const;

export const DEFAULT_ATA_PROGRAM_ID =
  "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B } = S;

const SOLANA_PUBKEY_RE = /^[1-9A-HJ-NP-Za-km-z]{32,44}$/u;
const HEX_BYTES_RE = /^(?:[0-9a-f]{2})*$/u;
const NON_EMPTY_HEX_RE = /^(?:[0-9a-f]{2})+$/u;
const UINT_RE = /^(?:0|[1-9]\d*)$/u;
const MAX_U64 = (1n << 64n) - 1n;

export const SolanaPubkey = NE.check(
  S.makeFilter(
    (s: string) =>
      SOLANA_PUBKEY_RE.test(s) || "must be a valid base58 Solana pubkey"
  )
);
export type SolanaPubkey = typeof SolanaPubkey.Type;

const HexBytes = S.String.check(
  S.makeFilter(
    (s: string) =>
      (s.isWellFormed() && HEX_BYTES_RE.test(s)) ||
      "must be lowercase even-length hex"
  )
);

const NonEmptyHexBytes = NE.check(
  S.makeFilter(
    (s: string) =>
      NON_EMPTY_HEX_RE.test(s) || "must be non-empty lowercase even-length hex"
  )
);

const Uint64String = NE.check(
  S.makeFilter((s: string) => {
    if (!UINT_RE.test(s) || s.length > 20)
      return "must be a canonical unsigned u64 decimal string";
    return BigInt(s) <= MAX_U64 || "must fit in unsigned u64";
  })
);

export const SolanaSignerRole = Lit([
  "user",
  "sponsor",
  "authority",
  "oracle",
  "keeper",
  "fee-payer",
]);
export type SolanaSignerRole = typeof SolanaSignerRole.Type;

export const ProtectedAccountKind = Lit([
  "sponsor",
  "vault",
  "user-token",
  "authority",
  "fee-payer",
]);
export type ProtectedAccountKind = typeof ProtectedAccountKind.Type;

export const WalletInjectionPosition = Lit([
  "prefix",
  "suffix",
  "prefix-or-suffix",
]);
export type WalletInjectionPosition = typeof WalletInjectionPosition.Type;

export const SignerRoleBinding = St({
  role: SolanaSignerRole,
  pubkey: SolanaPubkey,
  required: Opt(B),
});
export type SignerRoleBinding = typeof SignerRoleBinding.Type;

export const ProtectedAccountSpec = St({
  pubkey: SolanaPubkey,
  kind: ProtectedAccountKind,
});
export type ProtectedAccountSpec = typeof ProtectedAccountSpec.Type;

export const AllowedProgramRule = St({
  programId: SolanaPubkey,
  allowedDiscriminators: Opt(S.NonEmptyArray(NonEmptyHexBytes)),
  maxInstructions: Opt(Pos),
  maxAccounts: Opt(Nat),
  allowedWritableAccounts: Opt(A(SolanaPubkey)),
  forbiddenWritableAccounts: Opt(A(SolanaPubkey)),
  requiredSignerRoles: Opt(A(SolanaSignerRole)),
  allowedSignerRoles: Opt(A(SolanaSignerRole)),
  allowCpiPrograms: Opt(A(SolanaPubkey)),
});
export type AllowedProgramRule = typeof AllowedProgramRule.Type;

export const WalletInjectionRule = St({
  programId: SolanaPubkey,
  allowedDiscriminators: S.NonEmptyArray(NonEmptyHexBytes),
  allowedPositions: WalletInjectionPosition,
  maxInstructions: Pos,
  maxAccounts: Nat,
});
export type WalletInjectionRule = typeof WalletInjectionRule.Type;

export const ComputeBudgetPolicy = St({
  programId: Opt(SolanaPubkey),
  minComputeUnitLimit: Opt(Pos),
  maxComputeUnitLimit: Pos,
  minHeadroomComputeUnits: Opt(Nat),
  maxComputeUnitPriceMicroLamports: Uint64String,
  maxTotalPriorityFeeLamports: Uint64String,
  maxComputeBudgetInstructions: Opt(Pos),
  requireExplicitComputeBudget: Opt(B),
});
export type ComputeBudgetPolicy = typeof ComputeBudgetPolicy.Type;

export const SolanaTxPolicy = St({
  expectedFeePayer: SolanaPubkey,
  allowedAtaPayers: A(SolanaPubkey),
  ataProgramId: Opt(SolanaPubkey),
  signerRoles: A(SignerRoleBinding),
  protectedAccounts: A(ProtectedAccountSpec),
  allowedPrograms: A(AllowedProgramRule),
  walletInjectionAllowlist: A(WalletInjectionRule),
  computeBudget: ComputeBudgetPolicy,
});
export type SolanaTxPolicy = typeof SolanaTxPolicy.Type;

export const SolanaAccountMeta = St({
  pubkey: SolanaPubkey,
  isSigner: B,
  isWritable: B,
});
export type SolanaAccountMeta = typeof SolanaAccountMeta.Type;

export const SolanaInstruction = St({
  programId: SolanaPubkey,
  accounts: A(SolanaAccountMeta),
  dataHex: HexBytes,
  isAtaCreate: Opt(B),
  cpiProgramIds: Opt(A(SolanaPubkey)),
});
export type SolanaInstruction = typeof SolanaInstruction.Type;

export const ClaimedSignerRole = St({
  role: SolanaSignerRole,
  pubkey: SolanaPubkey,
});
export type ClaimedSignerRole = typeof ClaimedSignerRole.Type;

export const SolanaTxEnvelope = St({
  feePayer: SolanaPubkey,
  signers: A(SolanaPubkey),
  claimedSignerRoles: Opt(A(ClaimedSignerRole)),
  declaredAtaPayer: Opt(SolanaPubkey),
  estimatedComputeUnits: Opt(Nat),
  declaredComputeUnitLimit: Opt(Nat),
  declaredComputeUnitPriceMicroLamports: Opt(Uint64String),
  instructions: A(SolanaInstruction),
});
export type SolanaTxEnvelope = typeof SolanaTxEnvelope.Type;

export const SolanaTxEnvelopeInput = St({
  schemaVersion: L(SOLANA_TX_ENVELOPE_SCHEMA_VERSION),
  policy: SolanaTxPolicy,
  envelope: SolanaTxEnvelope,
});
export type SolanaTxEnvelopeInput = typeof SolanaTxEnvelopeInput.Type;

export const SolanaTxViolationCode = Lit([
  "invalid-input",
  "empty-transaction",
  "no-core-instruction",
  "duplicate-program-rule",
  "ambiguous-program-allowlist",
  "duplicate-signer-role",
  "duplicate-policy-key",
  "duplicate-signer",
  "fee-payer-mismatch",
  "fee-payer-not-signer",
  "unauthorized-ata-payer",
  "unauthorized-signer",
  "undeclared-instruction-signer",
  "missing-required-signer",
  "signer-identity-mismatch",
  "unauthorized-program",
  "unauthorized-discriminator",
  "program-instruction-limit-exceeded",
  "program-account-limit-exceeded",
  "unauthorized-writable-account",
  "unauthorized-cpi",
  "invalid-compute-budget-instruction",
  "duplicate-compute-budget-instruction",
  "compute-budget-account-escalation",
  "compute-budget-limit-exceeded",
  "missing-compute-budget-instruction",
  "compute-budget-mismatch",
  "compute-unit-limit-exceeded",
  "compute-unit-headroom-insufficient",
  "priority-fee-price-exceeded",
  "priority-fee-cap-exceeded",
  "wallet-injection-discriminator-violation",
  "wallet-injection-position-violation",
  "wallet-injection-count-exceeded",
  "wallet-injection-account-limit-exceeded",
  "wallet-injection-writable-escalation",
  "wallet-injection-signer-escalation",
  "wallet-injection-cpi-forbidden",
]);
export type SolanaTxViolationCode = typeof SolanaTxViolationCode.Type;

export const SolanaTxFinding = St({
  instructionIndex: S.Int.check(S.isGreaterThanOrEqualTo(-1)),
  programId: NE,
  account: NE,
  code: SolanaTxViolationCode,
  message: NE,
});
export type SolanaTxFinding = typeof SolanaTxFinding.Type;

export const SolanaTxVerdict = St({
  schemaVersion: L(SOLANA_TX_ENVELOPE_SCHEMA_VERSION),
  accepted: B,
  checkedInstructions: Nat,
  walletInjectedCount: Nat,
  effectiveComputeUnitLimit: S.NullOr(Nat),
  effectiveComputeUnitPriceMicroLamports: S.NullOr(NE),
  effectivePriorityFeeLamports: S.NullOr(NE),
  findings: A(SolanaTxFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.findings.length === 0)
      ? undefined
      : "accepted iff zero findings"
  )
);
export type SolanaTxVerdict = typeof SolanaTxVerdict.Type;

const readByte = (hex: string, byteOffset: number): number =>
  Number.parseInt(Str.slice(byteOffset * 2, byteOffset * 2 + 2)(hex), 16);

const readU32LE = (hex: string, byteOffset: number): number =>
  (readByte(hex, byteOffset) |
    (readByte(hex, byteOffset + 1) << 8) |
    (readByte(hex, byteOffset + 2) << 16) |
    (readByte(hex, byteOffset + 3) << 24)) >>>
  0;

const readU64LE = (hex: string, byteOffset: number): bigint => {
  let out = 0n;
  for (let i = 0; i < 8; i += 1)
    out |= BigInt(readByte(hex, byteOffset + i)) << BigInt(i * 8);
  return out;
};

const matchesAnyDiscriminator = (
  dataHex: string,
  allowed: ReadonlyArray<string>
): boolean => Arr.some(allowed, (prefix) => Str.startsWith(prefix)(dataHex));

const findingKey = (f: SolanaTxFinding): string =>
  canonicalJson([
    f.instructionIndex,
    f.programId,
    f.account,
    f.code,
    f.message,
  ]);

const buildVerdict = (input: {
  readonly checkedInstructions: number;
  readonly walletInjectedCount: number;
  readonly effectiveComputeUnitLimit: number | null;
  readonly effectiveComputeUnitPriceMicroLamports: string | null;
  readonly effectivePriorityFeeLamports: string | null;
  readonly findings: ReadonlyArray<SolanaTxFinding>;
}): SolanaTxVerdict => {
  const sortedFindings = kit.sortBy(input.findings, findingKey);
  const findings: Array<SolanaTxFinding> = [];
  let prevKey: string | undefined;
  for (const f of sortedFindings) {
    const k = findingKey(f);
    if (k !== prevKey) {
      findings.push(f);
      prevKey = k;
    }
  }
  const accepted = findings.length === 0;
  return {
    schemaVersion: SOLANA_TX_ENVELOPE_SCHEMA_VERSION,
    accepted,
    checkedInstructions: input.checkedInstructions,
    walletInjectedCount: input.walletInjectedCount,
    effectiveComputeUnitLimit: input.effectiveComputeUnitLimit,
    effectiveComputeUnitPriceMicroLamports:
      input.effectiveComputeUnitPriceMicroLamports,
    effectivePriorityFeeLamports: input.effectivePriorityFeeLamports,
    findings,
    verdictDigest: digestOf("solana-tx-envelope-verdict/1", [
      SOLANA_TX_ENVELOPE_SCHEMA_VERSION,
      accepted,
      input.checkedInstructions,
      input.walletInjectedCount,
      input.effectiveComputeUnitLimit,
      input.effectiveComputeUnitPriceMicroLamports,
      input.effectivePriorityFeeLamports,
      Arr.map(findings, (f) => [
        f.instructionIndex,
        f.programId,
        f.account,
        f.code,
        f.message,
      ]),
    ]),
  };
};

const refuseInput = (message: string): SolanaTxVerdict =>
  buildVerdict({
    checkedInstructions: 0,
    walletInjectedCount: 0,
    effectiveComputeUnitLimit: null,
    effectiveComputeUnitPriceMicroLamports: null,
    effectivePriorityFeeLamports: null,
    findings: [
      {
        instructionIndex: -1,
        programId: "<input>",
        account: "<input>",
        code: "invalid-input",
        message,
      },
    ],
  });

export const solanaTxSchemaOps = {
  readByte,
  readU32LE,
  readU64LE,
  matchesAnyDiscriminator,
  buildVerdict,
  refuseInput,
};
