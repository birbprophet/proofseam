import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  WellFormedString as NE,
  Pos,
  strict,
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
const MAX_HEAP_FRAME_BYTES = 262_144;
const DEFAULT_CU_PER_INSTRUCTION = 200_000;
const MAX_DEFAULT_CU = 1_400_000;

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

export const evaluateSolanaTxEnvelope = (
  raw: SolanaTxEnvelopeInput
): SolanaTxVerdict => {
  const decoded = S.decodeResult(SolanaTxEnvelopeInput)(raw, strict);
  if (Result.isFailure(decoded)) return refuseInput(decoded.failure.message);
  const { policy, envelope } = decoded.success;
  const findings: Array<SolanaTxFinding> = [];
  const push = (f: SolanaTxFinding) => {
    findings.push(f);
  };

  const computeBudgetProgramId =
    policy.computeBudget.programId ?? DEFAULT_COMPUTE_BUDGET_PROGRAM_ID;
  const ataProgramId = policy.ataProgramId ?? DEFAULT_ATA_PROGRAM_ID;

  const allowedProgramMap = new Map<string, AllowedProgramRule>();
  for (const rule of policy.allowedPrograms) {
    if (allowedProgramMap.has(rule.programId))
      push({
        instructionIndex: -1,
        programId: rule.programId,
        account: "<policy>",
        code: "duplicate-program-rule",
        message: `Duplicate allowedPrograms rule for ${rule.programId}`,
      });
    else allowedProgramMap.set(rule.programId, rule);
  }

  const walletRuleMap = new Map<string, WalletInjectionRule>();
  for (const rule of policy.walletInjectionAllowlist) {
    if (walletRuleMap.has(rule.programId))
      push({
        instructionIndex: -1,
        programId: rule.programId,
        account: "<policy>",
        code: "duplicate-program-rule",
        message: `Duplicate walletInjectionAllowlist rule for ${rule.programId}`,
      });
    else walletRuleMap.set(rule.programId, rule);
    if (allowedProgramMap.has(rule.programId))
      push({
        instructionIndex: -1,
        programId: rule.programId,
        account: "<policy>",
        code: "ambiguous-program-allowlist",
        message: `Program ${rule.programId} cannot appear in both allowedPrograms and walletInjectionAllowlist`,
      });
  }

  const roleToPubkey = new Map<SolanaSignerRole, string>();
  const pubkeyToRole = new Map<string, SolanaSignerRole>();
  for (const binding of policy.signerRoles) {
    if (roleToPubkey.has(binding.role))
      push({
        instructionIndex: -1,
        programId: "<policy>",
        account: binding.pubkey,
        code: "duplicate-signer-role",
        message: `Duplicate signer role ${binding.role} in policy`,
      });
    else roleToPubkey.set(binding.role, binding.pubkey);
    if (pubkeyToRole.has(binding.pubkey))
      push({
        instructionIndex: -1,
        programId: "<policy>",
        account: binding.pubkey,
        code: "duplicate-signer-role",
        message: `Duplicate signer pubkey ${binding.pubkey} in policy signerRoles`,
      });
    else pubkeyToRole.set(binding.pubkey, binding.role);
  }

  const allowedAtaPayerSet = new Set<string>();
  for (const payer of policy.allowedAtaPayers) {
    if (allowedAtaPayerSet.has(payer))
      push({
        instructionIndex: -1,
        programId: ataProgramId,
        account: payer,
        code: "duplicate-policy-key",
        message: `Duplicate pubkey ${payer} in allowedAtaPayers`,
      });
    allowedAtaPayerSet.add(payer);
  }

  const protectedMap = new Map<string, ProtectedAccountKind>();
  for (const p of policy.protectedAccounts) {
    if (protectedMap.has(p.pubkey))
      push({
        instructionIndex: -1,
        programId: "<policy>",
        account: p.pubkey,
        code: "duplicate-policy-key",
        message: `Duplicate pubkey ${p.pubkey} in protectedAccounts`,
      });
    else protectedMap.set(p.pubkey, p.kind);
  }
  if (!protectedMap.has(policy.expectedFeePayer))
    protectedMap.set(policy.expectedFeePayer, "fee-payer");
  for (const payer of allowedAtaPayerSet)
    if (!protectedMap.has(payer)) protectedMap.set(payer, "sponsor");
  const sponsorPubkey = roleToPubkey.get("sponsor");
  if (sponsorPubkey !== undefined && !protectedMap.has(sponsorPubkey))
    protectedMap.set(sponsorPubkey, "sponsor");

  if (envelope.instructions.length === 0)
    push({
      instructionIndex: -1,
      programId: "<envelope>",
      account: "<envelope>",
      code: "empty-transaction",
      message: "Transaction envelope must contain at least one instruction",
    });

  const txSignerSet = new Set<string>();
  for (const signer of envelope.signers) {
    if (txSignerSet.has(signer))
      push({
        instructionIndex: -1,
        programId: "<envelope>",
        account: signer,
        code: "duplicate-signer",
        message: `Duplicate signer ${signer} in transaction envelope`,
      });
    txSignerSet.add(signer);
    if (!pubkeyToRole.has(signer))
      push({
        instructionIndex: -1,
        programId: "<envelope>",
        account: signer,
        code: "unauthorized-signer",
        message: `Signer ${signer} is not pinned to any declared wallet role`,
      });
  }

  if (envelope.feePayer !== policy.expectedFeePayer)
    push({
      instructionIndex: -1,
      programId: "<envelope>",
      account: envelope.feePayer,
      code: "fee-payer-mismatch",
      message: `Transaction fee payer ${envelope.feePayer} does not match expected ${policy.expectedFeePayer}`,
    });
  if (!txSignerSet.has(envelope.feePayer))
    push({
      instructionIndex: -1,
      programId: "<envelope>",
      account: envelope.feePayer,
      code: "fee-payer-not-signer",
      message: `Transaction fee payer ${envelope.feePayer} is missing from envelope signers`,
    });

  for (const binding of policy.signerRoles)
    if (binding.required === true && !txSignerSet.has(binding.pubkey))
      push({
        instructionIndex: -1,
        programId: "<envelope>",
        account: binding.pubkey,
        code: "missing-required-signer",
        message: `Required ${binding.role} signer ${binding.pubkey} did not sign transaction`,
      });

  if (envelope.claimedSignerRoles !== undefined) {
    const seenClaimedRoles = new Set<SolanaSignerRole>();
    for (const claim of envelope.claimedSignerRoles) {
      if (seenClaimedRoles.has(claim.role))
        push({
          instructionIndex: -1,
          programId: "<envelope>",
          account: claim.pubkey,
          code: "signer-identity-mismatch",
          message: `Duplicate claimed signer role ${claim.role}`,
        });
      seenClaimedRoles.add(claim.role);
      const pinned = roleToPubkey.get(claim.role);
      if (pinned === undefined || pinned !== claim.pubkey)
        push({
          instructionIndex: -1,
          programId: "<envelope>",
          account: claim.pubkey,
          code: "signer-identity-mismatch",
          message: `Claimed ${claim.role} signer ${claim.pubkey} does not match pinned identity ${pinned ?? "<none>"}`,
        });
      else if (!txSignerSet.has(claim.pubkey))
        push({
          instructionIndex: -1,
          programId: "<envelope>",
          account: claim.pubkey,
          code: "missing-required-signer",
          message: `Claimed ${claim.role} signer ${claim.pubkey} is not present in envelope signers`,
        });
    }
  }

  if (
    envelope.declaredAtaPayer !== undefined &&
    !allowedAtaPayerSet.has(envelope.declaredAtaPayer)
  )
    push({
      instructionIndex: -1,
      programId: ataProgramId,
      account: envelope.declaredAtaPayer,
      code: "unauthorized-ata-payer",
      message: `Declared ATA payer ${envelope.declaredAtaPayer} is not allowlisted`,
    });

  const isCoreIx = (ix: SolanaInstruction): boolean =>
    allowedProgramMap.has(ix.programId) &&
    !walletRuleMap.has(ix.programId) &&
    ix.programId !== computeBudgetProgramId;

  let firstCoreIdx = -1;
  let lastCoreIdx = -1;
  for (const [idx, ix] of envelope.instructions.entries()) {
    if (isCoreIx(ix)) {
      if (firstCoreIdx === -1) firstCoreIdx = idx;
      lastCoreIdx = idx;
    }
  }
  if (envelope.instructions.length > 0 && firstCoreIdx === -1)
    push({
      instructionIndex: -1,
      programId: "<envelope>",
      account: "<envelope>",
      code: "no-core-instruction",
      message:
        "Transaction envelope must include at least one allowlisted core program instruction",
    });

  const coreCounts = new Map<string, number>();
  const walletCounts = new Map<string, number>();
  let computeBudgetCount = 0;
  let walletInjectedCount = 0;
  let nonComputeBudgetCount = 0;
  let parsedCuLimit: number | undefined;
  let parsedCuPrice: bigint | undefined;

  for (const [idx, ix] of envelope.instructions.entries()) {
    for (const acc of ix.accounts) {
      if (acc.isSigner && !txSignerSet.has(acc.pubkey))
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: acc.pubkey,
          code: "undeclared-instruction-signer",
          message: `Instruction ${String(idx)} requires signer ${acc.pubkey} not present in envelope signers`,
        });
      if (acc.isSigner && !pubkeyToRole.has(acc.pubkey))
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: acc.pubkey,
          code: "unauthorized-signer",
          message: `Instruction ${String(idx)} signer ${acc.pubkey} is not bound to any policy role`,
        });
    }

    const isAtaIx = ix.programId === ataProgramId || ix.isAtaCreate === true;
    if (isAtaIx) {
      const payerMeta = ix.accounts[0];
      if (payerMeta === undefined)
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: "<missing-ata-payer>",
          code: "unauthorized-ata-payer",
          message: `ATA instruction ${String(idx)} is missing funding payer at account index 0`,
        });
      else {
        if (
          !payerMeta.isSigner ||
          !payerMeta.isWritable ||
          !allowedAtaPayerSet.has(payerMeta.pubkey)
        )
          push({
            instructionIndex: idx,
            programId: ix.programId,
            account: payerMeta.pubkey,
            code: "unauthorized-ata-payer",
            message: `ATA creation payer ${payerMeta.pubkey} is unauthorized or lacks signer/writable flags`,
          });
        if (
          envelope.declaredAtaPayer !== undefined &&
          payerMeta.pubkey !== envelope.declaredAtaPayer
        )
          push({
            instructionIndex: idx,
            programId: ix.programId,
            account: payerMeta.pubkey,
            code: "unauthorized-ata-payer",
            message: `ATA instruction payer ${payerMeta.pubkey} does not match declaredAtaPayer ${envelope.declaredAtaPayer}`,
          });
      }
    }

    const isCb = ix.programId === computeBudgetProgramId;
    const walletRule = walletRuleMap.get(ix.programId);
    const coreRule = allowedProgramMap.get(ix.programId);

    if (isCb) {
      computeBudgetCount += 1;
      if (walletRule !== undefined) walletInjectedCount += 1;
      for (const acc of ix.accounts)
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: acc.pubkey,
          code: "compute-budget-account-escalation",
          message: `ComputeBudget instruction ${String(idx)} must not reference account ${acc.pubkey}`,
        });
      if ((ix.cpiProgramIds?.length ?? 0) > 0)
        for (const cpi of ix.cpiProgramIds ?? [])
          push({
            instructionIndex: idx,
            programId: ix.programId,
            account: cpi,
            code: "unauthorized-cpi",
            message: `ComputeBudget instruction ${String(idx)} cannot perform CPI to ${cpi}`,
          });
      const byteLen = ix.dataHex.length / 2;
      if (byteLen < 1)
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: "<instruction>",
          code: "invalid-compute-budget-instruction",
          message: `ComputeBudget instruction ${String(idx)} has empty data`,
        });
      else {
        const tag = readByte(ix.dataHex, 0);
        if (tag === 0x02) {
          if (byteLen !== 5 || readU32LE(ix.dataHex, 1) === 0)
            push({
              instructionIndex: idx,
              programId: ix.programId,
              account: "<instruction>",
              code: "invalid-compute-budget-instruction",
              message: `SetComputeUnitLimit instruction ${String(idx)} must be 5 bytes with positive CU limit`,
            });
          else if (parsedCuLimit !== undefined)
            push({
              instructionIndex: idx,
              programId: ix.programId,
              account: "<instruction>",
              code: "duplicate-compute-budget-instruction",
              message: `Duplicate SetComputeUnitLimit instruction at index ${String(idx)}`,
            });
          else parsedCuLimit = readU32LE(ix.dataHex, 1);
        } else if (tag === 0x03) {
          if (byteLen !== 9)
            push({
              instructionIndex: idx,
              programId: ix.programId,
              account: "<instruction>",
              code: "invalid-compute-budget-instruction",
              message: `SetComputeUnitPrice instruction ${String(idx)} must be 9 bytes`,
            });
          else if (parsedCuPrice !== undefined)
            push({
              instructionIndex: idx,
              programId: ix.programId,
              account: "<instruction>",
              code: "duplicate-compute-budget-instruction",
              message: `Duplicate SetComputeUnitPrice instruction at index ${String(idx)}`,
            });
          else parsedCuPrice = readU64LE(ix.dataHex, 1);
        } else if (tag === 0x01) {
          if (byteLen !== 5 || readU32LE(ix.dataHex, 1) > MAX_HEAP_FRAME_BYTES)
            push({
              instructionIndex: idx,
              programId: ix.programId,
              account: "<instruction>",
              code: "invalid-compute-budget-instruction",
              message: `Invalid RequestHeapFrame instruction at index ${String(idx)}`,
            });
        } else if (tag === 0x04) {
          if (byteLen !== 5 || readU32LE(ix.dataHex, 1) === 0)
            push({
              instructionIndex: idx,
              programId: ix.programId,
              account: "<instruction>",
              code: "invalid-compute-budget-instruction",
              message: `Invalid SetLoadedAccountsDataSizeLimit instruction at index ${String(idx)}`,
            });
        } else
          push({
            instructionIndex: idx,
            programId: ix.programId,
            account: "<instruction>",
            code: "invalid-compute-budget-instruction",
            message: `Unsupported ComputeBudget discriminator 0x${Str.padStart(2, "0")(tag.toString(16))} at index ${String(idx)}`,
          });
      }
      if (walletRule !== undefined) {
        const nextCount = (walletCounts.get(ix.programId) ?? 0) + 1;
        walletCounts.set(ix.programId, nextCount);
        if (nextCount > walletRule.maxInstructions)
          push({
            instructionIndex: idx,
            programId: ix.programId,
            account: "<instruction>",
            code: "wallet-injection-count-exceeded",
            message: `Wallet-injected program ${ix.programId} exceeded maxInstructions ${String(walletRule.maxInstructions)}`,
          });
        if (
          !matchesAnyDiscriminator(ix.dataHex, walletRule.allowedDiscriminators)
        )
          push({
            instructionIndex: idx,
            programId: ix.programId,
            account: "<instruction>",
            code: "wallet-injection-discriminator-violation",
            message: `Wallet-injected instruction ${String(idx)} discriminator is not allowlisted`,
          });
        if (firstCoreIdx !== -1) {
          const isPrefix = idx < firstCoreIdx;
          const isSuffix = idx > lastCoreIdx;
          const posOk =
            (walletRule.allowedPositions === "prefix" && isPrefix) ||
            (walletRule.allowedPositions === "suffix" && isSuffix) ||
            (walletRule.allowedPositions === "prefix-or-suffix" &&
              (isPrefix || isSuffix));
          if (!posOk)
            push({
              instructionIndex: idx,
              programId: ix.programId,
              account: "<instruction>",
              code: "wallet-injection-position-violation",
              message: `Wallet-injected instruction ${String(idx)} violates allowedPositions=${walletRule.allowedPositions}`,
            });
        }
      }
      if (coreRule === undefined) continue;
    }

    if (!isCb) nonComputeBudgetCount += 1;

    if (!isCb && walletRule !== undefined) {
      walletInjectedCount += 1;
      const nextCount = (walletCounts.get(ix.programId) ?? 0) + 1;
      walletCounts.set(ix.programId, nextCount);
      if (nextCount > walletRule.maxInstructions)
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: "<instruction>",
          code: "wallet-injection-count-exceeded",
          message: `Wallet-injected program ${ix.programId} exceeded maxInstructions ${String(walletRule.maxInstructions)}`,
        });
      if (ix.accounts.length > walletRule.maxAccounts)
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: "<instruction>",
          code: "wallet-injection-account-limit-exceeded",
          message: `Wallet-injected instruction ${String(idx)} exceeded maxAccounts ${String(walletRule.maxAccounts)}`,
        });
      if (
        !matchesAnyDiscriminator(ix.dataHex, walletRule.allowedDiscriminators)
      )
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: "<instruction>",
          code: "wallet-injection-discriminator-violation",
          message: `Wallet-injected instruction ${String(idx)} discriminator is not allowlisted`,
        });
      if (firstCoreIdx !== -1) {
        const isPrefix = idx < firstCoreIdx;
        const isSuffix = idx > lastCoreIdx;
        const posOk =
          (walletRule.allowedPositions === "prefix" && isPrefix) ||
          (walletRule.allowedPositions === "suffix" && isSuffix) ||
          (walletRule.allowedPositions === "prefix-or-suffix" &&
            (isPrefix || isSuffix));
        if (!posOk)
          push({
            instructionIndex: idx,
            programId: ix.programId,
            account: "<instruction>",
            code: "wallet-injection-position-violation",
            message: `Wallet-injected instruction ${String(idx)} violates allowedPositions=${walletRule.allowedPositions}`,
          });
      }
      for (const acc of ix.accounts) {
        if (acc.isWritable) {
          const kind = protectedMap.get(acc.pubkey);
          push({
            instructionIndex: idx,
            programId: ix.programId,
            account: acc.pubkey,
            code: "wallet-injection-writable-escalation",
            message:
              kind === undefined
                ? `Wallet-injected instruction ${String(idx)} requests forbidden writable account ${acc.pubkey}`
                : `Wallet-injected instruction ${String(idx)} requests forbidden writable access to protected ${kind} account ${acc.pubkey}`,
          });
        }
        if (acc.isSigner)
          push({
            instructionIndex: idx,
            programId: ix.programId,
            account: acc.pubkey,
            code: "wallet-injection-signer-escalation",
            message: `Wallet-injected instruction ${String(idx)} cannot request signer privilege on ${acc.pubkey}`,
          });
      }
      if ((ix.cpiProgramIds?.length ?? 0) > 0)
        for (const cpi of ix.cpiProgramIds ?? [])
          push({
            instructionIndex: idx,
            programId: ix.programId,
            account: cpi,
            code: "wallet-injection-cpi-forbidden",
            message: `Wallet-injected instruction ${String(idx)} cannot execute CPI to ${cpi}`,
          });
      continue;
    }

    if (coreRule === undefined) {
      push({
        instructionIndex: idx,
        programId: ix.programId,
        account: "<instruction>",
        code: "unauthorized-program",
        message: `Instruction ${String(idx)} invokes non-allowlisted program ${ix.programId}`,
      });
      continue;
    }

    const nextCount = (coreCounts.get(ix.programId) ?? 0) + 1;
    coreCounts.set(ix.programId, nextCount);
    if (
      coreRule.maxInstructions !== undefined &&
      nextCount > coreRule.maxInstructions
    )
      push({
        instructionIndex: idx,
        programId: ix.programId,
        account: "<instruction>",
        code: "program-instruction-limit-exceeded",
        message: `Program ${ix.programId} exceeded maxInstructions ${String(coreRule.maxInstructions)}`,
      });
    if (
      coreRule.maxAccounts !== undefined &&
      ix.accounts.length > coreRule.maxAccounts
    )
      push({
        instructionIndex: idx,
        programId: ix.programId,
        account: "<instruction>",
        code: "program-account-limit-exceeded",
        message: `Instruction ${String(idx)} exceeded maxAccounts ${String(coreRule.maxAccounts)} for ${ix.programId}`,
      });
    if (
      coreRule.allowedDiscriminators !== undefined &&
      !matchesAnyDiscriminator(ix.dataHex, coreRule.allowedDiscriminators)
    )
      push({
        instructionIndex: idx,
        programId: ix.programId,
        account: "<instruction>",
        code: "unauthorized-discriminator",
        message: `Instruction ${String(idx)} discriminator is not allowlisted for ${ix.programId}`,
      });

    const allowedWritableSet =
      coreRule.allowedWritableAccounts === undefined
        ? undefined
        : new Set(coreRule.allowedWritableAccounts);
    const forbiddenWritableSet = new Set(
      coreRule.forbiddenWritableAccounts ?? []
    );
    const allowedSignerRoleSet =
      coreRule.allowedSignerRoles === undefined
        ? undefined
        : new Set(coreRule.allowedSignerRoles);
    const ixSignerPubkeys = new Set<string>();

    for (const acc of ix.accounts) {
      if (acc.isWritable) {
        if (
          forbiddenWritableSet.has(acc.pubkey) ||
          (allowedWritableSet !== undefined &&
            !allowedWritableSet.has(acc.pubkey))
        )
          push({
            instructionIndex: idx,
            programId: ix.programId,
            account: acc.pubkey,
            code: "unauthorized-writable-account",
            message: `Instruction ${String(idx)} requests unauthorized writable access to ${acc.pubkey}`,
          });
      }
      if (acc.isSigner) {
        ixSignerPubkeys.add(acc.pubkey);
        const role = pubkeyToRole.get(acc.pubkey);
        if (
          allowedSignerRoleSet !== undefined &&
          (role === undefined || !allowedSignerRoleSet.has(role))
        )
          push({
            instructionIndex: idx,
            programId: ix.programId,
            account: acc.pubkey,
            code: "unauthorized-signer",
            message: `Instruction ${String(idx)} signer ${acc.pubkey} role is not permitted for ${ix.programId}`,
          });
      }
    }
    for (const reqRole of coreRule.requiredSignerRoles ?? []) {
      const pinned = roleToPubkey.get(reqRole);
      if (pinned === undefined || !ixSignerPubkeys.has(pinned))
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: pinned ?? `<role:${reqRole}>`,
          code: "missing-required-signer",
          message: `Instruction ${String(idx)} for ${ix.programId} is missing required ${reqRole} signer`,
        });
    }
    const allowedCpiSet = new Set(coreRule.allowCpiPrograms ?? []);
    for (const cpi of ix.cpiProgramIds ?? [])
      if (!allowedCpiSet.has(cpi))
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: cpi,
          code: "unauthorized-cpi",
          message: `Instruction ${String(idx)} for ${ix.programId} executes unauthorized CPI to ${cpi}`,
        });
  }

  const cbPolicy = policy.computeBudget;
  if (
    cbPolicy.maxComputeBudgetInstructions !== undefined &&
    computeBudgetCount > cbPolicy.maxComputeBudgetInstructions
  )
    push({
      instructionIndex: -1,
      programId: computeBudgetProgramId,
      account: "<envelope>",
      code: "compute-budget-limit-exceeded",
      message: `ComputeBudget instruction count ${String(computeBudgetCount)} exceeds max ${String(cbPolicy.maxComputeBudgetInstructions)}`,
    });
  if (
    cbPolicy.requireExplicitComputeBudget === true &&
    (parsedCuLimit === undefined || parsedCuPrice === undefined)
  )
    push({
      instructionIndex: -1,
      programId: computeBudgetProgramId,
      account: "<envelope>",
      code: "missing-compute-budget-instruction",
      message:
        "Policy requires explicit SetComputeUnitLimit and SetComputeUnitPrice instructions",
    });

  const defaultCuLimit = Math.min(
    MAX_DEFAULT_CU,
    nonComputeBudgetCount * DEFAULT_CU_PER_INSTRUCTION
  );
  const effectiveCuLimit = parsedCuLimit ?? defaultCuLimit;
  const effectiveCuPrice = parsedCuPrice ?? 0n;

  if (
    envelope.declaredComputeUnitLimit !== undefined &&
    envelope.declaredComputeUnitLimit !== effectiveCuLimit
  )
    push({
      instructionIndex: -1,
      programId: computeBudgetProgramId,
      account: "<envelope>",
      code: "compute-budget-mismatch",
      message: `Declared computeUnitLimit ${String(envelope.declaredComputeUnitLimit)} does not match effective ${String(effectiveCuLimit)}`,
    });
  if (
    envelope.declaredComputeUnitPriceMicroLamports !== undefined &&
    BigInt(envelope.declaredComputeUnitPriceMicroLamports) !== effectiveCuPrice
  )
    push({
      instructionIndex: -1,
      programId: computeBudgetProgramId,
      account: "<envelope>",
      code: "compute-budget-mismatch",
      message: `Declared computeUnitPriceMicroLamports ${envelope.declaredComputeUnitPriceMicroLamports} does not match effective ${effectiveCuPrice.toString()}`,
    });

  if (effectiveCuLimit > cbPolicy.maxComputeUnitLimit)
    push({
      instructionIndex: -1,
      programId: computeBudgetProgramId,
      account: "<envelope>",
      code: "compute-unit-limit-exceeded",
      message: `Effective compute unit limit ${String(effectiveCuLimit)} exceeds cap ${String(cbPolicy.maxComputeUnitLimit)}`,
    });
  if (
    cbPolicy.minComputeUnitLimit !== undefined &&
    effectiveCuLimit < cbPolicy.minComputeUnitLimit
  )
    push({
      instructionIndex: -1,
      programId: computeBudgetProgramId,
      account: "<envelope>",
      code: "compute-unit-headroom-insufficient",
      message: `Effective compute unit limit ${String(effectiveCuLimit)} is below floor ${String(cbPolicy.minComputeUnitLimit)}`,
    });
  if (envelope.estimatedComputeUnits !== undefined) {
    const needed =
      envelope.estimatedComputeUnits + (cbPolicy.minHeadroomComputeUnits ?? 0);
    if (effectiveCuLimit < needed)
      push({
        instructionIndex: -1,
        programId: computeBudgetProgramId,
        account: "<envelope>",
        code: "compute-unit-headroom-insufficient",
        message: `Effective compute unit limit ${String(effectiveCuLimit)} is below required ${String(needed)} (estimate + headroom)`,
      });
  }

  const maxPrice = BigInt(cbPolicy.maxComputeUnitPriceMicroLamports);
  if (effectiveCuPrice > maxPrice)
    push({
      instructionIndex: -1,
      programId: computeBudgetProgramId,
      account: "<envelope>",
      code: "priority-fee-price-exceeded",
      message: `Compute unit price ${effectiveCuPrice.toString()} microLamports exceeds cap ${maxPrice.toString()}`,
    });

  const effectivePriorityFeeLamports =
    (BigInt(effectiveCuLimit) * effectiveCuPrice + 999_999n) / 1_000_000n;
  const maxPriorityFee = BigInt(cbPolicy.maxTotalPriorityFeeLamports);
  if (effectivePriorityFeeLamports > maxPriorityFee)
    push({
      instructionIndex: -1,
      programId: computeBudgetProgramId,
      account: "<envelope>",
      code: "priority-fee-cap-exceeded",
      message: `Effective priority fee ${effectivePriorityFeeLamports.toString()} lamports exceeds cap ${maxPriorityFee.toString()}`,
    });

  return buildVerdict({
    checkedInstructions: envelope.instructions.length,
    walletInjectedCount,
    effectiveComputeUnitLimit: effectiveCuLimit,
    effectiveComputeUnitPriceMicroLamports: effectiveCuPrice.toString(),
    effectivePriorityFeeLamports: effectivePriorityFeeLamports.toString(),
    findings,
  });
};

export const evaluateSolanaTxEnvelopeJson = (raw: string): SolanaTxVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return refuseInput(parsed.failure.message);
  const decoded = S.decodeUnknownResult(SolanaTxEnvelopeInput)(
    parsed.success,
    strict
  );
  return Result.isFailure(decoded)
    ? refuseInput(
        `Invalid Solana tx envelope input: ${decoded.failure.message}`
      )
    : evaluateSolanaTxEnvelope(decoded.success);
};
