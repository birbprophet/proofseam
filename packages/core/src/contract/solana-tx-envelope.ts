import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { solanaTxCheckOps } from "./solana-tx-envelope-checks.ts";
import {
  AllowedProgramRule,
  ClaimedSignerRole,
  ComputeBudgetPolicy,
  DEFAULT_ATA_PROGRAM_ID,
  DEFAULT_COMPUTE_BUDGET_PROGRAM_ID,
  ProtectedAccountKind,
  ProtectedAccountSpec,
  SignerRoleBinding,
  SOLANA_TX_ENVELOPE_SCHEMA_VERSION,
  SolanaAccountMeta,
  SolanaInstruction,
  SolanaPubkey,
  SolanaSignerRole,
  SolanaTxEnvelope,
  SolanaTxEnvelopeInput,
  SolanaTxFinding,
  SolanaTxPolicy,
  solanaTxSchemaOps,
  SolanaTxVerdict,
  SolanaTxViolationCode,
  WalletInjectionPosition,
  WalletInjectionRule,
} from "./solana-tx-envelope-schema.ts";
import { parseStrictJson } from "./strict-json.ts";
import { strict } from "./text.ts";

export {
  AllowedProgramRule,
  ClaimedSignerRole,
  ComputeBudgetPolicy,
  DEFAULT_ATA_PROGRAM_ID,
  DEFAULT_COMPUTE_BUDGET_PROGRAM_ID,
  ProtectedAccountKind,
  ProtectedAccountSpec,
  SignerRoleBinding,
  SOLANA_TX_ENVELOPE_SCHEMA_VERSION,
  SolanaAccountMeta,
  SolanaInstruction,
  SolanaPubkey,
  SolanaSignerRole,
  SolanaTxEnvelope,
  SolanaTxEnvelopeInput,
  SolanaTxFinding,
  SolanaTxPolicy,
  SolanaTxVerdict,
  SolanaTxViolationCode,
  WalletInjectionPosition,
  WalletInjectionRule,
};

const DEFAULT_CU_PER_INSTRUCTION = 200_000;
const MAX_DEFAULT_CU = 1_400_000;

export const evaluateSolanaTxEnvelope = (
  raw: SolanaTxEnvelopeInput
): SolanaTxVerdict => {
  const decoded = S.decodeResult(SolanaTxEnvelopeInput)(raw, strict);
  if (Result.isFailure(decoded))
    return solanaTxSchemaOps.refuseInput(decoded.failure.message);
  const { policy, envelope } = decoded.success;
  const findings: Array<SolanaTxFinding> = [];
  const push = (f: SolanaTxFinding) => {
    findings.push(f);
  };

  const {
    computeBudgetProgramId,
    ataProgramId,
    allowedProgramMap,
    walletRuleMap,
    roleToPubkey,
    pubkeyToRole,
    allowedAtaPayerSet,
    protectedMap,
  } = solanaTxCheckOps.indexPolicy(policy, push);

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
  const cbState = {
    computeBudgetCount: 0,
    walletInjectedCount: 0,
    parsedCuLimit: undefined as number | undefined,
    parsedCuPrice: undefined as bigint | undefined,
  };
  let nonComputeBudgetCount = 0;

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
      solanaTxCheckOps.checkComputeBudgetIx({
        idx,
        ix,
        walletRule,
        walletCounts,
        firstCoreIdx,
        lastCoreIdx,
        state: cbState,
        push,
      });
      if (coreRule === undefined) continue;
    }

    if (!isCb) nonComputeBudgetCount += 1;

    if (!isCb && walletRule !== undefined) {
      cbState.walletInjectedCount += 1;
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
        !solanaTxSchemaOps.matchesAnyDiscriminator(
          ix.dataHex,
          walletRule.allowedDiscriminators
        )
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

    solanaTxCheckOps.checkCoreIx({
      idx,
      ix,
      coreRule,
      coreCounts,
      pubkeyToRole,
      roleToPubkey,
      push,
    });
  }

  const cbPolicy = policy.computeBudget;
  if (
    cbPolicy.maxComputeBudgetInstructions !== undefined &&
    cbState.computeBudgetCount > cbPolicy.maxComputeBudgetInstructions
  )
    push({
      instructionIndex: -1,
      programId: computeBudgetProgramId,
      account: "<envelope>",
      code: "compute-budget-limit-exceeded",
      message: `ComputeBudget instruction count ${String(cbState.computeBudgetCount)} exceeds max ${String(cbPolicy.maxComputeBudgetInstructions)}`,
    });
  if (
    cbPolicy.requireExplicitComputeBudget === true &&
    (cbState.parsedCuLimit === undefined || cbState.parsedCuPrice === undefined)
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
  const effectiveCuLimit = cbState.parsedCuLimit ?? defaultCuLimit;
  const effectiveCuPrice = cbState.parsedCuPrice ?? 0n;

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

  return solanaTxSchemaOps.buildVerdict({
    checkedInstructions: envelope.instructions.length,
    walletInjectedCount: cbState.walletInjectedCount,
    effectiveComputeUnitLimit: effectiveCuLimit,
    effectiveComputeUnitPriceMicroLamports: effectiveCuPrice.toString(),
    effectivePriorityFeeLamports: effectivePriorityFeeLamports.toString(),
    findings,
  });
};

export const evaluateSolanaTxEnvelopeJson = (raw: string): SolanaTxVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return solanaTxSchemaOps.refuseInput(parsed.failure.message);
  const decoded = S.decodeUnknownResult(SolanaTxEnvelopeInput)(
    parsed.success,
    strict
  );
  return Result.isFailure(decoded)
    ? solanaTxSchemaOps.refuseInput(
        `Invalid Solana tx envelope input: ${decoded.failure.message}`
      )
    : evaluateSolanaTxEnvelope(decoded.success);
};
