import * as Str from "effect/String";

import {
  type AllowedProgramRule,
  DEFAULT_ATA_PROGRAM_ID,
  DEFAULT_COMPUTE_BUDGET_PROGRAM_ID,
  type ProtectedAccountKind,
  type SolanaInstruction,
  type SolanaSignerRole,
  type SolanaTxFinding,
  type SolanaTxPolicy,
  solanaTxSchemaOps,
  type WalletInjectionRule,
} from "./solana-tx-envelope-schema.ts";

const MAX_HEAP_FRAME_BYTES = 262_144;

const indexPolicy = (
  policy: SolanaTxPolicy,
  push: (f: SolanaTxFinding) => void
) => {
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

  return {
    computeBudgetProgramId,
    ataProgramId,
    allowedProgramMap,
    walletRuleMap,
    roleToPubkey,
    pubkeyToRole,
    allowedAtaPayerSet,
    protectedMap,
  };
};

interface ComputeBudgetState {
  computeBudgetCount: number;
  walletInjectedCount: number;
  parsedCuLimit: number | undefined;
  parsedCuPrice: bigint | undefined;
}

const checkComputeBudgetIx = (i: {
  readonly idx: number;
  readonly ix: SolanaInstruction;
  readonly walletRule: WalletInjectionRule | undefined;
  readonly walletCounts: Map<string, number>;
  readonly firstCoreIdx: number;
  readonly lastCoreIdx: number;
  readonly state: ComputeBudgetState;
  readonly push: (f: SolanaTxFinding) => void;
}) => {
  const {
    idx,
    ix,
    walletRule,
    walletCounts,
    firstCoreIdx,
    lastCoreIdx,
    state,
    push,
  } = i;
  state.computeBudgetCount += 1;
  if (walletRule !== undefined) state.walletInjectedCount += 1;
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
    const tag = solanaTxSchemaOps.readByte(ix.dataHex, 0);
    if (tag === 0x02) {
      if (byteLen !== 5 || solanaTxSchemaOps.readU32LE(ix.dataHex, 1) === 0)
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: "<instruction>",
          code: "invalid-compute-budget-instruction",
          message: `SetComputeUnitLimit instruction ${String(idx)} must be 5 bytes with positive CU limit`,
        });
      else if (state.parsedCuLimit !== undefined)
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: "<instruction>",
          code: "duplicate-compute-budget-instruction",
          message: `Duplicate SetComputeUnitLimit instruction at index ${String(idx)}`,
        });
      else state.parsedCuLimit = solanaTxSchemaOps.readU32LE(ix.dataHex, 1);
    } else if (tag === 0x03) {
      if (byteLen !== 9)
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: "<instruction>",
          code: "invalid-compute-budget-instruction",
          message: `SetComputeUnitPrice instruction ${String(idx)} must be 9 bytes`,
        });
      else if (state.parsedCuPrice !== undefined)
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: "<instruction>",
          code: "duplicate-compute-budget-instruction",
          message: `Duplicate SetComputeUnitPrice instruction at index ${String(idx)}`,
        });
      else state.parsedCuPrice = solanaTxSchemaOps.readU64LE(ix.dataHex, 1);
    } else if (tag === 0x01) {
      if (
        byteLen !== 5 ||
        solanaTxSchemaOps.readU32LE(ix.dataHex, 1) > MAX_HEAP_FRAME_BYTES
      )
        push({
          instructionIndex: idx,
          programId: ix.programId,
          account: "<instruction>",
          code: "invalid-compute-budget-instruction",
          message: `Invalid RequestHeapFrame instruction at index ${String(idx)}`,
        });
    } else if (tag === 0x04) {
      if (byteLen !== 5 || solanaTxSchemaOps.readU32LE(ix.dataHex, 1) === 0)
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
  }
};

const checkCoreIx = (i: {
  readonly idx: number;
  readonly ix: SolanaInstruction;
  readonly coreRule: AllowedProgramRule;
  readonly coreCounts: Map<string, number>;
  readonly pubkeyToRole: Map<string, SolanaSignerRole>;
  readonly roleToPubkey: Map<SolanaSignerRole, string>;
  readonly push: (f: SolanaTxFinding) => void;
}) => {
  const { idx, ix, coreRule, coreCounts, pubkeyToRole, roleToPubkey, push } = i;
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
    !solanaTxSchemaOps.matchesAnyDiscriminator(
      ix.dataHex,
      coreRule.allowedDiscriminators
    )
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
};

export const solanaTxCheckOps = {
  indexPolicy,
  checkComputeBudgetIx,
  checkCoreIx,
};
