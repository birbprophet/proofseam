import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";

import {
  type FaultCase,
  LIGHTHOUSE_PROGRAM,
  POOL_VAULT,
  setCuLimitHex,
  setCuPriceHex,
  TOKEN_PROGRAM,
  USER_TOKEN_ATA,
  USER_WALLET,
} from "./fixtures.fake.ts";

export const BUDGET_AND_INJECTION_FAULTS: ReadonlyArray<FaultCase> = [
  {
    name: "computeUnitLimitExceeded",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        declaredComputeUnitLimit: 600_000,
        instructions: Arr.map(i.envelope.instructions, (ix, idx) =>
          idx === 0 ? { ...ix, dataHex: setCuLimitHex(600_000) } : ix
        ),
      },
    }),
    expectedCodes: ["compute-unit-limit-exceeded"],
  },
  {
    name: "computeUnitHeadroomInsufficient",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        estimatedComputeUnits:
          (i.envelope.declaredComputeUnitLimit ?? 200_000) - 5_000,
      },
    }),
    expectedCodes: ["compute-unit-headroom-insufficient"],
  },
  {
    name: "priorityFeeTotalCapExceeded",
    mutate: (i) => ({
      ...i,
      policy: {
        ...i.policy,
        computeBudget: {
          ...i.policy.computeBudget,
          maxTotalPriorityFeeLamports: "1",
        },
      },
      envelope: {
        ...i.envelope,
        declaredComputeUnitPriceMicroLamports: "50000",
        instructions: Arr.map(i.envelope.instructions, (ix, idx) =>
          idx === 1 ? { ...ix, dataHex: setCuPriceHex(50_000n) } : ix
        ),
      },
    }),
    expectedCodes: ["priority-fee-cap-exceeded"],
  },
  {
    name: "computeBudgetSneakAccount",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        instructions: Arr.map(i.envelope.instructions, (ix, idx) =>
          idx === 0
            ? {
                ...ix,
                accounts: [
                  { pubkey: POOL_VAULT, isSigner: false, isWritable: true },
                ],
              }
            : ix
        ),
      },
    }),
    expectedCodes: ["compute-budget-account-escalation"],
  },
  {
    name: "phantomLighthouseSneakWritableVault3879",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        instructions: [
          ...Arr.filter(
            i.envelope.instructions,
            (ix) => ix.programId !== LIGHTHOUSE_PROGRAM
          ),
          {
            programId: LIGHTHOUSE_PROGRAM,
            accounts: [
              { pubkey: POOL_VAULT, isSigner: false, isWritable: false },
              { pubkey: POOL_VAULT, isSigner: false, isWritable: true },
            ],
            dataHex: "04000102",
          },
        ],
      },
    }),
    expectedCodes: ["wallet-injection-writable-escalation"],
  },
  {
    name: "phantomLighthouseSneakSigner3879",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        instructions: [
          ...Arr.filter(
            i.envelope.instructions,
            (ix) => ix.programId !== LIGHTHOUSE_PROGRAM
          ),
          {
            programId: LIGHTHOUSE_PROGRAM,
            accounts: [
              { pubkey: USER_WALLET, isSigner: true, isWritable: false },
            ],
            dataHex: "04000102",
          },
        ],
      },
    }),
    expectedCodes: ["wallet-injection-signer-escalation"],
  },
  {
    name: "phantomLighthouseSneakCpi3879",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        instructions: [
          ...Arr.filter(
            i.envelope.instructions,
            (ix) => ix.programId !== LIGHTHOUSE_PROGRAM
          ),
          {
            programId: LIGHTHOUSE_PROGRAM,
            accounts: [
              { pubkey: USER_TOKEN_ATA, isSigner: false, isWritable: false },
            ],
            dataHex: "04000102",
            cpiProgramIds: [TOKEN_PROGRAM],
          },
        ],
      },
    }),
    expectedCodes: ["wallet-injection-cpi-forbidden"],
  },
  {
    name: "phantomLighthousePositionViolation3879",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        instructions: [
          {
            programId: LIGHTHOUSE_PROGRAM,
            accounts: [
              { pubkey: USER_TOKEN_ATA, isSigner: false, isWritable: false },
            ],
            dataHex: "04000102",
          },
          ...Arr.filter(
            i.envelope.instructions,
            (ix) => ix.programId !== LIGHTHOUSE_PROGRAM
          ),
        ],
      },
    }),
    expectedCodes: ["wallet-injection-position-violation"],
  },
  {
    name: "phantomLighthouseDiscriminatorViolation3879",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        instructions: [
          ...Arr.filter(
            i.envelope.instructions,
            (ix) => ix.programId !== LIGHTHOUSE_PROGRAM
          ),
          {
            programId: LIGHTHOUSE_PROGRAM,
            accounts: [
              { pubkey: USER_TOKEN_ATA, isSigner: false, isWritable: false },
            ],
            dataHex: "99000102",
          },
        ],
      },
    }),
    expectedCodes: ["wallet-injection-discriminator-violation"],
  },
  {
    name: "walletInjectionOnlyNoCoreInstruction",
    mutate: (i) => {
      const { declaredAtaPayer: _a, ...envRest } = i.envelope;
      return {
        ...i,
        envelope: {
          ...envRest,
          instructions: [
            ...i.envelope.instructions.slice(0, 2),
            {
              programId: LIGHTHOUSE_PROGRAM,
              accounts: [
                { pubkey: USER_TOKEN_ATA, isSigner: false, isWritable: false },
              ],
              dataHex: "04000102",
            },
          ],
        },
      };
    },
    expectedCodes: ["no-core-instruction"],
  },
  {
    name: "zeroComputeUnitLimitInstruction",
    mutate: (i) => {
      const {
        declaredComputeUnitLimit: _a,
        estimatedComputeUnits: _b,
        ...envRest
      } = i.envelope;
      const { minComputeUnitLimit: _c, ...cbRest } = i.policy.computeBudget;
      return {
        ...i,
        policy: {
          ...i.policy,
          computeBudget: {
            ...cbRest,
            maxComputeUnitLimit: 1_400_000,
            requireExplicitComputeBudget: false,
          },
        },
        envelope: {
          ...envRest,
          instructions: Arr.map(i.envelope.instructions, (ix, idx) =>
            idx === 0 ? { ...ix, dataHex: setCuLimitHex(0) } : ix
          ),
        },
      };
    },
    expectedCodes: ["invalid-compute-budget-instruction"],
  },
  {
    name: "duplicateSignerRoleInPolicy",
    mutate: (i) => ({
      ...i,
      policy: {
        ...i.policy,
        signerRoles: [
          ...i.policy.signerRoles,
          { role: "user", pubkey: USER_WALLET },
        ],
      },
    }),
    expectedCodes: ["duplicate-signer-role"],
  },
  {
    name: "computeBudgetAllowedProgramDiscriminatorBypass",
    mutate: (i) => ({
      ...i,
      policy: {
        ...i.policy,
        walletInjectionAllowlist: Arr.filter(
          i.policy.walletInjectionAllowlist,
          (r) => r.programId !== C.DEFAULT_COMPUTE_BUDGET_PROGRAM_ID
        ),
        allowedPrograms: [
          ...i.policy.allowedPrograms,
          {
            programId: C.DEFAULT_COMPUTE_BUDGET_PROGRAM_ID,
            allowedDiscriminators: ["02"],
            maxInstructions: 2,
            maxAccounts: 0,
          },
        ],
      },
    }),
    expectedCodes: ["unauthorized-discriminator"],
  },
  {
    name: "computeBudgetAllowedProgramMaxInstructionsExceeded",
    mutate: (i) => ({
      ...i,
      policy: {
        ...i.policy,
        walletInjectionAllowlist: Arr.filter(
          i.policy.walletInjectionAllowlist,
          (r) => r.programId !== C.DEFAULT_COMPUTE_BUDGET_PROGRAM_ID
        ),
        allowedPrograms: [
          ...i.policy.allowedPrograms,
          {
            programId: C.DEFAULT_COMPUTE_BUDGET_PROGRAM_ID,
            allowedDiscriminators: ["02", "03"],
            maxInstructions: 1,
            maxAccounts: 0,
          },
        ],
      },
    }),
    expectedCodes: ["program-instruction-limit-exceeded"],
  },
  {
    name: "computeBudgetAllowedProgramStillEnforcesSemanticAndAccountRules",
    mutate: (i) => ({
      ...i,
      policy: {
        ...i.policy,
        walletInjectionAllowlist: Arr.filter(
          i.policy.walletInjectionAllowlist,
          (r) => r.programId !== C.DEFAULT_COMPUTE_BUDGET_PROGRAM_ID
        ),
        allowedPrograms: [
          ...i.policy.allowedPrograms,
          {
            programId: C.DEFAULT_COMPUTE_BUDGET_PROGRAM_ID,
            allowedDiscriminators: ["02", "03"],
            maxInstructions: 2,
            maxAccounts: 0,
            forbiddenWritableAccounts: [POOL_VAULT],
          },
        ],
        computeBudget: {
          ...i.policy.computeBudget,
          maxTotalPriorityFeeLamports: "1",
        },
      },
      envelope: {
        ...i.envelope,
        declaredComputeUnitPriceMicroLamports: "50000",
        instructions: Arr.map(i.envelope.instructions, (ix, idx) => {
          if (idx === 0)
            return {
              ...ix,
              accounts: [
                { pubkey: POOL_VAULT, isSigner: false, isWritable: true },
              ],
            };
          if (idx === 1) return { ...ix, dataHex: setCuPriceHex(50_000n) };
          return ix;
        }),
      },
    }),
    expectedCodes: [
      "compute-budget-account-escalation",
      "priority-fee-cap-exceeded",
      "program-account-limit-exceeded",
      "unauthorized-writable-account",
    ],
  },
];
