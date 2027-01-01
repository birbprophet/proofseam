import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";

import {
  ATTACKER_WALLET,
  AUTHORITY_WALLET,
  type FaultCase,
  MINT_ADDR,
  OPTIONHOUSE_PROGRAM,
  ROGUE_PROGRAM,
  SPONSOR_WALLET,
  TOKEN_PROGRAM,
  USER_TOKEN_ATA,
  USER_WALLET,
} from "./fixtures.fake.ts";

export const CORE_FAULTS: ReadonlyArray<FaultCase> = [
  {
    name: "emptyTransaction",
    mutate: (i) => {
      const {
        declaredComputeUnitLimit: _a,
        declaredComputeUnitPriceMicroLamports: _b,
        estimatedComputeUnits: _c,
        ...envRest
      } = i.envelope;
      const { minComputeUnitLimit: _d, ...cbRest } = i.policy.computeBudget;
      return {
        ...i,
        envelope: {
          ...envRest,
          instructions: [],
        },
        policy: {
          ...i.policy,
          computeBudget: {
            ...cbRest,
            requireExplicitComputeBudget: false,
          },
        },
      };
    },
    expectedCodes: ["empty-transaction"],
  },
  {
    name: "unauthorizedProgram",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        instructions: [
          ...i.envelope.instructions,
          {
            programId: ROGUE_PROGRAM,
            accounts: [],
            dataHex: "deadbeef",
          },
        ],
      },
    }),
    expectedCodes: ["unauthorized-program"],
  },
  {
    name: "feePayerSubstituted",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        feePayer: USER_WALLET,
      },
    }),
    expectedCodes: ["fee-payer-mismatch"],
  },
  {
    name: "feePayerNotSigner",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        signers: [USER_WALLET],
        claimedSignerRoles: [{ role: "user", pubkey: USER_WALLET }],
      },
    }),
    expectedCodes: ["fee-payer-not-signer", "missing-required-signer"],
  },
  {
    name: "sponsorSubstitutedAsAtaPayer",
    mutate: (i) => {
      const { declaredAtaPayer: _a, ...envRest } = i.envelope;
      return {
        ...i,
        envelope: {
          ...envRest,
          instructions: [
            ...i.envelope.instructions.slice(0, 2),
            {
              programId: C.DEFAULT_ATA_PROGRAM_ID,
              accounts: [
                { pubkey: SPONSOR_WALLET, isSigner: true, isWritable: true },
                { pubkey: USER_TOKEN_ATA, isSigner: false, isWritable: true },
                { pubkey: USER_WALLET, isSigner: false, isWritable: false },
                { pubkey: MINT_ADDR, isSigner: false, isWritable: false },
              ],
              dataHex: "01",
              isAtaCreate: true,
            },
            ...Arr.filter(
              i.envelope.instructions.slice(2),
              (ix) => ix.programId !== C.DEFAULT_ATA_PROGRAM_ID
            ),
          ],
        },
      };
    },
    expectedCodes: [
      "missing-required-signer",
      "unauthorized-ata-payer",
      "unauthorized-signer",
      "unauthorized-writable-account",
    ],
  },
  {
    name: "signerIdentityMismatch3864",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        claimedSignerRoles: [
          { role: "sponsor", pubkey: SPONSOR_WALLET },
          { role: "user", pubkey: ATTACKER_WALLET },
        ],
      },
    }),
    expectedCodes: ["signer-identity-mismatch"],
  },
  {
    name: "unauthorizedExtraSigner",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        signers: [...i.envelope.signers, ATTACKER_WALLET],
      },
    }),
    expectedCodes: ["unauthorized-signer"],
  },
  {
    name: "undeclaredInstructionSigner",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        instructions: Arr.map(i.envelope.instructions, (ix) =>
          ix.programId !== OPTIONHOUSE_PROGRAM
            ? ix
            : {
                ...ix,
                accounts: [
                  ...ix.accounts,
                  {
                    pubkey: AUTHORITY_WALLET,
                    isSigner: true,
                    isWritable: false,
                  },
                ],
              }
        ),
      },
    }),
    expectedCodes: ["unauthorized-signer", "undeclared-instruction-signer"],
  },
  {
    name: "duplicateEnvelopeSigner",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        signers: [...i.envelope.signers, USER_WALLET],
      },
    }),
    expectedCodes: ["duplicate-signer"],
  },
  {
    name: "duplicatePolicyProgramRule",
    mutate: (i) => ({
      ...i,
      policy: {
        ...i.policy,
        allowedPrograms: [
          ...i.policy.allowedPrograms,
          Arr.getUnsafe(i.policy.allowedPrograms, 0),
        ],
      },
    }),
    expectedCodes: ["duplicate-program-rule"],
  },
  {
    name: "ambiguousProgramAllowlist",
    mutate: (i) => ({
      ...i,
      policy: {
        ...i.policy,
        allowedPrograms: [
          ...i.policy.allowedPrograms,
          { programId: ROGUE_PROGRAM },
        ],
        walletInjectionAllowlist: [
          ...i.policy.walletInjectionAllowlist,
          {
            programId: ROGUE_PROGRAM,
            allowedDiscriminators: ["04"],
            allowedPositions: "suffix",
            maxInstructions: 1,
            maxAccounts: 1,
          },
        ],
      },
    }),
    expectedCodes: ["ambiguous-program-allowlist"],
  },
  {
    name: "unauthorizedCoreDiscriminator",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        instructions: Arr.map(i.envelope.instructions, (ix) =>
          ix.programId === OPTIONHOUSE_PROGRAM
            ? { ...ix, dataHex: "ffeeddcc0011" }
            : ix
        ),
      },
    }),
    expectedCodes: ["unauthorized-discriminator"],
  },
  {
    name: "unauthorizedCoreWritableSponsor",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        instructions: Arr.map(i.envelope.instructions, (ix) =>
          ix.programId !== OPTIONHOUSE_PROGRAM
            ? ix
            : {
                ...ix,
                accounts: [
                  ...ix.accounts,
                  { pubkey: SPONSOR_WALLET, isSigner: false, isWritable: true },
                ],
              }
        ),
      },
    }),
    expectedCodes: ["unauthorized-writable-account"],
  },
  {
    name: "unauthorizedCoreCpi",
    mutate: (i) => ({
      ...i,
      envelope: {
        ...i.envelope,
        instructions: Arr.map(i.envelope.instructions, (ix) =>
          ix.programId === OPTIONHOUSE_PROGRAM
            ? { ...ix, cpiProgramIds: [TOKEN_PROGRAM, ROGUE_PROGRAM] }
            : ix
        ),
      },
    }),
    expectedCodes: ["unauthorized-cpi"],
  },
];
