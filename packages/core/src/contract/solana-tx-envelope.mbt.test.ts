import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkTapeRuns, type Tape } from "../tape-replay.fake.ts";

type Input = C.SolanaTxEnvelopeInput;
type Code = C.SolanaTxViolationCode;

const OPTIONHOUSE_PROGRAM = "oPH1111111111111111111111111111111111111111";
const LIGHTHOUSE_PROGRAM = "L2TExMFKdjpN9kozasaurPirfHy9P8sbXoAN1qA3S95";
const ROGUE_PROGRAM = "Rogue11111111111111111111111111111111111111";
const TOKEN_PROGRAM = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";

const USER_WALLET = "User111111111111111111111111111111111111111";
const SPONSOR_WALLET = "Spon111111111111111111111111111111111111111";
const AUTHORITY_WALLET = "Auth111111111111111111111111111111111111111";
const ATTACKER_WALLET = "Ev1L111111111111111111111111111111111111111";
const POOL_VAULT = "VauL111111111111111111111111111111111111111";
const USER_TOKEN_ATA = "AtA1111111111111111111111111111111111111111";
const MINT_ADDR = "Mint111111111111111111111111111111111111111";

const encodeU32LE = (n: number): string => {
  let out = "";
  let v = n >>> 0;
  for (let i = 0; i < 4; i += 1) {
    out += Str.padStart(2, "0")((v & 0xff).toString(16));
    v >>>= 8;
  }
  return out;
};

const encodeU64LE = (n: bigint): string => {
  let out = "";
  let v = n;
  for (let i = 0; i < 8; i += 1) {
    out += Str.padStart(2, "0")(Number(v & 0xffn).toString(16));
    v >>= 8n;
  }
  return out;
};

const setCuLimitHex = (limit: number): string => `02${encodeU32LE(limit)}`;
const setCuPriceHex = (price: bigint): string => `03${encodeU64LE(price)}`;

const evaluateChecked = (input: Input): C.SolanaTxVerdict => {
  const v = C.evaluateSolanaTxEnvelope(input);
  const json = S.encodeSync(S.fromJsonString(C.SolanaTxEnvelopeInput))(input);
  assert.deepStrictEqual(C.evaluateSolanaTxEnvelopeJson(json), v);
  assert.isTrue(Result.isSuccess(S.decodeResult(C.SolanaTxVerdict)(v)));
  assert.strictEqual(v.accepted, v.findings.length === 0);
  return v;
};

const codesOf = (v: C.SolanaTxVerdict): ReadonlyArray<Code> =>
  Arr.sort(Arr.dedupe(Arr.map(v.findings, (f) => f.code)), Order.String);

const genValidInput = (t: Tape): Input => {
  const cuLimit = 200_000 + t.int(0, 200_000);
  const cuPrice = BigInt(t.int(1_000, 100_000));
  const includeAta = t.int(0, 1) === 1;
  const includeLighthouse = t.int(0, 1) === 1;
  const estimatedCu = cuLimit - t.int(25_000, 50_000);

  const policy: C.SolanaTxPolicy = {
    expectedFeePayer: SPONSOR_WALLET,
    allowedAtaPayers: [USER_WALLET],
    signerRoles: [
      { role: "user", pubkey: USER_WALLET, required: true },
      { role: "sponsor", pubkey: SPONSOR_WALLET, required: true },
      { role: "authority", pubkey: AUTHORITY_WALLET },
    ],
    protectedAccounts: [
      { pubkey: POOL_VAULT, kind: "vault" },
      { pubkey: USER_TOKEN_ATA, kind: "user-token" },
      { pubkey: SPONSOR_WALLET, kind: "sponsor" },
    ],
    allowedPrograms: [
      {
        programId: OPTIONHOUSE_PROGRAM,
        allowedDiscriminators: ["a1b2c3d4", "01020304"],
        maxInstructions: 2,
        maxAccounts: 6,
        allowedWritableAccounts: [USER_WALLET, POOL_VAULT, USER_TOKEN_ATA],
        forbiddenWritableAccounts: [SPONSOR_WALLET],
        requiredSignerRoles: ["user"],
        allowedSignerRoles: ["user", "sponsor"],
        allowCpiPrograms: [TOKEN_PROGRAM],
      },
      {
        programId: C.DEFAULT_ATA_PROGRAM_ID,
        maxInstructions: 1,
        maxAccounts: 6,
        allowedWritableAccounts: [USER_WALLET, USER_TOKEN_ATA],
        requiredSignerRoles: ["user"],
        allowedSignerRoles: ["user"],
      },
    ],
    walletInjectionAllowlist: [
      {
        programId: LIGHTHOUSE_PROGRAM,
        allowedDiscriminators: ["04", "05"],
        allowedPositions: "suffix",
        maxInstructions: 2,
        maxAccounts: 2,
      },
      {
        programId: C.DEFAULT_COMPUTE_BUDGET_PROGRAM_ID,
        allowedDiscriminators: ["02", "03"],
        allowedPositions: "prefix",
        maxInstructions: 2,
        maxAccounts: 0,
      },
    ],
    computeBudget: {
      minComputeUnitLimit: 100_000,
      maxComputeUnitLimit: 500_000,
      minHeadroomComputeUnits: 20_000,
      maxComputeUnitPriceMicroLamports: "200000",
      maxTotalPriorityFeeLamports: "100000",
      maxComputeBudgetInstructions: 2,
      requireExplicitComputeBudget: true,
    },
  };

  const instructions: Array<C.SolanaInstruction> = [
    {
      programId: C.DEFAULT_COMPUTE_BUDGET_PROGRAM_ID,
      accounts: [],
      dataHex: setCuLimitHex(cuLimit),
    },
    {
      programId: C.DEFAULT_COMPUTE_BUDGET_PROGRAM_ID,
      accounts: [],
      dataHex: setCuPriceHex(cuPrice),
    },
  ];

  if (includeAta) {
    instructions.push({
      programId: C.DEFAULT_ATA_PROGRAM_ID,
      accounts: [
        { pubkey: USER_WALLET, isSigner: true, isWritable: true },
        { pubkey: USER_TOKEN_ATA, isSigner: false, isWritable: true },
        { pubkey: USER_WALLET, isSigner: false, isWritable: false },
        { pubkey: MINT_ADDR, isSigner: false, isWritable: false },
      ],
      dataHex: "01",
      isAtaCreate: true,
    });
  }

  instructions.push({
    programId: OPTIONHOUSE_PROGRAM,
    accounts: [
      { pubkey: USER_WALLET, isSigner: true, isWritable: true },
      { pubkey: POOL_VAULT, isSigner: false, isWritable: true },
      { pubkey: USER_TOKEN_ATA, isSigner: false, isWritable: true },
    ],
    dataHex: "a1b2c3d4deadbeef",
    cpiProgramIds: [TOKEN_PROGRAM],
  });

  if (includeLighthouse) {
    instructions.push({
      programId: LIGHTHOUSE_PROGRAM,
      accounts: [
        { pubkey: USER_TOKEN_ATA, isSigner: false, isWritable: false },
      ],
      dataHex: "0400010203",
    });
  }

  return {
    schemaVersion: C.SOLANA_TX_ENVELOPE_SCHEMA_VERSION,
    policy,
    envelope: {
      feePayer: SPONSOR_WALLET,
      signers: [SPONSOR_WALLET, USER_WALLET],
      claimedSignerRoles: [
        { role: "sponsor", pubkey: SPONSOR_WALLET },
        { role: "user", pubkey: USER_WALLET },
      ],
      ...(includeAta ? { declaredAtaPayer: USER_WALLET } : {}),
      estimatedComputeUnits: estimatedCu,
      declaredComputeUnitLimit: cuLimit,
      declaredComputeUnitPriceMicroLamports: cuPrice.toString(),
      instructions,
    },
  };
};

interface FaultCase {
  readonly name: string;
  readonly mutate: (input: Input) => Input;
  readonly expectedCodes: ReadonlyArray<Code>;
}

const FAULTS: ReadonlyArray<FaultCase> = [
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

const MALFORMED_JSON: ReadonlyArray<(raw: string) => string> = [
  () => "",
  () => "{",
  (s) =>
    Str.replace(
      '"schemaVersion":',
      '"schemaVersion":"bad","schemaVersion":'
    )(s),
  (s) => `${Str.slice(0, -1)(s)},"rogueField":1}`,
  (s) => Str.replace(USER_WALLET, "0OIlInvalidBase58Key")(s),
];

describe("Solana Transaction Envelope & Wallet-Injection Allowlist MBT", () => {
  it.effect(
    "accepts valid allowlisted envelopes with pinned signers, headroom, and readonly Lighthouse suffix",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0286_3001,
          runs: 40,
          gen: genValidInput,
          prop: (input) =>
            Effect.sync(() => {
              const v1 = evaluateChecked(input);
              assert.isTrue(v1.accepted, JSON.stringify(v1.findings));
              assert.strictEqual(
                v1.checkedInstructions,
                input.envelope.instructions.length
              );
              const expectedFee =
                (BigInt(v1.effectiveComputeUnitLimit ?? 0) *
                  BigInt(v1.effectiveComputeUnitPriceMicroLamports ?? "0") +
                  999_999n) /
                1_000_000n;
              assert.strictEqual(
                v1.effectivePriorityFeeLamports,
                expectedFee.toString()
              );
              const permuted: Input = {
                ...input,
                policy: {
                  ...input.policy,
                  signerRoles: [...input.policy.signerRoles].reverse(),
                  protectedAccounts: [
                    ...input.policy.protectedAccounts,
                  ].reverse(),
                  allowedPrograms: [...input.policy.allowedPrograms].reverse(),
                  walletInjectionAllowlist: [
                    ...input.policy.walletInjectionAllowlist,
                  ].reverse(),
                },
                envelope: {
                  ...input.envelope,
                  signers: [...input.envelope.signers].reverse(),
                  ...(input.envelope.claimedSignerRoles === undefined
                    ? {}
                    : {
                        claimedSignerRoles: [
                          ...input.envelope.claimedSignerRoles,
                        ].reverse(),
                      }),
                },
              };
              const v2 = evaluateChecked(permuted);
              assert.deepStrictEqual(v1, v2);
              const cbInAllowed: Input = {
                ...input,
                policy: {
                  ...input.policy,
                  walletInjectionAllowlist: Arr.filter(
                    input.policy.walletInjectionAllowlist,
                    (r) => r.programId !== C.DEFAULT_COMPUTE_BUDGET_PROGRAM_ID
                  ),
                  allowedPrograms: [
                    ...input.policy.allowedPrograms,
                    {
                      programId: C.DEFAULT_COMPUTE_BUDGET_PROGRAM_ID,
                      allowedDiscriminators: ["02", "03"],
                      maxInstructions: 2,
                      maxAccounts: 0,
                    },
                  ],
                },
              };
              const v3 = evaluateChecked(cbInAllowed);
              assert.isTrue(v3.accepted, JSON.stringify(v3.findings));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "fails closed with exact witnesses across program, payer, signer, compute-budget, and wallet-injection faults",
    () =>
      checkTapeRuns({
        seed: 0x0286_3002,
        runs: FAULTS.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          input: genValidInput(t),
          fault: Arr.getUnsafe(FAULTS, run % FAULTS.length),
        }),
        prop: ({ input, fault }) =>
          Effect.sync(() => {
            const v = evaluateChecked(fault.mutate(input));
            assert.isFalse(
              v.accepted,
              `fault ${fault.name} was unexpectedly accepted`
            );
            assert.deepStrictEqual(
              codesOf(v),
              Arr.sort([...fault.expectedCodes], Order.String),
              `fault ${fault.name}: ${JSON.stringify(v.findings)}`
            );
            for (const f of v.findings) {
              assert.isAbove(f.programId.length, 0);
              assert.isAbove(f.account.length, 0);
              assert.isAbove(f.message.length, 0);
            }
          }),
      }),
    30_000
  );

  it.effect(
    "refuses malformed, duplicate-key, excess-property, and invalid Base58 JSON envelopes",
    () =>
      checkTapeRuns({
        seed: 0x0286_3003,
        runs: MALFORMED_JSON.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          input: genValidInput(t),
          corrupt: Arr.getUnsafe(MALFORMED_JSON, run % MALFORMED_JSON.length),
        }),
        prop: ({ input, corrupt }) =>
          Effect.sync(() => {
            const v = C.evaluateSolanaTxEnvelopeJson(
              corrupt(JSON.stringify(input))
            );
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
          }),
      }),
    30_000
  );
});
