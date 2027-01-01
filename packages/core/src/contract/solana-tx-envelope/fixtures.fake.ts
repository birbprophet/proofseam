import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import type { Tape } from "../../tape-replay.fake.ts";

export type Input = C.SolanaTxEnvelopeInput;
type Code = C.SolanaTxViolationCode;

export interface FaultCase {
  readonly name: string;
  readonly mutate: (input: Input) => Input;
  readonly expectedCodes: ReadonlyArray<Code>;
}

export const OPTIONHOUSE_PROGRAM =
  "oPH1111111111111111111111111111111111111111";
export const LIGHTHOUSE_PROGRAM = "L2TExMFKdjpN9kozasaurPirfHy9P8sbXoAN1qA3S95";
export const ROGUE_PROGRAM = "Rogue11111111111111111111111111111111111111";
export const TOKEN_PROGRAM = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";

export const USER_WALLET = "User111111111111111111111111111111111111111";
export const SPONSOR_WALLET = "Spon111111111111111111111111111111111111111";
export const AUTHORITY_WALLET = "Auth111111111111111111111111111111111111111";
export const ATTACKER_WALLET = "Ev1L111111111111111111111111111111111111111";
export const POOL_VAULT = "VauL111111111111111111111111111111111111111";
export const USER_TOKEN_ATA = "AtA1111111111111111111111111111111111111111";
export const MINT_ADDR = "Mint111111111111111111111111111111111111111";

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

export const setCuLimitHex = (limit: number): string =>
  `02${encodeU32LE(limit)}`;
export const setCuPriceHex = (price: bigint): string =>
  `03${encodeU64LE(price)}`;

export const evaluateChecked = (input: Input): C.SolanaTxVerdict => {
  const v = C.evaluateSolanaTxEnvelope(input);
  const json = S.encodeSync(S.fromJsonString(C.SolanaTxEnvelopeInput))(input);
  assert.deepStrictEqual(C.evaluateSolanaTxEnvelopeJson(json), v);
  assert.isTrue(Result.isSuccess(S.decodeResult(C.SolanaTxVerdict)(v)));
  assert.strictEqual(v.accepted, v.findings.length === 0);
  return v;
};

export const codesOf = (v: C.SolanaTxVerdict): ReadonlyArray<Code> =>
  Arr.sort(Arr.dedupe(Arr.map(v.findings, (f) => f.code)), Order.String);

export const genValidInput = (t: Tape): Input => {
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

export const MALFORMED_JSON: ReadonlyArray<(raw: string) => string> = [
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
