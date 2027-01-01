import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import type { Tape } from "../../tape-replay.fake.ts";

export type Input = C.AbiSchemaDigestInput;
export type Code = C.AbiSchemaViolationCode;

const TARGET_TEMPLATES = [
  {
    target: "lean",
    artifact: "optionhouse-abi.json",
    kind: "lean-json" as const,
  },
  {
    target: "sbpf",
    artifact: "optionhouse.so",
    kind: "sbpf-elf" as const,
  },
  {
    target: "rust-wasm",
    artifact: "clonkers_core.wasm",
    kind: "rust-wasm" as const,
  },
  {
    target: "ts",
    artifact: "abi-schema.ts",
    kind: "ts-schema" as const,
  },
] as const;

export const digest = (s: string) => C.sha256Digest(s);

const utf8Hex = (s: string): string => {
  const bytes = new TextEncoder().encode(s);
  let out = "";
  for (const b of bytes) out += Str.padStart(2, "0")(b.toString(16));
  return out;
};

const genCanonical = (t: Tape): C.AbiCanonicalSpec => {
  const baseErr = 6000 + t.int(0, 500);
  const ver = t.int(1, 5);
  const minStake = BigInt(t.int(1, 500)) * 1_000_000n;
  const maxStake = minStake + BigInt(t.int(10, 999)) * 10_000_000_000_000_000n;
  return {
    structs: [
      {
        name: "PoolAccount",
        discriminatorHex: "a1b2c3d4e5f60708",
        totalSize: 56,
        align: 8,
        fields: [
          {
            name: "version",
            typeName: "u8",
            offset: 0,
            size: 1,
            align: 1,
            signedness: "unsigned",
            endianness: "none",
          },
          {
            name: "bump",
            typeName: "u8",
            offset: 1,
            size: 1,
            align: 1,
            signedness: "unsigned",
            endianness: "none",
          },
          {
            name: "feeBps",
            typeName: "u16",
            offset: 2,
            size: 2,
            align: 2,
            signedness: "unsigned",
            endianness: "little",
          },
          {
            name: "flags",
            typeName: "u32",
            offset: 4,
            size: 4,
            align: 4,
            signedness: "unsigned",
            endianness: "little",
          },
          {
            name: "vault",
            typeName: "u64",
            offset: 8,
            size: 8,
            align: 8,
            signedness: "unsigned",
            endianness: "little",
          },
          {
            name: "hardReserve",
            typeName: "u128",
            offset: 16,
            size: 16,
            align: 8,
            signedness: "unsigned",
            endianness: "little",
          },
          {
            name: "owed",
            typeName: "u128",
            offset: 32,
            size: 16,
            align: 8,
            signedness: "unsigned",
            endianness: "little",
          },
          {
            name: "netPnl",
            typeName: "i64",
            offset: 48,
            size: 8,
            align: 8,
            signedness: "signed",
            endianness: "little",
          },
        ],
      },
      {
        name: "OrderTicket",
        totalSize: 40,
        align: 8,
        fields: [
          {
            name: "owner",
            typeName: "[u8; 32]",
            offset: 0,
            size: 32,
            align: 1,
            signedness: "none",
            endianness: "none",
          },
          {
            name: "stake",
            typeName: "u64",
            offset: 32,
            size: 8,
            align: 8,
            signedness: "unsigned",
            endianness: "little",
          },
        ],
      },
    ],
    errorCodes: [
      { name: "InsufficientVault", code: baseErr },
      { name: "ReserveDominanceBreach", code: baseErr + 1 },
      { name: "OutflowCapExceeded", code: baseErr + 2 },
    ],
    domainTags: [
      {
        name: "ORDER_SIGN_V1",
        tag: `OPH:ORDER:V${String(ver)}`,
        tagHex: utf8Hex(`OPH:ORDER:V${String(ver)}`),
      },
      {
        name: "SETTLEMENT_ATTEST_V1",
        tag: `OPH:SETTLE:V${String(ver)}`,
      },
    ],
    configBounds: [
      {
        config: "PoolConfig",
        version: ver,
        field: "minStakeMinor",
        min: minStake.toString(),
        max: maxStake.toString(),
        scale: 0,
      },
      {
        config: "AssetConfig",
        version: ver,
        field: "maxSlippageRate",
        min: "0.0001",
        max: "0.0500",
        scale: 4,
      },
      {
        config: "RuleConfig",
        version: ver,
        field: "maxLeverageBps",
        min: "10000",
        max: "500000",
        scale: 0,
      },
    ],
  };
};

export const genValidInput = (t: Tape): Input => {
  const count = t.int(2, TARGET_TEMPLATES.length);
  const chosen = TARGET_TEMPLATES.slice(0, count);
  const canonical = genCanonical(t);
  const salt = t.int(1, 1_000_000);
  const certifiedArtifacts = Arr.map(chosen, (c) => ({
    target: c.target,
    artifact: c.artifact,
    kind: c.kind,
    digest: digest(`${c.target}:${c.artifact}:${String(salt)}`),
  }));
  const targets = Arr.map(chosen, (c, i) => ({
    target: c.target,
    artifact: c.artifact,
    artifactKind: c.kind,
    artifactDigest: Arr.getUnsafe(certifiedArtifacts, i).digest,
    structs: canonical.structs,
    errorCodes: canonical.errorCodes,
    domainTags: canonical.domainTags,
    configBounds: canonical.configBounds,
  }));
  return {
    schemaVersion: C.ABI_SCHEMA_DIGEST_VERSION,
    requiredTargets: Arr.map(chosen, (c) => c.target),
    canonical,
    certifiedArtifacts,
    targets,
  };
};

export const evaluateChecked = (input: Input): C.AbiSchemaVerdict => {
  const v = C.evaluateAbiSchemaDigest(input);
  const json = S.encodeSync(S.fromJsonString(C.AbiSchemaDigestInput))(input);
  assert.deepStrictEqual(C.evaluateAbiSchemaDigestJson(json), v);
  assert.isTrue(Result.isSuccess(S.decodeResult(C.AbiSchemaVerdict)(v)));
  assert.strictEqual(v.accepted, v.findings.length === 0);
  return v;
};

export const codesOf = (v: C.AbiSchemaVerdict): ReadonlyArray<Code> =>
  Arr.sort(Arr.dedupe(Arr.map(v.findings, (f) => f.code)), Order.String);

const patchFirstTarget = (
  input: Input,
  f: (tm: C.AbiTargetManifest) => C.AbiTargetManifest
): Input => ({
  ...input,
  targets: Arr.map(input.targets, (tm, i) => (i === 0 ? f(tm) : tm)),
});

const patchFirstPoolField = (
  input: Input,
  fieldIndex: number,
  edit: (field: C.AbiFieldLayout) => C.AbiFieldLayout
): Input =>
  patchFirstTarget(input, (tm) => ({
    ...tm,
    structs: Arr.map(tm.structs, (s) =>
      s.name !== "PoolAccount"
        ? s
        : {
            ...s,
            fields: Arr.map(s.fields, (f, idx) =>
              idx === fieldIndex ? edit(f) : f
            ),
          }
    ),
  }));

export const abiSchemaOps = {
  patchFirstPoolField,
  patchFirstTarget,
};
