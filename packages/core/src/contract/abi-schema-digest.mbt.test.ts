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

type Input = C.AbiSchemaDigestInput;
type Code = C.AbiSchemaViolationCode;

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

const digest = (s: string) => C.sha256Digest(s);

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

const genValidInput = (t: Tape): Input => {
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

const evaluateChecked = (input: Input): C.AbiSchemaVerdict => {
  const v = C.evaluateAbiSchemaDigest(input);
  const json = S.encodeSync(S.fromJsonString(C.AbiSchemaDigestInput))(input);
  assert.deepStrictEqual(C.evaluateAbiSchemaDigestJson(json), v);
  assert.isTrue(Result.isSuccess(S.decodeResult(C.AbiSchemaVerdict)(v)));
  assert.strictEqual(v.accepted, v.findings.length === 0);
  return v;
};

const codesOf = (v: C.AbiSchemaVerdict): ReadonlyArray<Code> =>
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

interface FaultCase {
  readonly name: string;
  readonly mutate: (input: Input) => Input;
  readonly expectedCodes: ReadonlyArray<Code>;
}

const FAULTS: ReadonlyArray<FaultCase> = [
  {
    name: "insufficientTargets",
    mutate: (i) => ({
      ...i,
      requiredTargets: i.requiredTargets.slice(0, 1),
      certifiedArtifacts: i.certifiedArtifacts.slice(0, 1),
      targets: i.targets.slice(0, 1),
    }),
    expectedCodes: ["insufficient-targets"],
  },
  {
    name: "missingTarget",
    mutate: (i) => ({
      ...i,
      targets: i.targets.slice(1),
    }),
    expectedCodes: ["missing-target"],
  },
  {
    name: "duplicateRequiredTarget",
    mutate: (i) => ({
      ...i,
      requiredTargets: [
        ...i.requiredTargets,
        Arr.getUnsafe(i.requiredTargets, 0),
      ],
    }),
    expectedCodes: ["duplicate-target"],
  },
  {
    name: "duplicateTargetManifest",
    mutate: (i) => ({
      ...i,
      targets: [...i.targets, Arr.getUnsafe(i.targets, 0)],
    }),
    expectedCodes: ["duplicate-target"],
  },
  {
    name: "duplicateCertifiedArtifact",
    mutate: (i) => ({
      ...i,
      certifiedArtifacts: [
        ...i.certifiedArtifacts,
        Arr.getUnsafe(i.certifiedArtifacts, 0),
      ],
    }),
    expectedCodes: ["duplicate-target"],
  },
  {
    name: "undeclaredTarget",
    mutate: (i) => ({
      ...i,
      targets: [
        ...i.targets,
        {
          ...Arr.getUnsafe(i.targets, 0),
          target: "rogue-target",
        },
      ],
    }),
    expectedCodes: ["undeclared-target"],
  },
  {
    name: "missingArtifactDigest",
    mutate: (i) => ({
      ...i,
      certifiedArtifacts: i.certifiedArtifacts.slice(1),
    }),
    expectedCodes: ["missing-artifact-digest"],
  },
  {
    name: "artifactDigestMismatch",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        artifactDigest: digest("tampered-elf-binary"),
      })),
    expectedCodes: ["artifact-digest-mismatch"],
  },
  {
    name: "artifactKindMismatch",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        artifactKind: "other",
      })),
    expectedCodes: ["artifact-digest-mismatch"],
  },
  {
    name: "missingStruct",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        structs: tm.structs.slice(1),
      })),
    expectedCodes: ["missing-struct"],
  },
  {
    name: "extraStruct",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        structs: [
          ...tm.structs,
          {
            ...Arr.getUnsafe(tm.structs, 1),
            name: "ShadowAccount",
          },
        ],
      })),
    expectedCodes: ["extra-struct"],
  },
  {
    name: "duplicateStruct",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        structs: [...tm.structs, Arr.getUnsafe(tm.structs, 0)],
      })),
    expectedCodes: ["duplicate-struct"],
  },
  {
    name: "structDiscriminatorDrift",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        structs: Arr.map(tm.structs, (s) =>
          s.name === "PoolAccount"
            ? { ...s, discriminatorHex: "0000000000000000" }
            : s
        ),
      })),
    expectedCodes: ["struct-discriminator-mismatch"],
  },
  {
    name: "fieldOffsetDriftAndPaddingGap",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        structs: Arr.map(tm.structs, (s) =>
          s.name !== "OrderTicket"
            ? s
            : {
                ...s,
                totalSize: 48,
                fields: [
                  Arr.getUnsafe(s.fields, 0),
                  { ...Arr.getUnsafe(s.fields, 1), offset: 40 },
                ],
              }
        ),
      })),
    expectedCodes: [
      "abi-padding-gap",
      "field-offset-drift",
      "struct-size-mismatch",
    ],
  },
  {
    name: "trailingPaddingGap",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        structs: Arr.map(tm.structs, (s) =>
          s.name === "OrderTicket" ? { ...s, totalSize: 48 } : s
        ),
      })),
    expectedCodes: ["abi-padding-gap", "struct-size-mismatch"],
  },
  {
    name: "fieldOrderMismatch",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        structs: Arr.map(tm.structs, (s) =>
          s.name !== "PoolAccount"
            ? s
            : {
                ...s,
                fields: [
                  { ...Arr.getUnsafe(s.fields, 1), offset: 0 },
                  { ...Arr.getUnsafe(s.fields, 0), offset: 1 },
                  ...s.fields.slice(2),
                ],
              }
        ),
      })),
    expectedCodes: ["field-offset-drift", "field-order-mismatch"],
  },
  {
    name: "fieldTypeDrift",
    mutate: (i) =>
      patchFirstPoolField(i, 4, (f) => ({ ...f, typeName: "i64" })),
    expectedCodes: ["field-type-drift"],
  },
  {
    name: "fieldSignednessDrift",
    mutate: (i) =>
      patchFirstPoolField(i, 7, (f) => ({ ...f, signedness: "unsigned" })),
    expectedCodes: ["field-signedness-drift"],
  },
  {
    name: "fieldEndiannessDrift",
    mutate: (i) =>
      patchFirstPoolField(i, 4, (f) => ({ ...f, endianness: "big" })),
    expectedCodes: ["field-endianness-drift"],
  },
  {
    name: "multiByteNoneEndianness",
    mutate: (i) => ({
      ...i,
      canonical: {
        ...i.canonical,
        structs: Arr.map(i.canonical.structs, (s) =>
          s.name !== "OrderTicket"
            ? s
            : {
                ...s,
                fields: [
                  Arr.getUnsafe(s.fields, 0),
                  { ...Arr.getUnsafe(s.fields, 1), endianness: "none" },
                ],
              }
        ),
      },
      targets: Arr.map(i.targets, (tm) => ({
        ...tm,
        structs: Arr.map(tm.structs, (s) =>
          s.name !== "OrderTicket"
            ? s
            : {
                ...s,
                fields: [
                  Arr.getUnsafe(s.fields, 0),
                  { ...Arr.getUnsafe(s.fields, 1), endianness: "none" },
                ],
              }
        ),
      })),
    }),
    expectedCodes: ["field-endianness-drift"],
  },
  {
    name: "misalignedAndOverlappingField",
    mutate: (i) => patchFirstPoolField(i, 4, (f) => ({ ...f, offset: 6 })),
    expectedCodes: [
      "abi-padding-gap",
      "field-offset-drift",
      "misaligned-field",
      "overlapping-field",
    ],
  },
  {
    name: "nonPow2Alignment",
    mutate: (i) => patchFirstPoolField(i, 4, (f) => ({ ...f, align: 6 })),
    expectedCodes: ["field-alignment-drift", "invalid-alignment"],
  },
  {
    name: "structSizeOverflow",
    mutate: (i) => patchFirstPoolField(i, 7, (f) => ({ ...f, size: 16 })),
    expectedCodes: ["field-size-drift", "struct-size-overflow"],
  },
  {
    name: "errorCodeCollision",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        errorCodes: Arr.map(tm.errorCodes, (e, idx) =>
          idx === 1 ? { ...e, code: Arr.getUnsafe(tm.errorCodes, 0).code } : e
        ),
      })),
    expectedCodes: ["error-code-collision", "error-code-mismatch"],
  },
  {
    name: "errorCodeMismatch",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        errorCodes: Arr.map(tm.errorCodes, (e, idx) =>
          idx === 0 ? { ...e, code: e.code + 99 } : e
        ),
      })),
    expectedCodes: ["error-code-mismatch"],
  },
  {
    name: "domainTagDrift",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        domainTags: Arr.map(tm.domainTags, (d, idx) =>
          idx === 1 ? { ...d, tag: `${d.tag}:DRIFT` } : d
        ),
      })),
    expectedCodes: ["domain-tag-mismatch"],
  },
  {
    name: "domainTagHexDrift",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        domainTags: Arr.map(tm.domainTags, (d, idx) =>
          idx === 0 ? { ...d, tagHex: "deadbeef" } : d
        ),
      })),
    expectedCodes: ["domain-tag-mismatch"],
  },
  {
    name: "domainTagCollision",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        domainTags: Arr.map(tm.domainTags, (d, idx) =>
          idx === 1 ? { ...d, tag: Arr.getUnsafe(tm.domainTags, 0).tag } : d
        ),
      })),
    expectedCodes: ["domain-tag-collision", "domain-tag-mismatch"],
  },
  {
    name: "configBoundWidenedMax",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        configBounds: Arr.map(tm.configBounds, (c) =>
          c.config === "PoolConfig"
            ? { ...c, max: (BigInt(c.max) + 1n).toString() }
            : c
        ),
      })),
    expectedCodes: ["config-bound-widened"],
  },
  {
    name: "configBoundWidenedMin",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        configBounds: Arr.map(tm.configBounds, (c) =>
          c.config === "AssetConfig" ? { ...c, min: "0.0000" } : c
        ),
      })),
    expectedCodes: ["config-bound-widened"],
  },
  {
    name: "configBoundTightenedDrift",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        configBounds: Arr.map(tm.configBounds, (c) =>
          c.config === "RuleConfig" ? { ...c, max: "499999" } : c
        ),
      })),
    expectedCodes: ["config-bound-drift"],
  },
  {
    name: "configVersionDrift",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        configBounds: Arr.map(tm.configBounds, (c) =>
          c.config === "RuleConfig" ? { ...c, version: c.version + 1 } : c
        ),
      })),
    expectedCodes: ["config-version-drift"],
  },
  {
    name: "configBoundInvertedRange",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        configBounds: Arr.map(tm.configBounds, (c) =>
          c.config === "RuleConfig" ? { ...c, min: "600000", max: "500000" } : c
        ),
      })),
    expectedCodes: ["config-bound-drift", "invalid-config-bounds"],
  },
  {
    name: "configBoundNegativeZero",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        configBounds: Arr.map(tm.configBounds, (c) =>
          c.config === "AssetConfig" ? { ...c, min: "-0.0000" } : c
        ),
      })),
    expectedCodes: ["config-bound-drift", "invalid-config-bounds"],
  },
  {
    name: "fakePow2AlignmentAbove32Bit",
    mutate: (i) =>
      patchFirstPoolField(i, 4, (f) => ({ ...f, align: 4_294_967_297 })),
    expectedCodes: ["field-alignment-drift", "invalid-alignment"],
  },
  {
    name: "allowImplicitPaddingWeakening",
    mutate: (i) =>
      patchFirstTarget(i, (tm) => ({
        ...tm,
        structs: Arr.map(tm.structs, (s) =>
          s.name === "OrderTicket" ? { ...s, allowImplicitPadding: true } : s
        ),
      })),
    expectedCodes: ["struct-alignment-mismatch"],
  },
  {
    name: "vacuousCanonicalSpec",
    mutate: (i) => ({
      ...i,
      canonical: {
        structs: [],
        errorCodes: [],
        domainTags: [],
        configBounds: [],
      },
      targets: Arr.map(i.targets, (tm) => ({
        ...tm,
        structs: [],
        errorCodes: [],
        domainTags: [],
        configBounds: [],
      })),
    }),
    expectedCodes: ["vacuous-canonical-spec"],
  },
  {
    name: "canonicalDomainTagHexSelfMismatch",
    mutate: (i) => ({
      ...i,
      canonical: {
        ...i.canonical,
        domainTags: Arr.map(i.canonical.domainTags, (d, idx) =>
          idx === 0 ? { ...d, tagHex: "deadbeef" } : d
        ),
      },
      targets: Arr.map(i.targets, (tm) => ({
        ...tm,
        domainTags: Arr.map(tm.domainTags, (d, idx) =>
          idx === 0 ? { ...d, tagHex: "deadbeef" } : d
        ),
      })),
    }),
    expectedCodes: ["domain-tag-mismatch"],
  },
];

const MALFORMED_JSON: ReadonlyArray<(raw: string) => string> = [
  () => "",
  () => "{not-json",
  (s) =>
    Str.replace('"schemaVersion":', '"schemaVersion":"x","schemaVersion":')(s),
  (s) => `${Str.slice(0, -1)(s)},"extraKey":1}`,
  (s) => Str.replace("abi-schema-digest/1", "abi-schema-digest/99")(s),
];

describe("Cross-Language ABI & Config-Schema Digest Seam MBT", () => {
  it.effect(
    "accepts parity-aligned heterogeneous targets with permutation-invariant digests",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0286_1001,
          runs: 40,
          gen: genValidInput,
          prop: (input) =>
            Effect.sync(() => {
              const base = evaluateChecked(input);
              assert.isTrue(base.accepted, JSON.stringify(base.findings));
              assert.strictEqual(
                base.checkedTargets.length,
                input.requiredTargets.length
              );
              const reversed: Input = {
                ...input,
                requiredTargets: [...input.requiredTargets].reverse(),
                certifiedArtifacts: [...input.certifiedArtifacts].reverse(),
                targets: Arr.map([...input.targets].reverse(), (tm) => ({
                  ...tm,
                  structs: [...tm.structs].reverse(),
                  errorCodes: [...tm.errorCodes].reverse(),
                  domainTags: [...tm.domainTags].reverse(),
                  configBounds: [...tm.configBounds].reverse(),
                })),
                canonical: {
                  structs: [...input.canonical.structs].reverse(),
                  errorCodes: [...input.canonical.errorCodes].reverse(),
                  domainTags: [...input.canonical.domainTags].reverse(),
                  configBounds: [...input.canonical.configBounds].reverse(),
                },
              };
              const perm = evaluateChecked(reversed);
              assert.deepStrictEqual(perm, base);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "fails closed with exact witnesses across every ABI, error, domain-tag, config-bound, and artifact fault",
    () =>
      checkTapeRuns({
        seed: 0x0286_1002,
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
              assert.isAbove(f.target.length, 0);
              assert.isAbove(f.artifact.length, 0);
              assert.isAbove(f.field.length, 0);
              assert.isAbove(f.message.length, 0);
            }
          }),
      }),
    30_000
  );

  it.effect(
    "produces deterministic verdictDigest for rejected inputs under target permutation",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x0286_1003,
          runs: 25,
          gen: (t) => ({
            input: genValidInput(t),
            fault: Arr.getUnsafe(FAULTS, t.int(0, FAULTS.length - 1)),
          }),
          prop: ({ input, fault }) =>
            Effect.sync(() => {
              const mutated = fault.mutate(input);
              const v1 = evaluateChecked(mutated);
              const v2 = evaluateChecked({
                ...mutated,
                requiredTargets: [...mutated.requiredTargets].reverse(),
                certifiedArtifacts: [...mutated.certifiedArtifacts].reverse(),
                targets: [...mutated.targets].reverse(),
              });
              assert.strictEqual(v1.verdictDigest, v2.verdictDigest);
              assert.deepStrictEqual(v1.findings, v2.findings);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "refuses malformed, duplicate-key, and excess-property JSON payloads",
    () =>
      checkTapeRuns({
        seed: 0x0286_1004,
        runs: MALFORMED_JSON.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          input: genValidInput(t),
          corrupt: Arr.getUnsafe(MALFORMED_JSON, run % MALFORMED_JSON.length),
        }),
        prop: ({ input, corrupt }) =>
          Effect.sync(() => {
            const raw = JSON.stringify(input);
            const v = C.evaluateAbiSchemaDigestJson(corrupt(raw));
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
          }),
      }),
    30_000
  );
});
