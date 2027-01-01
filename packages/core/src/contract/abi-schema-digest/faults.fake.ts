import * as Arr from "effect/Array";
import * as Str from "effect/String";

import {
  abiSchemaOps,
  type Code,
  digest,
  type Input,
} from "./fixtures.fake.ts";

const { patchFirstPoolField, patchFirstTarget } = abiSchemaOps;

interface FaultCase {
  readonly name: string;
  readonly mutate: (input: Input) => Input;
  readonly expectedCodes: ReadonlyArray<Code>;
}

export const FAULTS: ReadonlyArray<FaultCase> = [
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

export const MALFORMED_JSON: ReadonlyArray<(raw: string) => string> = [
  () => "",
  () => "{not-json",
  (s) =>
    Str.replace('"schemaVersion":', '"schemaVersion":"x","schemaVersion":')(s),
  (s) => `${Str.slice(0, -1)(s)},"extraKey":1}`,
  (s) => Str.replace("abi-schema-digest/1", "abi-schema-digest/99")(s),
];
