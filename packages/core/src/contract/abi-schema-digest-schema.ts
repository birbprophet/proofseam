import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  WellFormedString as NE,
  Pos,
  WellFormedText as Txt,
} from "./text.ts";

export const ABI_SCHEMA_DIGEST_VERSION = "abi-schema-digest/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B } = S;

const HEX_BYTES_RE = /^(?:[0-9a-f]{2})+$/u;
const DECIMAL_RE = /^-?(?:0|[1-9]\d*)(?:\.\d+)?$/u;
const MAX_DECIMAL_SCALE = 36;
const MAX_DECIMAL_DIGITS = 78;

const NonEmptyHexBytes = NE.check(
  S.makeFilter(
    (s: string) =>
      HEX_BYTES_RE.test(s) || "must be non-empty lowercase even-length hex"
  )
);

export const AbiEndianness = Lit(["little", "big", "none"]);
export type AbiEndianness = typeof AbiEndianness.Type;

export const AbiSignedness = Lit(["unsigned", "signed", "none"]);
export type AbiSignedness = typeof AbiSignedness.Type;

export const AbiArtifactKind = Lit([
  "lean-json",
  "sbpf-elf",
  "rust-wasm",
  "ts-schema",
  "idl-json",
  "other",
]);
export type AbiArtifactKind = typeof AbiArtifactKind.Type;

export const AbiConfigKind = Lit(["PoolConfig", "AssetConfig", "RuleConfig"]);
export type AbiConfigKind = typeof AbiConfigKind.Type;

export const AbiFieldLayout = St({
  name: NE,
  typeName: NE,
  offset: Nat,
  size: Pos,
  align: Pos,
  signedness: AbiSignedness,
  endianness: AbiEndianness,
});
export type AbiFieldLayout = typeof AbiFieldLayout.Type;

export const AbiStructLayout = St({
  name: NE,
  discriminatorHex: Opt(NonEmptyHexBytes),
  totalSize: Pos,
  align: Pos,
  packed: Opt(B),
  allowImplicitPadding: Opt(B),
  fields: S.NonEmptyArray(AbiFieldLayout),
});
export type AbiStructLayout = typeof AbiStructLayout.Type;

export const AbiErrorCodeEntry = St({
  name: NE,
  code: Nat,
  message: Opt(NE),
});
export type AbiErrorCodeEntry = typeof AbiErrorCodeEntry.Type;

export const AbiDomainTag = St({
  name: NE,
  tag: NE,
  tagHex: Opt(NonEmptyHexBytes),
});
export type AbiDomainTag = typeof AbiDomainTag.Type;

export const AbiConfigBound = St({
  config: AbiConfigKind,
  version: Pos,
  field: NE,
  min: NE,
  max: NE,
  scale: Opt(Nat),
});
export type AbiConfigBound = typeof AbiConfigBound.Type;

export const AbiCanonicalSpec = St({
  structs: A(AbiStructLayout),
  errorCodes: A(AbiErrorCodeEntry),
  domainTags: A(AbiDomainTag),
  configBounds: A(AbiConfigBound),
});
export type AbiCanonicalSpec = typeof AbiCanonicalSpec.Type;

export const AbiCertifiedArtifact = St({
  target: NE,
  artifact: NE,
  kind: AbiArtifactKind,
  digest: H,
});
export type AbiCertifiedArtifact = typeof AbiCertifiedArtifact.Type;

export const AbiTargetManifest = St({
  target: NE,
  artifact: NE,
  artifactKind: AbiArtifactKind,
  artifactDigest: H,
  structs: A(AbiStructLayout),
  errorCodes: A(AbiErrorCodeEntry),
  domainTags: A(AbiDomainTag),
  configBounds: A(AbiConfigBound),
});
export type AbiTargetManifest = typeof AbiTargetManifest.Type;

export const AbiSchemaDigestInput = St({
  schemaVersion: L(ABI_SCHEMA_DIGEST_VERSION),
  requiredTargets: A(NE),
  canonical: AbiCanonicalSpec,
  certifiedArtifacts: A(AbiCertifiedArtifact),
  targets: A(AbiTargetManifest),
});
export type AbiSchemaDigestInput = typeof AbiSchemaDigestInput.Type;

export const AbiFindingSection = Lit([
  "input",
  "targets",
  "artifact",
  "struct",
  "error-codes",
  "domain-tags",
  "config-bounds",
]);
export type AbiFindingSection = typeof AbiFindingSection.Type;

export const AbiSchemaViolationCode = Lit([
  "invalid-input",
  "vacuous-canonical-spec",
  "insufficient-targets",
  "missing-target",
  "duplicate-target",
  "undeclared-target",
  "missing-artifact-digest",
  "artifact-digest-mismatch",
  "duplicate-struct",
  "missing-struct",
  "extra-struct",
  "struct-size-mismatch",
  "struct-size-overflow",
  "struct-alignment-mismatch",
  "struct-discriminator-mismatch",
  "invalid-alignment",
  "misaligned-field",
  "overlapping-field",
  "abi-padding-gap",
  "duplicate-field",
  "missing-field",
  "extra-field",
  "field-order-mismatch",
  "field-offset-drift",
  "field-size-drift",
  "field-alignment-drift",
  "field-type-drift",
  "field-signedness-drift",
  "field-endianness-drift",
  "error-code-collision",
  "error-code-mismatch",
  "domain-tag-collision",
  "domain-tag-mismatch",
  "duplicate-config-bound",
  "invalid-config-bounds",
  "config-version-drift",
  "config-bound-widened",
  "config-bound-drift",
]);
export type AbiSchemaViolationCode = typeof AbiSchemaViolationCode.Type;

export const AbiSchemaFinding = St({
  target: NE,
  artifact: NE,
  section: AbiFindingSection,
  field: NE,
  expected: Txt,
  actual: Txt,
  code: AbiSchemaViolationCode,
  message: NE,
});
export type AbiSchemaFinding = typeof AbiSchemaFinding.Type;

export const AbiTargetDigestSummary = St({
  target: NE,
  artifact: NE,
  artifactDigest: H,
  schemaDigest: H,
});
export type AbiTargetDigestSummary = typeof AbiTargetDigestSummary.Type;

export const AbiSchemaVerdict = St({
  schemaVersion: L(ABI_SCHEMA_DIGEST_VERSION),
  accepted: B,
  checkedTargets: A(NE),
  canonicalDigest: H,
  targetDigests: A(AbiTargetDigestSummary),
  findings: A(AbiSchemaFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.findings.length === 0)
      ? undefined
      : "accepted iff zero findings"
  )
);
export type AbiSchemaVerdict = typeof AbiSchemaVerdict.Type;

interface ParsedDecimal {
  readonly unscaled: bigint;
  readonly scale: number;
}

export interface ValidatedConfigBound {
  readonly bound: AbiConfigBound;
  readonly minParsed: ParsedDecimal;
  readonly maxParsed: ParsedDecimal;
}

const parseExactDecimal = (raw: string): ParsedDecimal | undefined => {
  if (!DECIMAL_RE.test(raw)) return undefined;
  const neg = Str.startsWith("-")(raw);
  const body = neg ? Str.slice(1)(raw) : raw;
  const parts = Str.split(".")(body);
  const intPart = parts[0];
  const fracPart = parts[1] ?? "";
  const scale = fracPart.length;
  if (scale > MAX_DECIMAL_SCALE) return undefined;
  const digits = `${intPart}${fracPart}`;
  if (digits.length > MAX_DECIMAL_DIGITS) return undefined;
  const magnitude = BigInt(digits);
  if (neg && magnitude === 0n) return undefined;
  return { unscaled: neg ? -magnitude : magnitude, scale };
};

const compareDecimal = (a: ParsedDecimal, b: ParsedDecimal): -1 | 0 | 1 => {
  const maxScale = Math.max(a.scale, b.scale);
  const sa = a.unscaled * 10n ** BigInt(maxScale - a.scale);
  const sb = b.unscaled * 10n ** BigInt(maxScale - b.scale);
  if (sa < sb) return -1;
  if (sa > sb) return 1;
  return 0;
};

const utf8ToHex = (text: string): string => {
  const bytes = new TextEncoder().encode(text);
  let out = "";
  for (const byte of bytes) out += Str.padStart(2, "0")(byte.toString(16));
  return out;
};

const canonicalField = (f: AbiFieldLayout): S.Json => [
  f.name,
  f.typeName,
  f.offset,
  f.size,
  f.align,
  f.signedness,
  f.endianness,
];

const canonicalStruct = (s: AbiStructLayout): S.Json => [
  s.name,
  s.discriminatorHex ?? null,
  s.totalSize,
  s.align,
  s.packed ?? false,
  s.allowImplicitPadding ?? false,
  Arr.map(s.fields, canonicalField),
];

const canonicalSpecDigest = (spec: AbiCanonicalSpec): H => {
  const structs = kit.sortBy(spec.structs, (s) => s.name);
  const errorCodes = kit.sortBy(spec.errorCodes, (e) => e.name);
  const domainTags = kit.sortBy(spec.domainTags, (d) => d.name);
  const configBounds = kit.sortBy(
    spec.configBounds,
    (c) => `${c.config}\0${c.field}`
  );
  return digestOf("abi-canonical-spec/1", [
    Arr.map(structs, canonicalStruct),
    Arr.map(errorCodes, (e) => [e.name, e.code, e.message ?? null]),
    Arr.map(domainTags, (d) => [d.name, d.tag, d.tagHex ?? utf8ToHex(d.tag)]),
    Arr.map(configBounds, (c) => [
      c.config,
      c.version,
      c.field,
      c.min,
      c.max,
      c.scale ?? null,
    ]),
  ]);
};

const findingKey = (f: AbiSchemaFinding): string =>
  canonicalJson([
    f.target,
    f.artifact,
    f.section,
    f.field,
    f.code,
    f.expected,
    f.actual,
    f.message,
  ]);

const EMPTY_CANONICAL_DIGEST = canonicalSpecDigest({
  structs: [],
  errorCodes: [],
  domainTags: [],
  configBounds: [],
});

const buildVerdict = (input: {
  readonly checkedTargets: ReadonlyArray<string>;
  readonly canonicalDigest: H;
  readonly targetDigests: ReadonlyArray<AbiTargetDigestSummary>;
  readonly findings: ReadonlyArray<AbiSchemaFinding>;
}): AbiSchemaVerdict => {
  const checkedTargets = Arr.sort(
    Arr.dedupe(input.checkedTargets),
    Order.String
  );
  const targetDigests = kit.sortBy(input.targetDigests, (t) => t.target);
  const sortedFindings = kit.sortBy(input.findings, findingKey);
  const findings: Array<AbiSchemaFinding> = [];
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
    schemaVersion: ABI_SCHEMA_DIGEST_VERSION,
    accepted,
    checkedTargets,
    canonicalDigest: input.canonicalDigest,
    targetDigests,
    findings,
    verdictDigest: digestOf("abi-schema-digest-verdict/1", [
      ABI_SCHEMA_DIGEST_VERSION,
      accepted,
      [...checkedTargets],
      input.canonicalDigest,
      Arr.map(targetDigests, (t) => [
        t.target,
        t.artifact,
        t.artifactDigest,
        t.schemaDigest,
      ]),
      Arr.map(findings, (f) => [
        f.target,
        f.artifact,
        f.section,
        f.field,
        f.expected,
        f.actual,
        f.code,
        f.message,
      ]),
    ]),
  };
};

const refuseInput = (message: string): AbiSchemaVerdict =>
  buildVerdict({
    checkedTargets: [],
    canonicalDigest: EMPTY_CANONICAL_DIGEST,
    targetDigests: [],
    findings: [
      {
        target: "<input>",
        artifact: "<input>",
        section: "input",
        field: "<input>",
        expected: "valid abi-schema-digest/1 payload",
        actual: "malformed",
        code: "invalid-input",
        message,
      },
    ],
  });

const configKey = (c: AbiConfigBound): string => `${c.config}.${c.field}`;

const checkConfigBoundsSoundness = (
  target: string,
  artifact: string,
  bounds: ReadonlyArray<AbiConfigBound>,
  push: (f: AbiSchemaFinding) => void
): ReadonlyMap<string, ValidatedConfigBound> => {
  const byKey = new Map<string, ValidatedConfigBound>();
  for (const c of bounds) {
    const key = configKey(c);
    if (byKey.has(key)) {
      push({
        target,
        artifact,
        section: "config-bounds",
        field: key,
        expected: "unique config bound key",
        actual: key,
        code: "duplicate-config-bound",
        message: `Duplicate config bound ${key} in ${target}`,
      });
      continue;
    }
    const minParsed = parseExactDecimal(c.min);
    const maxParsed = parseExactDecimal(c.max);
    if (minParsed === undefined || maxParsed === undefined) {
      push({
        target,
        artifact,
        section: "config-bounds",
        field: key,
        expected: "exact decimal bounds",
        actual: `[${c.min}, ${c.max}]`,
        code: "invalid-config-bounds",
        message: `Config bound ${key} has malformed exact decimal value`,
      });
      continue;
    }
    if (
      c.scale !== undefined &&
      (minParsed.scale > c.scale || maxParsed.scale > c.scale)
    ) {
      push({
        target,
        artifact,
        section: "config-bounds",
        field: key,
        expected: `scale <= ${String(c.scale)}`,
        actual: `minScale=${String(minParsed.scale)},maxScale=${String(maxParsed.scale)}`,
        code: "invalid-config-bounds",
        message: `Config bound ${key} exceeds declared decimal scale ${String(c.scale)}`,
      });
      continue;
    }
    if (compareDecimal(minParsed, maxParsed) > 0) {
      push({
        target,
        artifact,
        section: "config-bounds",
        field: key,
        expected: `min <= max`,
        actual: `[${c.min}, ${c.max}]`,
        code: "invalid-config-bounds",
        message: `Config bound ${key} has min ${c.min} greater than max ${c.max}`,
      });
      continue;
    }
    byKey.set(key, { bound: c, minParsed, maxParsed });
  }
  return byKey;
};

export const abiSchemaOps = {
  compareDecimal,
  utf8ToHex,
  canonicalSpecDigest,
  buildVerdict,
  refuseInput,
  checkConfigBoundsSoundness,
};
