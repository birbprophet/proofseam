import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  WellFormedString as NE,
  Pos,
  strict,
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

const isPow2 = (n: number): boolean => {
  if (!Number.isSafeInteger(n) || n < 1) return false;
  const b = BigInt(n);
  return (b & (b - 1n)) === 0n;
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

const checkStructSoundness = (
  target: string,
  artifact: string,
  structs: ReadonlyArray<AbiStructLayout>,
  push: (f: AbiSchemaFinding) => void
): ReadonlyMap<string, AbiStructLayout> => {
  const byName = new Map<string, AbiStructLayout>();
  for (const s of structs) {
    if (byName.has(s.name)) {
      push({
        target,
        artifact,
        section: "struct",
        field: s.name,
        expected: "unique struct name",
        actual: s.name,
        code: "duplicate-struct",
        message: `Duplicate struct layout ${s.name} in ${target}`,
      });
      continue;
    }
    byName.set(s.name, s);
    const packed = s.packed === true;
    const allowPad = s.allowImplicitPadding === true;
    if (!isPow2(s.align))
      push({
        target,
        artifact,
        section: "struct",
        field: s.name,
        expected: "power-of-two alignment",
        actual: String(s.align),
        code: "invalid-alignment",
        message: `Struct ${s.name} alignment ${String(s.align)} is not a power of two`,
      });
    else if (!packed && s.totalSize % s.align !== 0)
      push({
        target,
        artifact,
        section: "struct",
        field: s.name,
        expected: `multiple of ${String(s.align)}`,
        actual: String(s.totalSize),
        code: "invalid-alignment",
        message: `Struct ${s.name} totalSize ${String(s.totalSize)} is not a multiple of align ${String(s.align)}`,
      });
    const seenFields = new Set<string>();
    let cursor = 0;
    for (const f of s.fields) {
      const fq = `${s.name}.${f.name}`;
      if (seenFields.has(f.name))
        push({
          target,
          artifact,
          section: "struct",
          field: fq,
          expected: "unique field name",
          actual: f.name,
          code: "duplicate-field",
          message: `Duplicate field ${fq} in ${target}`,
        });
      seenFields.add(f.name);
      if (!isPow2(f.align))
        push({
          target,
          artifact,
          section: "struct",
          field: fq,
          expected: "power-of-two alignment",
          actual: String(f.align),
          code: "invalid-alignment",
          message: `Field ${fq} alignment ${String(f.align)} is not a power of two`,
        });
      else if (!packed) {
        if (f.align > s.align)
          push({
            target,
            artifact,
            section: "struct",
            field: fq,
            expected: `<= ${String(s.align)}`,
            actual: String(f.align),
            code: "invalid-alignment",
            message: `Field ${fq} alignment ${String(f.align)} exceeds struct alignment ${String(s.align)}`,
          });
        if (f.offset % f.align !== 0)
          push({
            target,
            artifact,
            section: "struct",
            field: fq,
            expected: `offset % ${String(f.align)} == 0`,
            actual: String(f.offset),
            code: "misaligned-field",
            message: `Field ${fq} offset ${String(f.offset)} is not aligned to ${String(f.align)}`,
          });
      }
      if (f.signedness !== "none" && f.size > 1 && f.endianness === "none")
        push({
          target,
          artifact,
          section: "struct",
          field: fq,
          expected: "little or big",
          actual: "none",
          code: "field-endianness-drift",
          message: `Multi-byte numeric field ${fq} must declare explicit endianness`,
        });
      if (f.offset < cursor)
        push({
          target,
          artifact,
          section: "struct",
          field: fq,
          expected: `>= ${String(cursor)}`,
          actual: String(f.offset),
          code: "overlapping-field",
          message: `Field ${fq} offset ${String(f.offset)} overlaps prior bytes ending at ${String(cursor)}`,
        });
      else if (f.offset > cursor) {
        const gap = f.offset - cursor;
        if (!allowPad || packed || (isPow2(f.align) && gap >= f.align))
          push({
            target,
            artifact,
            section: "struct",
            field: fq,
            expected: String(cursor),
            actual: String(f.offset),
            code: "abi-padding-gap",
            message: `Unmodeled ${String(gap)}-byte ABI padding gap before ${fq}`,
          });
      }
      const endBig = BigInt(f.offset) + BigInt(f.size);
      if (endBig > BigInt(s.totalSize))
        push({
          target,
          artifact,
          section: "struct",
          field: fq,
          expected: `<= ${String(s.totalSize)}`,
          actual: endBig.toString(),
          code: "struct-size-overflow",
          message: `Field ${fq} ends at ${endBig.toString()}, exceeding struct totalSize ${String(s.totalSize)}`,
        });
      const end = endBig > BigInt(s.totalSize) ? s.totalSize : Number(endBig);
      if (end > cursor) cursor = end;
    }
    if (cursor < s.totalSize) {
      const trailing = s.totalSize - cursor;
      if (!allowPad || packed || (isPow2(s.align) && trailing >= s.align))
        push({
          target,
          artifact,
          section: "struct",
          field: `${s.name}.<trailing>`,
          expected: String(cursor),
          actual: String(s.totalSize),
          code: "abi-padding-gap",
          message: `Unmodeled ${String(trailing)}-byte trailing ABI padding in ${s.name}`,
        });
    }
  }
  return byName;
};

const checkErrorTableSoundness = (
  target: string,
  artifact: string,
  entries: ReadonlyArray<AbiErrorCodeEntry>,
  push: (f: AbiSchemaFinding) => void
): ReadonlyMap<string, AbiErrorCodeEntry> => {
  const byName = new Map<string, AbiErrorCodeEntry>();
  const byCode = new Map<number, string>();
  for (const e of entries) {
    if (byName.has(e.name))
      push({
        target,
        artifact,
        section: "error-codes",
        field: e.name,
        expected: "unique error name",
        actual: e.name,
        code: "error-code-collision",
        message: `Duplicate error code name ${e.name} in ${target}`,
      });
    else byName.set(e.name, e);
    const prior = byCode.get(e.code);
    if (prior !== undefined && prior !== e.name)
      push({
        target,
        artifact,
        section: "error-codes",
        field: e.name,
        expected: "unique numeric error code",
        actual: `${String(e.code)} (collides with ${prior})`,
        code: "error-code-collision",
        message: `Error code ${String(e.code)} collides between ${prior} and ${e.name}`,
      });
    else byCode.set(e.code, e.name);
  }
  return byName;
};

const checkDomainTagsSoundness = (
  target: string,
  artifact: string,
  tags: ReadonlyArray<AbiDomainTag>,
  push: (f: AbiSchemaFinding) => void
): ReadonlyMap<string, { readonly tag: string; readonly hex: string }> => {
  const byName = new Map<
    string,
    { readonly tag: string; readonly hex: string }
  >();
  const byHex = new Map<string, string>();
  for (const d of tags) {
    const derivedHex = utf8ToHex(d.tag);
    const effectiveHex = d.tagHex ?? derivedHex;
    if (d.tagHex !== undefined && d.tagHex !== derivedHex)
      push({
        target,
        artifact,
        section: "domain-tags",
        field: d.name,
        expected: derivedHex,
        actual: d.tagHex,
        code: "domain-tag-mismatch",
        message: `Domain tag ${d.name} tagHex does not match UTF-8 bytes of tag`,
      });
    if (byName.has(d.name))
      push({
        target,
        artifact,
        section: "domain-tags",
        field: d.name,
        expected: "unique domain tag name",
        actual: d.name,
        code: "domain-tag-collision",
        message: `Duplicate domain tag name ${d.name} in ${target}`,
      });
    else byName.set(d.name, { tag: d.tag, hex: effectiveHex });
    const prior = byHex.get(effectiveHex);
    if (prior !== undefined && prior !== d.name)
      push({
        target,
        artifact,
        section: "domain-tags",
        field: d.name,
        expected: "distinct domain separation bytes",
        actual: `${effectiveHex} (collides with ${prior})`,
        code: "domain-tag-collision",
        message: `Domain tag ${d.name} shares identical separation bytes with ${prior}`,
      });
    else byHex.set(effectiveHex, d.name);
  }
  return byName;
};

interface ValidatedConfigBound {
  readonly bound: AbiConfigBound;
  readonly minParsed: ParsedDecimal;
  readonly maxParsed: ParsedDecimal;
}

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

const compareStructAgainstCanonical = (
  target: string,
  artifact: string,
  canon: AbiStructLayout,
  obs: AbiStructLayout,
  push: (f: AbiSchemaFinding) => void
) => {
  if (obs.totalSize !== canon.totalSize)
    push({
      target,
      artifact,
      section: "struct",
      field: canon.name,
      expected: String(canon.totalSize),
      actual: String(obs.totalSize),
      code: "struct-size-mismatch",
      message: `Struct ${canon.name} size drifted in ${target}`,
    });
  if (
    obs.align !== canon.align ||
    (obs.packed ?? false) !== (canon.packed ?? false) ||
    (obs.allowImplicitPadding ?? false) !==
      (canon.allowImplicitPadding ?? false)
  )
    push({
      target,
      artifact,
      section: "struct",
      field: canon.name,
      expected: `align=${String(canon.align)},packed=${String(canon.packed ?? false)},allowImplicitPadding=${String(canon.allowImplicitPadding ?? false)}`,
      actual: `align=${String(obs.align)},packed=${String(obs.packed ?? false)},allowImplicitPadding=${String(obs.allowImplicitPadding ?? false)}`,
      code: "struct-alignment-mismatch",
      message: `Struct ${canon.name} alignment or packing drifted in ${target}`,
    });
  if ((obs.discriminatorHex ?? "") !== (canon.discriminatorHex ?? ""))
    push({
      target,
      artifact,
      section: "struct",
      field: `${canon.name}.<discriminator>`,
      expected: canon.discriminatorHex ?? "<none>",
      actual: obs.discriminatorHex ?? "<none>",
      code: "struct-discriminator-mismatch",
      message: `Struct ${canon.name} discriminator drifted in ${target}`,
    });
  const obsByName = new Map<
    string,
    { readonly index: number; readonly field: AbiFieldLayout }
  >();
  for (const [index, field] of obs.fields.entries())
    if (!obsByName.has(field.name)) obsByName.set(field.name, { index, field });
  const canonNames = new Set(Arr.map(canon.fields, (f) => f.name));
  for (const [canonIndex, cf] of canon.fields.entries()) {
    const fq = `${canon.name}.${cf.name}`;
    const hit = obsByName.get(cf.name);
    if (hit === undefined) {
      push({
        target,
        artifact,
        section: "struct",
        field: fq,
        expected: `${cf.typeName}@${String(cf.offset)}:${String(cf.size)}`,
        actual: "<missing>",
        code: "missing-field",
        message: `Struct ${canon.name} is missing field ${cf.name} in ${target}`,
      });
      continue;
    }
    if (hit.index !== canonIndex)
      push({
        target,
        artifact,
        section: "struct",
        field: fq,
        expected: `index=${String(canonIndex)}`,
        actual: `index=${String(hit.index)}`,
        code: "field-order-mismatch",
        message: `Field ${fq} moved from index ${String(canonIndex)} to ${String(hit.index)} in ${target}`,
      });
    const of = hit.field;
    if (of.offset !== cf.offset)
      push({
        target,
        artifact,
        section: "struct",
        field: fq,
        expected: String(cf.offset),
        actual: String(of.offset),
        code: "field-offset-drift",
        message: `Field ${fq} byte offset drifted in ${target}`,
      });
    if (of.size !== cf.size)
      push({
        target,
        artifact,
        section: "struct",
        field: fq,
        expected: String(cf.size),
        actual: String(of.size),
        code: "field-size-drift",
        message: `Field ${fq} byte size drifted in ${target}`,
      });
    if (of.align !== cf.align)
      push({
        target,
        artifact,
        section: "struct",
        field: fq,
        expected: String(cf.align),
        actual: String(of.align),
        code: "field-alignment-drift",
        message: `Field ${fq} alignment drifted in ${target}`,
      });
    if (of.typeName !== cf.typeName)
      push({
        target,
        artifact,
        section: "struct",
        field: fq,
        expected: cf.typeName,
        actual: of.typeName,
        code: "field-type-drift",
        message: `Field ${fq} type drifted in ${target}`,
      });
    if (of.signedness !== cf.signedness)
      push({
        target,
        artifact,
        section: "struct",
        field: fq,
        expected: cf.signedness,
        actual: of.signedness,
        code: "field-signedness-drift",
        message: `Field ${fq} signedness drifted in ${target}`,
      });
    if (of.endianness !== cf.endianness)
      push({
        target,
        artifact,
        section: "struct",
        field: fq,
        expected: cf.endianness,
        actual: of.endianness,
        code: "field-endianness-drift",
        message: `Field ${fq} endianness drifted in ${target}`,
      });
  }
  for (const of of obs.fields)
    if (!canonNames.has(of.name))
      push({
        target,
        artifact,
        section: "struct",
        field: `${canon.name}.${of.name}`,
        expected: "<absent>",
        actual: `${of.typeName}@${String(of.offset)}:${String(of.size)}`,
        code: "extra-field",
        message: `Struct ${canon.name} has undeclared field ${of.name} in ${target}`,
      });
};

export const evaluateAbiSchemaDigest = (
  raw: AbiSchemaDigestInput
): AbiSchemaVerdict => {
  const decoded = S.decodeResult(AbiSchemaDigestInput)(raw, strict);
  if (Result.isFailure(decoded)) return refuseInput(decoded.failure.message);
  const input = decoded.success;
  const findings: Array<AbiSchemaFinding> = [];
  const push = (f: AbiSchemaFinding) => {
    findings.push(f);
  };
  const canonicalDigest = canonicalSpecDigest(input.canonical);
  if (
    input.canonical.structs.length === 0 &&
    input.canonical.errorCodes.length === 0 &&
    input.canonical.domainTags.length === 0 &&
    input.canonical.configBounds.length === 0
  )
    push({
      target: "<canonical>",
      artifact: "<canonical>",
      section: "input",
      field: "canonical",
      expected: "at least one struct, error code, domain tag, or config bound",
      actual: "empty canonical spec",
      code: "vacuous-canonical-spec",
      message: "Canonical ABI specification cannot be vacuous",
    });

  const requiredSet = new Set<string>();
  for (const t of input.requiredTargets) {
    if (requiredSet.has(t))
      push({
        target: t,
        artifact: "<targets>",
        section: "targets",
        field: "requiredTargets",
        expected: "unique target name",
        actual: t,
        code: "duplicate-target",
        message: `Duplicate required target ${t}`,
      });
    requiredSet.add(t);
  }
  if (requiredSet.size < 2)
    push({
      target: "<targets>",
      artifact: "<targets>",
      section: "targets",
      field: "requiredTargets",
      expected: ">= 2 distinct targets",
      actual: String(requiredSet.size),
      code: "insufficient-targets",
      message: "ABI seam requires at least 2 distinct declared targets",
    });

  const certifiedByTarget = new Map<string, AbiCertifiedArtifact>();
  for (const cert of input.certifiedArtifacts) {
    if (certifiedByTarget.has(cert.target))
      push({
        target: cert.target,
        artifact: cert.artifact,
        section: "artifact",
        field: "certifiedArtifacts",
        expected: "unique certified artifact per target",
        actual: cert.target,
        code: "duplicate-target",
        message: `Duplicate certified artifact entry for target ${cert.target}`,
      });
    else certifiedByTarget.set(cert.target, cert);
    if (!requiredSet.has(cert.target))
      push({
        target: cert.target,
        artifact: cert.artifact,
        section: "artifact",
        field: "certifiedArtifacts",
        expected: "declared required target",
        actual: cert.target,
        code: "undeclared-target",
        message: `Certified artifact references undeclared target ${cert.target}`,
      });
  }

  const targetByName = new Map<string, AbiTargetManifest>();
  for (const tm of input.targets) {
    if (targetByName.has(tm.target))
      push({
        target: tm.target,
        artifact: tm.artifact,
        section: "targets",
        field: "targets",
        expected: "unique target manifest",
        actual: tm.target,
        code: "duplicate-target",
        message: `Duplicate target manifest for ${tm.target}`,
      });
    else targetByName.set(tm.target, tm);
    if (!requiredSet.has(tm.target))
      push({
        target: tm.target,
        artifact: tm.artifact,
        section: "targets",
        field: "targets",
        expected: "declared required target",
        actual: tm.target,
        code: "undeclared-target",
        message: `Target manifest supplied for undeclared target ${tm.target}`,
      });
  }

  const canonStructs = checkStructSoundness(
    "<canonical>",
    "<canonical>",
    input.canonical.structs,
    push
  );
  const canonErrors = checkErrorTableSoundness(
    "<canonical>",
    "<canonical>",
    input.canonical.errorCodes,
    push
  );
  const canonTags = checkDomainTagsSoundness(
    "<canonical>",
    "<canonical>",
    input.canonical.domainTags,
    push
  );
  const canonBounds = checkConfigBoundsSoundness(
    "<canonical>",
    "<canonical>",
    input.canonical.configBounds,
    push
  );

  const targetDigests: Array<AbiTargetDigestSummary> = [];
  const checkedTargets: Array<string> = [];

  for (const reqTarget of Arr.sort([...requiredSet], Order.String)) {
    const cert = certifiedByTarget.get(reqTarget);
    const tm = targetByName.get(reqTarget);
    if (cert === undefined)
      push({
        target: reqTarget,
        artifact: tm?.artifact ?? "<missing>",
        section: "artifact",
        field: "artifactDigest",
        expected: "certified artifact digest",
        actual: "<missing>",
        code: "missing-artifact-digest",
        message: `Missing certified artifact digest for target ${reqTarget}`,
      });
    if (tm === undefined) {
      push({
        target: reqTarget,
        artifact: cert?.artifact ?? "<missing>",
        section: "targets",
        field: reqTarget,
        expected: reqTarget,
        actual: "<missing>",
        code: "missing-target",
        message: `Missing target manifest for required target ${reqTarget}`,
      });
      continue;
    }
    checkedTargets.push(reqTarget);
    targetDigests.push({
      target: tm.target,
      artifact: tm.artifact,
      artifactDigest: tm.artifactDigest,
      schemaDigest: canonicalSpecDigest({
        structs: tm.structs,
        errorCodes: tm.errorCodes,
        domainTags: tm.domainTags,
        configBounds: tm.configBounds,
      }),
    });
    if (cert !== undefined) {
      if (tm.artifact !== cert.artifact || tm.artifactKind !== cert.kind)
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "artifact",
          field: "artifact",
          expected: `${cert.kind}:${cert.artifact}`,
          actual: `${tm.artifactKind}:${tm.artifact}`,
          code: "artifact-digest-mismatch",
          message: `Target ${tm.target} artifact identity does not match certified artifact`,
        });
      if (tm.artifactDigest !== cert.digest)
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "artifact",
          field: "artifactDigest",
          expected: cert.digest,
          actual: tm.artifactDigest,
          code: "artifact-digest-mismatch",
          message: `Certified artifact digest mismatch for ${tm.target} (${tm.artifact})`,
        });
    }

    const obsStructs = checkStructSoundness(
      tm.target,
      tm.artifact,
      tm.structs,
      push
    );
    for (const [name, cs] of canonStructs) {
      const os = obsStructs.get(name);
      if (os === undefined)
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "struct",
          field: name,
          expected: `size=${String(cs.totalSize)},align=${String(cs.align)}`,
          actual: "<missing>",
          code: "missing-struct",
          message: `Target ${tm.target} is missing struct ${name}`,
        });
      else compareStructAgainstCanonical(tm.target, tm.artifact, cs, os, push);
    }
    for (const [name, os] of obsStructs)
      if (!canonStructs.has(name))
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "struct",
          field: name,
          expected: "<absent>",
          actual: `size=${String(os.totalSize)},align=${String(os.align)}`,
          code: "extra-struct",
          message: `Target ${tm.target} declares extra struct ${name}`,
        });

    const obsErrors = checkErrorTableSoundness(
      tm.target,
      tm.artifact,
      tm.errorCodes,
      push
    );
    for (const [name, ce] of canonErrors) {
      const oe = obsErrors.get(name);
      if (oe === undefined)
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "error-codes",
          field: name,
          expected: String(ce.code),
          actual: "<missing>",
          code: "error-code-mismatch",
          message: `Target ${tm.target} is missing error code ${name}`,
        });
      else if (oe.code !== ce.code)
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "error-codes",
          field: name,
          expected: String(ce.code),
          actual: String(oe.code),
          code: "error-code-mismatch",
          message: `Error code ${name} drifted in ${tm.target}`,
        });
    }
    for (const [name, oe] of obsErrors)
      if (!canonErrors.has(name))
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "error-codes",
          field: name,
          expected: "<absent>",
          actual: String(oe.code),
          code: "error-code-mismatch",
          message: `Target ${tm.target} defines undeclared error code ${name}`,
        });

    const obsTags = checkDomainTagsSoundness(
      tm.target,
      tm.artifact,
      tm.domainTags,
      push
    );
    for (const [name, cd] of canonTags) {
      const od = obsTags.get(name);
      if (od === undefined)
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "domain-tags",
          field: name,
          expected: `${cd.tag} (${cd.hex})`,
          actual: "<missing>",
          code: "domain-tag-mismatch",
          message: `Target ${tm.target} is missing Ed25519 domain tag ${name}`,
        });
      else if (od.tag !== cd.tag || od.hex !== cd.hex)
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "domain-tags",
          field: name,
          expected: `${cd.tag} (${cd.hex})`,
          actual: `${od.tag} (${od.hex})`,
          code: "domain-tag-mismatch",
          message: `Ed25519 domain tag ${name} drifted in ${tm.target}`,
        });
    }
    for (const [name, od] of obsTags)
      if (!canonTags.has(name))
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "domain-tags",
          field: name,
          expected: "<absent>",
          actual: `${od.tag} (${od.hex})`,
          code: "domain-tag-mismatch",
          message: `Target ${tm.target} defines undeclared Ed25519 domain tag ${name}`,
        });

    const obsBounds = checkConfigBoundsSoundness(
      tm.target,
      tm.artifact,
      tm.configBounds,
      push
    );
    for (const [key, cb] of canonBounds) {
      const ob = obsBounds.get(key);
      if (ob === undefined) {
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "config-bounds",
          field: key,
          expected: `v${String(cb.bound.version)}:[${cb.bound.min}, ${cb.bound.max}]`,
          actual: "<missing>",
          code: "config-bound-drift",
          message: `Target ${tm.target} is missing config bound ${key}`,
        });
        continue;
      }
      if (ob.bound.version !== cb.bound.version)
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "config-bounds",
          field: key,
          expected: String(cb.bound.version),
          actual: String(ob.bound.version),
          code: "config-version-drift",
          message: `Config bound ${key} version drifted in ${tm.target}`,
        });
      if ((ob.bound.scale ?? null) !== (cb.bound.scale ?? null))
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "config-bounds",
          field: key,
          expected:
            cb.bound.scale === undefined ? "<none>" : String(cb.bound.scale),
          actual:
            ob.bound.scale === undefined ? "<none>" : String(ob.bound.scale),
          code: "config-bound-drift",
          message: `Config bound ${key} scale drifted in ${tm.target}`,
        });
      const minCmp = compareDecimal(ob.minParsed, cb.minParsed);
      const maxCmp = compareDecimal(ob.maxParsed, cb.maxParsed);
      if (minCmp === -1 || maxCmp === 1)
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "config-bounds",
          field: key,
          expected: `[${cb.bound.min}, ${cb.bound.max}]`,
          actual: `[${ob.bound.min}, ${ob.bound.max}]`,
          code: "config-bound-widened",
          message: `Config bound ${key} widened in ${tm.target}`,
        });
      else if (minCmp === 1 || maxCmp === -1)
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "config-bounds",
          field: key,
          expected: `[${cb.bound.min}, ${cb.bound.max}]`,
          actual: `[${ob.bound.min}, ${ob.bound.max}]`,
          code: "config-bound-drift",
          message: `Config bound ${key} drifted in ${tm.target}`,
        });
    }
    for (const [key, ob] of obsBounds)
      if (!canonBounds.has(key))
        push({
          target: tm.target,
          artifact: tm.artifact,
          section: "config-bounds",
          field: key,
          expected: "<absent>",
          actual: `v${String(ob.bound.version)}:[${ob.bound.min}, ${ob.bound.max}]`,
          code: "config-bound-drift",
          message: `Target ${tm.target} declares extra config bound ${key}`,
        });
  }

  return buildVerdict({
    checkedTargets,
    canonicalDigest,
    targetDigests,
    findings,
  });
};

export const evaluateAbiSchemaDigestJson = (raw: string): AbiSchemaVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return refuseInput(parsed.failure.message);
  const decoded = S.decodeUnknownResult(AbiSchemaDigestInput)(
    parsed.success,
    strict
  );
  return Result.isFailure(decoded)
    ? refuseInput(`Invalid ABI schema digest input: ${decoded.failure.message}`)
    : evaluateAbiSchemaDigest(decoded.success);
};
