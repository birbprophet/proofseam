import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { abiCompareOps } from "./abi-schema-digest-compare.ts";
import {
  ABI_SCHEMA_DIGEST_VERSION,
  AbiArtifactKind,
  AbiCanonicalSpec,
  AbiCertifiedArtifact,
  AbiConfigBound,
  AbiConfigKind,
  AbiDomainTag,
  AbiEndianness,
  AbiErrorCodeEntry,
  AbiFieldLayout,
  AbiFindingSection,
  AbiSchemaDigestInput,
  AbiSchemaFinding,
  abiSchemaOps,
  AbiSchemaVerdict,
  AbiSchemaViolationCode,
  AbiSignedness,
  AbiStructLayout,
  AbiTargetDigestSummary,
  AbiTargetManifest,
} from "./abi-schema-digest-schema.ts";
import { parseStrictJson } from "./strict-json.ts";
import { strict } from "./text.ts";

export {
  ABI_SCHEMA_DIGEST_VERSION,
  AbiArtifactKind,
  AbiCanonicalSpec,
  AbiCertifiedArtifact,
  AbiConfigBound,
  AbiConfigKind,
  AbiDomainTag,
  AbiEndianness,
  AbiErrorCodeEntry,
  AbiFieldLayout,
  AbiFindingSection,
  AbiSchemaDigestInput,
  AbiSchemaFinding,
  AbiSchemaVerdict,
  AbiSchemaViolationCode,
  AbiSignedness,
  AbiStructLayout,
  AbiTargetDigestSummary,
  AbiTargetManifest,
};

const isPow2 = (n: number): boolean => {
  if (!Number.isSafeInteger(n) || n < 1) return false;
  const b = BigInt(n);
  return (b & (b - 1n)) === 0n;
};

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
    const derivedHex = abiSchemaOps.utf8ToHex(d.tag);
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
  abiCompareOps.compareStructFields(target, artifact, canon, obs, push);
};

export const evaluateAbiSchemaDigest = (
  raw: AbiSchemaDigestInput
): AbiSchemaVerdict => {
  const decoded = S.decodeResult(AbiSchemaDigestInput)(raw, strict);
  if (Result.isFailure(decoded))
    return abiSchemaOps.refuseInput(decoded.failure.message);
  const input = decoded.success;
  const findings: Array<AbiSchemaFinding> = [];
  const push = (f: AbiSchemaFinding) => {
    findings.push(f);
  };
  const canonicalDigest = abiSchemaOps.canonicalSpecDigest(input.canonical);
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

  const { certifiedByTarget, targetByName } =
    abiCompareOps.indexTargetsAndArtifacts(input, requiredSet, push);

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
  const canonBounds = abiSchemaOps.checkConfigBoundsSoundness(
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
      schemaDigest: abiSchemaOps.canonicalSpecDigest({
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
    abiCompareOps.reportMissingAndExtraStructs({
      target: tm.target,
      artifact: tm.artifact,
      canonStructs,
      obsStructs,
      onMatch: (cs, os) =>
        compareStructAgainstCanonical(tm.target, tm.artifact, cs, os, push),
      push,
    });

    const obsErrors = checkErrorTableSoundness(
      tm.target,
      tm.artifact,
      tm.errorCodes,
      push
    );
    const obsTags = checkDomainTagsSoundness(
      tm.target,
      tm.artifact,
      tm.domainTags,
      push
    );
    abiCompareOps.compareTargetErrorsAndTags({
      target: tm.target,
      artifact: tm.artifact,
      canonErrors,
      obsErrors,
      canonTags,
      obsTags,
      push,
    });

    const obsBounds = abiSchemaOps.checkConfigBoundsSoundness(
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
      abiCompareOps.checkBoundMetadata({
        target: tm.target,
        artifact: tm.artifact,
        key,
        cb,
        ob,
        push,
      });
      const minCmp = abiSchemaOps.compareDecimal(ob.minParsed, cb.minParsed);
      const maxCmp = abiSchemaOps.compareDecimal(ob.maxParsed, cb.maxParsed);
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
    abiCompareOps.reportExtraBounds({
      target: tm.target,
      artifact: tm.artifact,
      canonBounds,
      obsBounds,
      push,
    });
  }

  return abiSchemaOps.buildVerdict({
    checkedTargets,
    canonicalDigest,
    targetDigests,
    findings,
  });
};

export const evaluateAbiSchemaDigestJson = (raw: string): AbiSchemaVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return abiSchemaOps.refuseInput(parsed.failure.message);
  const decoded = S.decodeUnknownResult(AbiSchemaDigestInput)(
    parsed.success,
    strict
  );
  return Result.isFailure(decoded)
    ? abiSchemaOps.refuseInput(
        `Invalid ABI schema digest input: ${decoded.failure.message}`
      )
    : evaluateAbiSchemaDigest(decoded.success);
};
