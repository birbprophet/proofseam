import * as Arr from "effect/Array";

import type {
  AbiCertifiedArtifact,
  AbiErrorCodeEntry,
  AbiFieldLayout,
  AbiSchemaDigestInput,
  AbiSchemaFinding,
  AbiStructLayout,
  AbiTargetManifest,
  ValidatedConfigBound,
} from "./abi-schema-digest-schema.ts";

const compareStructFields = (
  target: string,
  artifact: string,
  canon: AbiStructLayout,
  obs: AbiStructLayout,
  push: (f: AbiSchemaFinding) => void
) => {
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

const indexTargetsAndArtifacts = (
  input: AbiSchemaDigestInput,
  requiredSet: ReadonlySet<string>,
  push: (f: AbiSchemaFinding) => void
) => {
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

  return { certifiedByTarget, targetByName };
};

const compareTargetErrorsAndTags = (i: {
  readonly target: string;
  readonly artifact: string;
  readonly canonErrors: ReadonlyMap<string, AbiErrorCodeEntry>;
  readonly obsErrors: ReadonlyMap<string, AbiErrorCodeEntry>;
  readonly canonTags: ReadonlyMap<
    string,
    { readonly tag: string; readonly hex: string }
  >;
  readonly obsTags: ReadonlyMap<
    string,
    { readonly tag: string; readonly hex: string }
  >;
  readonly push: (f: AbiSchemaFinding) => void;
}) => {
  const { target, artifact, canonErrors, obsErrors, canonTags, obsTags, push } =
    i;
  for (const [name, ce] of canonErrors) {
    const oe = obsErrors.get(name);
    if (oe === undefined)
      push({
        target,
        artifact,
        section: "error-codes",
        field: name,
        expected: String(ce.code),
        actual: "<missing>",
        code: "error-code-mismatch",
        message: `Target ${target} is missing error code ${name}`,
      });
    else if (oe.code !== ce.code)
      push({
        target,
        artifact,
        section: "error-codes",
        field: name,
        expected: String(ce.code),
        actual: String(oe.code),
        code: "error-code-mismatch",
        message: `Error code ${name} drifted in ${target}`,
      });
  }
  for (const [name, oe] of obsErrors)
    if (!canonErrors.has(name))
      push({
        target,
        artifact,
        section: "error-codes",
        field: name,
        expected: "<absent>",
        actual: String(oe.code),
        code: "error-code-mismatch",
        message: `Target ${target} defines undeclared error code ${name}`,
      });

  for (const [name, cd] of canonTags) {
    const od = obsTags.get(name);
    if (od === undefined)
      push({
        target,
        artifact,
        section: "domain-tags",
        field: name,
        expected: `${cd.tag} (${cd.hex})`,
        actual: "<missing>",
        code: "domain-tag-mismatch",
        message: `Target ${target} is missing Ed25519 domain tag ${name}`,
      });
    else if (od.tag !== cd.tag || od.hex !== cd.hex)
      push({
        target,
        artifact,
        section: "domain-tags",
        field: name,
        expected: `${cd.tag} (${cd.hex})`,
        actual: `${od.tag} (${od.hex})`,
        code: "domain-tag-mismatch",
        message: `Ed25519 domain tag ${name} drifted in ${target}`,
      });
  }
  for (const [name, od] of obsTags)
    if (!canonTags.has(name))
      push({
        target,
        artifact,
        section: "domain-tags",
        field: name,
        expected: "<absent>",
        actual: `${od.tag} (${od.hex})`,
        code: "domain-tag-mismatch",
        message: `Target ${target} defines undeclared Ed25519 domain tag ${name}`,
      });
};

const checkBoundMetadata = (i: {
  readonly target: string;
  readonly artifact: string;
  readonly key: string;
  readonly cb: ValidatedConfigBound;
  readonly ob: ValidatedConfigBound;
  readonly push: (f: AbiSchemaFinding) => void;
}) => {
  const { target, artifact, key, cb, ob, push } = i;
  if (ob.bound.version !== cb.bound.version)
    push({
      target,
      artifact,
      section: "config-bounds",
      field: key,
      expected: String(cb.bound.version),
      actual: String(ob.bound.version),
      code: "config-version-drift",
      message: `Config bound ${key} version drifted in ${target}`,
    });
  if ((ob.bound.scale ?? null) !== (cb.bound.scale ?? null))
    push({
      target,
      artifact,
      section: "config-bounds",
      field: key,
      expected:
        cb.bound.scale === undefined ? "<none>" : String(cb.bound.scale),
      actual: ob.bound.scale === undefined ? "<none>" : String(ob.bound.scale),
      code: "config-bound-drift",
      message: `Config bound ${key} scale drifted in ${target}`,
    });
};

const reportExtraBounds = (i: {
  readonly target: string;
  readonly artifact: string;
  readonly canonBounds: ReadonlyMap<string, ValidatedConfigBound>;
  readonly obsBounds: ReadonlyMap<string, ValidatedConfigBound>;
  readonly push: (f: AbiSchemaFinding) => void;
}) => {
  const { target, artifact, canonBounds, obsBounds, push } = i;
  for (const [key, ob] of obsBounds)
    if (!canonBounds.has(key))
      push({
        target,
        artifact,
        section: "config-bounds",
        field: key,
        expected: "<absent>",
        actual: `v${String(ob.bound.version)}:[${ob.bound.min}, ${ob.bound.max}]`,
        code: "config-bound-drift",
        message: `Target ${target} declares extra config bound ${key}`,
      });
};

const reportMissingAndExtraStructs = (i: {
  readonly target: string;
  readonly artifact: string;
  readonly canonStructs: ReadonlyMap<string, AbiStructLayout>;
  readonly obsStructs: ReadonlyMap<string, AbiStructLayout>;
  readonly onMatch: (cs: AbiStructLayout, os: AbiStructLayout) => void;
  readonly push: (f: AbiSchemaFinding) => void;
}) => {
  const { target, artifact, canonStructs, obsStructs, onMatch, push } = i;
  for (const [name, cs] of canonStructs) {
    const os = obsStructs.get(name);
    if (os === undefined)
      push({
        target,
        artifact,
        section: "struct",
        field: name,
        expected: `size=${String(cs.totalSize)},align=${String(cs.align)}`,
        actual: "<missing>",
        code: "missing-struct",
        message: `Target ${target} is missing struct ${name}`,
      });
    else onMatch(cs, os);
  }
  for (const [name, os] of obsStructs)
    if (!canonStructs.has(name))
      push({
        target,
        artifact,
        section: "struct",
        field: name,
        expected: "<absent>",
        actual: `size=${String(os.totalSize)},align=${String(os.align)}`,
        code: "extra-struct",
        message: `Target ${target} declares extra struct ${name}`,
      });
};

export const abiCompareOps = {
  compareStructFields,
  indexTargetsAndArtifacts,
  compareTargetErrorsAndTags,
  checkBoundMetadata,
  reportExtraBounds,
  reportMissingAndExtraStructs,
};
