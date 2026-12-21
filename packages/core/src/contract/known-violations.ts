import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { Sha256Digest, WellFormedString, WellFormedText } from "./text.ts";

export const KNOWN_VIOLATIONS_SCHEMA_VERSION = "proofseam-known-violations/1";
export const KnownViolationEntry = S.Struct({
  seamId: S.optionalKey(WellFormedString),
  theorem: S.optionalKey(WellFormedString),
  witnessHash: Sha256Digest,
  owner: WellFormedString,
  reason: WellFormedText,
}).check(
  S.makeFilter(
    (entry) =>
      entry.seamId !== undefined ||
      entry.theorem !== undefined ||
      "known violation requires seamId or theorem"
  )
);
export type KnownViolationEntry = typeof KnownViolationEntry.Type;
export const KnownViolationsManifest = S.Struct({
  schemaVersion: S.optionalKey(S.Literal(KNOWN_VIOLATIONS_SCHEMA_VERSION)),
  version: S.optionalKey(S.Literal(1)),
  entries: S.Array(KnownViolationEntry),
});
export type KnownViolationsManifest = typeof KnownViolationsManifest.Type;
const strict = { onExcessProperty: "error" } as const;
const parseJson = S.decodeUnknownResult(S.fromJsonString(S.Unknown));
export const decodeKnownViolations = (input: unknown) =>
  S.decodeUnknownResult(KnownViolationsManifest)(
    Arr.isArray(input) ? { entries: input } : input,
    strict
  );
export const decodeKnownViolationsJson = (raw: string) =>
  Result.flatMap(parseJson(raw), decodeKnownViolations);
export const KnownViolationAnnotation = S.Struct({
  key: S.String,
  witnessHash: S.optionalKey(Sha256Digest),
  status: S.Literals([
    "known-violation",
    "new-violation",
    "changed-witness",
    "stale-known-violation",
  ]),
  code: S.String,
  owner: S.optionalKey(S.String),
  reason: S.optionalKey(S.String),
  expectedWitnessHash: S.optionalKey(Sha256Digest),
});
export type KnownViolationAnnotation = typeof KnownViolationAnnotation.Type;
