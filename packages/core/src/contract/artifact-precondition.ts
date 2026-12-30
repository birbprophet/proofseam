import {
  closeSync,
  constants,
  fstatSync,
  lstatSync,
  openSync,
  readFileSync,
  realpathSync,
} from "node:fs";
import * as P from "node:path";

import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  isNonBlankWellFormed,
  isPlainRecord,
  NonBlankWellFormedString as NB,
} from "./seam-value.ts";
import { isConfinedPath } from "./source-glob.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  by,
  decodeStrict,
  digestOf,
  Sha256Digest as H,
  isUnique,
  kit,
  Nat,
  Pos,
  sha256Digest,
  WellFormedText as Txt,
} from "./text.ts";
import { encodeTraceJson, lengthFrame } from "./transcript.ts";

export const ARTIFACT_PRECONDITION_SCHEMA_VERSION =
  "artifact-precondition-seam/1" as const;
export const ARTIFACT_CACHE_ENTRY_SCHEMA_VERSION =
  "artifact-cache-entry/1" as const;
export const MAX_ARTIFACT_PATH_LENGTH = 512;
export const MAX_ARTIFACT_READ_BYTES = 268_435_456;
export const MAX_ARTIFACT_HEADER_BYTES = 4096;
export const MAX_PRECONDITION_CHECKS = 128;
export const MAX_PRECONDITION_ARTIFACTS = 256;
export const MAX_PRECONDITION_INPUTS = 512;
export const MAX_PRECONDITION_CONTROLS = 128;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const OPEN_NOFOLLOW_FLAGS =
  constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK;

const hasControlChar = (s: string): boolean => {
  for (let i = 0; i < s.length; i += 1) {
    const code = Option.getOrElse(Str.charCodeAt(i)(s), () => -1);
    if (code >= 0 && (code <= 0x1f || code === 0x7f)) return true;
  }
  return false;
};

const encodeJsonString = S.encodeSync(S.fromJsonString(S.Unknown));

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);
const StrictPos = Pos.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "limit cannot be -0")
);

export const ArtifactRepoPath = NB.check(
  S.makeFilter((p: string) => {
    if (p.length > MAX_ARTIFACT_PATH_LENGTH)
      return `path exceeds ${String(MAX_ARTIFACT_PATH_LENGTH)} characters`;
    if (Str.trim(p) !== p || hasControlChar(p))
      return "path must be trimmed and contain no control characters";
    if (!isConfinedPath(p))
      return "path must be relative and confined to the root directory";
    const segments = Str.split("/")(p);
    if (Arr.some(segments, (seg) => seg === "" || seg === "."))
      return "path must not contain empty or . segments";
    return true;
  })
);
export type ArtifactRepoPath = typeof ArtifactRepoPath.Type;

export const ArtifactKind = Lit([
  "wasm",
  "native",
  "native-elf",
  "native-macho",
  "native-pe",
  "olean",
  "script",
  "data",
]);
export type ArtifactKind = typeof ArtifactKind.Type;

export const ArtifactStatus = Lit([
  "ready",
  "missing",
  "empty",
  "not-regular-file",
  "wrong-kind",
  "stale",
  "unknown",
]);
export type ArtifactStatus = typeof ArtifactStatus.Type;

export const ArtifactInputDigest = St({
  path: ArtifactRepoPath,
  contentDigest: H,
});
export type ArtifactInputDigest = typeof ArtifactInputDigest.Type;

export const ArtifactToolVersion = St({
  name: NB,
  version: NB,
});
export type ArtifactToolVersion = typeof ArtifactToolVersion.Type;

export const ArtifactEnvEntry = St({
  name: NB,
  value: Txt,
});
export type ArtifactEnvEntry = typeof ArtifactEnvEntry.Type;

export const BuildCacheKeyInput = St({
  artifactKind: ArtifactKind,
  inputs: S.NonEmptyArray(ArtifactInputDigest),
  toolVersions: S.NonEmptyArray(ArtifactToolVersion),
  command: NB,
  flags: A(Txt),
  target: NB,
  env: A(ArtifactEnvEntry),
  formatVersion: NB,
}).check(
  S.makeFilter((spec) => {
    if (!isUnique(Arr.map(spec.inputs, (i) => i.path)))
      return "duplicate input path in build cache key";
    if (!isUnique(Arr.map(spec.toolVersions, (t) => t.name)))
      return "duplicate tool name in build cache key";
    if (!isUnique(Arr.map(spec.env, (e) => e.name)))
      return "duplicate env name in build cache key";
    return true;
  })
);
export type BuildCacheKeyInput = typeof BuildCacheKeyInput.Type;

export const ArtifactBuildRecord = St({
  cacheKey: H,
  inputsDigest: H,
  artifactDigest: H,
  formatVersion: NB,
});
export type ArtifactBuildRecord = typeof ArtifactBuildRecord.Type;

export const ArtifactDeclaration = St({
  id: NB,
  path: ArtifactRepoPath,
  kind: ArtifactKind,
  buildCommand: NB,
  recipe: BuildCacheKeyInput,
});
export type ArtifactDeclaration = typeof ArtifactDeclaration.Type;

export const TimeLimitOvercommitPolicy = Lit([
  "reject-sum-exceeding-total",
  "cap-by-remaining",
]);
export type TimeLimitOvercommitPolicy = typeof TimeLimitOvercommitPolicy.Type;

export const CheckTimeLimitPolicy = St({
  totalLimitMs: StrictPos,
  overcommitPolicy: Opt(TimeLimitOvercommitPolicy),
});
export type CheckTimeLimitPolicy = typeof CheckTimeLimitPolicy.Type;

export const CheckPreconditionDeclaration = St({
  checkId: NB,
  limitMs: StrictPos,
  artifacts: S.NonEmptyArray(ArtifactDeclaration),
});
export type CheckPreconditionDeclaration =
  typeof CheckPreconditionDeclaration.Type;

export const NonRegularDetail = Lit([
  "symlink",
  "symlink-parent",
  "directory",
  "fifo",
  "socket",
  "device",
  "other",
]);
export type NonRegularDetail = typeof NonRegularDetail.Type;

export const ArtifactFileObservation = S.TaggedUnion({
  missing: { path: ArtifactRepoPath },
  "not-regular-file": { path: ArtifactRepoPath, detail: NonRegularDetail },
  unreadable: { path: ArtifactRepoPath, detail: NB },
  file: {
    path: ArtifactRepoPath,
    sizeBytes: StrictNat,
    sha256: H,
    headerHex: S.String.check(S.isPattern(/^(?:[0-9a-f]{2})*$/u)),
  },
});
export type ArtifactFileObservation = typeof ArtifactFileObservation.Type;

export const ArtifactObservation = St({
  artifactId: NB,
  file: ArtifactFileObservation,
  buildRecord: S.NullOr(ArtifactBuildRecord),
});
export type ArtifactObservation = typeof ArtifactObservation.Type;

export const InputObservation = St({
  path: ArtifactRepoPath,
  file: ArtifactFileObservation,
});
export type InputObservation = typeof InputObservation.Type;

export const CacheEntryMetadata = St({
  schemaVersion: L(ARTIFACT_CACHE_ENTRY_SCHEMA_VERSION),
  entryKind: L("build-artifact"),
  cacheKey: H,
  formatVersion: NB,
  artifactKind: ArtifactKind,
  inputsDigest: H,
  artifactDigest: H,
  sizeBytes: StrictPos,
  complete: L(true),
});
export type CacheEntryMetadata = typeof CacheEntryMetadata.Type;

export const CacheMissReason = Lit([
  "missing",
  "empty",
  "not-regular-file",
  "wrong-kind",
  "damaged-entry",
  "partial-entry",
  "foreign-entry",
  "malformed-metadata",
  "check-result-not-cacheable",
  "unreadable",
]);
export type CacheMissReason = typeof CacheMissReason.Type;

export const CacheEntryObservation = St({
  entryId: NB,
  expectedKey: H,
  expectedKind: ArtifactKind,
  expectedFormatVersion: NB,
  expectedInputsDigest: H,
  metadataJson: S.NullOr(S.String),
  file: ArtifactFileObservation,
});
export type CacheEntryObservation = typeof CacheEntryObservation.Type;

export const CacheLookupResult = S.TaggedUnion({
  hit: {
    entryId: NB,
    cacheKey: H,
    artifactDigest: H,
    inputsDigest: H,
    formatVersion: NB,
    sizeBytes: StrictPos,
  },
  miss: {
    entryId: NB,
    reason: CacheMissReason,
    cacheKey: H,
    message: NB,
  },
});
export type CacheLookupResult = typeof CacheLookupResult.Type;

export const RawCheckOutcome = Lit(["passed", "failed", "skipped", "cached"]);
export type RawCheckOutcome = typeof RawCheckOutcome.Type;

export const CleanupProbeMethod = Lit([
  "pgid-esrch",
  "pidfd-exit",
  "cgroup-empty",
]);
export type CleanupProbeMethod = typeof CleanupProbeMethod.Type;

export const RunnerCleanupProof = St({
  spawnedInOwnProcessGroup: S.Boolean,
  pgid: StrictPos,
  termSent: S.Boolean,
  termSentAtNs: S.NullOr(S.String.check(S.isPattern(/^(?:0|[1-9][0-9]*)$/u))),
  killSent: S.Boolean,
  killSentAtNs: S.NullOr(S.String.check(S.isPattern(/^(?:0|[1-9][0-9]*)$/u))),
  groupExited: S.Boolean,
  reapedRootPid: S.Boolean,
  remainingGroupPids: A(StrictPos),
  stdoutClosed: S.Boolean,
  stderrClosed: S.Boolean,
  probeMethod: CleanupProbeMethod,
  observedAtNs: S.String.check(S.isPattern(/^(?:0|[1-9][0-9]*)$/u)),
});
export type RunnerCleanupProof = typeof RunnerCleanupProof.Type;

export interface MonotonicClock {
  readonly nowNs: () => bigint;
}

export const TimeLimitObservation = St({
  checkId: NB,
  runStartNs: S.String.check(S.isPattern(/^(?:0|[1-9][0-9]*)$/u)),
  checkStartNs: S.String.check(S.isPattern(/^(?:0|[1-9][0-9]*)$/u)),
  checkEndNs: S.String.check(S.isPattern(/^(?:0|[1-9][0-9]*)$/u)),
  rawOutcome: RawCheckOutcome,
  cleanupProof: S.NullOr(RunnerCleanupProof),
});
export type TimeLimitObservation = typeof TimeLimitObservation.Type;

export const TimeLimitStatus = Lit(["completed", "failed"]);
export type TimeLimitStatus = typeof TimeLimitStatus.Type;

export const TimeLimitReason = Lit([
  "ok",
  "check-failed",
  "timeout",
  "run-timeout",
  "non-monotonic-clock",
  "invalid-limit",
  "check-limit-exceeds-total",
  "limit-sum-exceeds-total",
  "cleanup-unproved",
]);
export type TimeLimitReason = typeof TimeLimitReason.Type;

export const TimeLimitEvaluation = St({
  checkId: NB,
  status: TimeLimitStatus,
  reportedOutcome: RawCheckOutcome,
  reason: TimeLimitReason,
  effectiveLimitMs: S.NullOr(StrictPos),
  elapsedNs: S.NullOr(S.String),
  runElapsedNs: S.NullOr(S.String),
  cleanupIssues: A(NB),
  message: NB,
});
export type TimeLimitEvaluation = typeof TimeLimitEvaluation.Type;

export const PRECONDITION_RULES = [
  "missing-artifact",
  "empty-artifact",
  "regular-file-only",
  "artifact-kind-magic",
  "input-digest-freshness",
  "tool-and-recipe-key",
  "time-limit-enforcement",
  "cache-entry-integrity",
] as const;
export const PreconditionRule = Lit(PRECONDITION_RULES);
export type PreconditionRule = typeof PreconditionRule.Type;

export const ControlMutation = S.TaggedUnion({
  "delete-artifact": {},
  "truncate-artifact": {},
  "replace-with-symlink": {},
  "corrupt-magic": {},
  "change-input": { newDigest: H },
  "upgrade-tool": { newVersion: NB },
  "hit-time-limit": { deltaNs: S.String.check(S.isPattern(/^-?[0-9]+$/u)) },
  "corrupt-cache-digest": { newDigest: H },
  "mark-cache-partial": {},
  "swap-cache-key": { newKey: H },
});
export type ControlMutation = typeof ControlMutation.Type;

export const PlantedControl = St({
  id: NB,
  rule: PreconditionRule,
  mutation: ControlMutation,
});
export type PlantedControl = typeof PlantedControl.Type;

export const UNCAPTURED_CACHE_INPUTS = [
  {
    id: "undeclared-input-file",
    blindSpot:
      "Files read by the build command that are not listed in declared inputs",
    runnerObligation:
      "Isolate builds to declared inputs or trace filesystem reads and fail closed on undeclared reads",
  },
  {
    id: "undeclared-env-var",
    blindSpot:
      "Environment variables read by the build command that are omitted from env",
    runnerObligation:
      "Scrub the child environment to an explicit allowlist matching env plus fixed inert defaults",
  },
  {
    id: "tool-binary-substitution",
    blindSpot:
      "Compiler or linker binaries replaced in place while reporting the same version string",
    runnerObligation:
      "Pin and hash tool binaries or stage them with O_NOFOLLOW instead of trusting version strings alone",
  },
  {
    id: "implicit-network-fetch",
    blindSpot:
      "Remote resources fetched over the network during an artifact build",
    runnerObligation:
      "Disable network access during builds and require pinned vendored or locked dependencies",
  },
  {
    id: "ambient-filesystem-state",
    blindSpot:
      "System headers, shared libraries, locale, timezone, or shared temp directories outside the workspace",
    runnerObligation:
      "Run builds in a private mount namespace with fixed LC_ALL=C, TZ=UTC, and a private temp directory",
  },
  {
    id: "nondeterministic-build-output",
    blindSpot:
      "Timestamps, random seeds, build ordering, or non-reproducible metadata embedded in outputs",
    runnerObligation:
      "Apply reproducible-build flags and fixed SOURCE_DATE_EPOCH, and reject digest drift",
  },
  {
    id: "caller-supplied-cwd-path",
    blindSpot:
      "Absolute checkout paths embedded into debug information or dynamic library search paths",
    runnerObligation:
      "Build under a canonical virtual mount path or normalize path prefixes in outputs",
  },
  {
    id: "post-check-toctou-swap",
    blindSpot:
      "Artifact or cache files swapped on disk between precondition check and check execution",
    runnerObligation:
      "Open with O_NOFOLLOW, read and hash once, and stage the verified bytes read-only into the sandbox",
  },
] as const;

export const ArtifactPreconditionViolationCode = Lit([
  "invalid-input",
  "empty-declaration",
  "duplicate-check",
  "duplicate-artifact",
  "duplicate-input",
  "duplicate-cache-entry",
  "missing-artifact",
  "empty-artifact",
  "not-regular-file",
  "wrong-kind",
  "stale",
  "unknown",
  "cache-miss",
  "time-limit-violation",
  "unread-source",
  "missing-control",
  "duplicate-control",
  "noop-control",
  "unnoticed-control",
  "cross-rule-control",
]);
export type ArtifactPreconditionViolationCode =
  typeof ArtifactPreconditionViolationCode.Type;

export const ArtifactPreconditionFinding = St({
  code: ArtifactPreconditionViolationCode,
  checkId: NB,
  artifactId: NB,
  rule: Opt(PreconditionRule),
  buildCommand: Opt(NB),
  message: NB,
});
export type ArtifactPreconditionFinding =
  typeof ArtifactPreconditionFinding.Type;

export const ArtifactCheckResult = St({
  checkId: NB,
  artifactId: NB,
  path: ArtifactRepoPath,
  status: ArtifactStatus,
  detailCode: NB,
  buildCommand: NB,
  message: NB,
});
export type ArtifactCheckResult = typeof ArtifactCheckResult.Type;

export const ControlCheckResult = St({
  controlId: NB,
  rule: PreconditionRule,
  noticed: S.Boolean,
  detectedRules: A(PreconditionRule),
  message: NB,
});
export type ControlCheckResult = typeof ControlCheckResult.Type;

export const ArtifactPreconditionTotals = St({
  checks: StrictNat,
  artifacts: StrictNat,
  inputs: StrictNat,
  cacheEntries: StrictNat,
  timeLimitsChecked: StrictNat,
  controls: StrictNat,
  controlsPassed: StrictNat,
  unreadSources: StrictNat,
});
export type ArtifactPreconditionTotals = typeof ArtifactPreconditionTotals.Type;

export const ArtifactPreconditionInput = St({
  schemaVersion: L(ARTIFACT_PRECONDITION_SCHEMA_VERSION),
  seamId: NB,
  timePolicy: CheckTimeLimitPolicy,
  checks: A(CheckPreconditionDeclaration),
  artifactObservations: A(ArtifactObservation),
  inputObservations: A(InputObservation),
  cacheObservations: A(CacheEntryObservation),
  timeObservations: A(TimeLimitObservation),
  controls: A(PlantedControl),
});
export type ArtifactPreconditionInput = typeof ArtifactPreconditionInput.Type;

export const ArtifactPreconditionVerdict = St({
  schemaVersion: L(ARTIFACT_PRECONDITION_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  ready: S.Boolean,
  inputDigest: S.NullOr(H),
  checkedChecks: A(NB),
  checkedArtifacts: A(NB),
  checkedCacheEntries: A(NB),
  checkedControls: A(NB),
  uncheckedItems: A(NB),
  uncapturedInputs: A(NB),
  totals: ArtifactPreconditionTotals,
  artifactResults: A(ArtifactCheckResult),
  cacheResults: A(CacheLookupResult),
  timeLimitResults: A(TimeLimitEvaluation),
  controlResults: A(ControlCheckResult),
  violations: A(ArtifactPreconditionFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0) && v.ready === v.accepted
      ? undefined
      : "accepted and ready iff zero violations"
  )
);
export type ArtifactPreconditionVerdict =
  typeof ArtifactPreconditionVerdict.Type;

const EMPTY_TOTALS: ArtifactPreconditionTotals = {
  checks: 0,
  artifacts: 0,
  inputs: 0,
  cacheEntries: 0,
  timeLimitsChecked: 0,
  controls: 0,
  controlsPassed: 0,
  unreadSources: 0,
};

const UNCAPTURED_IDS: ReadonlyArray<string> = Arr.map(
  UNCAPTURED_CACHE_INPUTS,
  (u) => u.id
);

const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const frameStrings = (parts: ReadonlyArray<string>): string =>
  lengthFrame(
    String(parts.length),
    Arr.reduceRight(parts, "", (rest, part) => lengthFrame(part, rest))
  );

export const computeInputsDigest = (
  inputs: ReadonlyArray<ArtifactInputDigest>
): H => {
  const sorted = Arr.sort(
    inputs,
    by((i: ArtifactInputDigest) => i.path)
  );
  return sha256Digest(
    frameStrings([
      "proofseam:artifact-inputs/1",
      ...Arr.flatMap(sorted, (i) => [i.path, i.contentDigest]),
    ])
  );
};

export const encodeBuildCacheKeyPreimage = (
  spec: BuildCacheKeyInput
): string => {
  const sortedInputs = Arr.sort(
    spec.inputs,
    by((i: ArtifactInputDigest) => i.path)
  );
  const sortedTools = Arr.sort(
    spec.toolVersions,
    by((t: ArtifactToolVersion) => t.name)
  );
  const sortedEnv = Arr.sort(
    spec.env,
    by((e: ArtifactEnvEntry) => e.name)
  );
  return encodeTraceJson([
    "proofseam:build-artifact-cache-key/1",
    {
      artifactKind: spec.artifactKind,
      command: spec.command,
      env: Arr.map(sortedEnv, (e) => [e.name, e.value]),
      flags: spec.flags,
      formatVersion: spec.formatVersion,
      inputs: Arr.map(sortedInputs, (i) => [i.path, i.contentDigest]),
      target: spec.target,
      toolVersions: Arr.map(sortedTools, (t) => [t.name, t.version]),
    },
  ]);
};

const evaluateResolvedKey = (
  recipe: BuildCacheKeyInput,
  resolvedInputs: ReadonlyArray<ArtifactInputDigest>
): Result.Result<H, string> => {
  const [first, ...rest] = resolvedInputs;
  if (first === undefined) return Result.fail("artifact declares zero inputs");
  return tryComputeBuildCacheKey({ ...recipe, inputs: [first, ...rest] });
};

const isNonEmptyArray = <T>(
  xs: ReadonlyArray<T>
): xs is readonly [T, ...Array<T>] => xs.length > 0;

export const tryComputeBuildCacheKey = (
  spec: unknown
): Result.Result<H, string> => {
  const decoded = S.decodeUnknownResult(BuildCacheKeyInput)(spec, {
    onExcessProperty: "error",
  });
  if (Result.isFailure(decoded)) return Result.fail(decoded.failure.message);
  return Result.succeed(
    sha256Digest(encodeBuildCacheKeyPreimage(decoded.success))
  );
};

const hexToBytes = (hex: string): Uint8Array => {
  const len = hex.length / 2;
  const out = new Uint8Array(len);
  for (let i = 0; i < len; i += 1) {
    out[i] = Number.parseInt(Str.slice(i * 2, i * 2 + 2)(hex), 16);
  }
  return out;
};

const bytesToHex = (bytes: Uint8Array): string => {
  let out = "";
  for (const byte of bytes) {
    out += Str.padStart(2, "0")(byte.toString(16));
  }
  return out;
};

const startsWithBytes = (
  bytes: Uint8Array,
  prefix: ReadonlyArray<number>
): boolean => {
  if (bytes.length < prefix.length) return false;
  for (let i = 0; i < prefix.length; i += 1) {
    if (bytes[i] !== prefix[i]) return false;
  }
  return true;
};

const isElf = (bytes: Uint8Array): boolean =>
  bytes.length >= 16 && startsWithBytes(bytes, [0x7f, 0x45, 0x4c, 0x46]);

const MACHO_MAGICS: ReadonlyArray<ReadonlyArray<number>> = [
  [0xfe, 0xed, 0xfa, 0xce],
  [0xfe, 0xed, 0xfa, 0xcf],
  [0xce, 0xfa, 0xed, 0xfe],
  [0xcf, 0xfa, 0xed, 0xfe],
  [0xca, 0xfe, 0xba, 0xbe],
  [0xbe, 0xba, 0xfe, 0xca],
];

const isMacho = (bytes: Uint8Array): boolean =>
  bytes.length >= 16 &&
  Arr.some(MACHO_MAGICS, (m) => startsWithBytes(bytes, m));

const isPe = (bytes: Uint8Array): boolean => {
  if (bytes.length < 64) return false;
  if (!startsWithBytes(bytes, [0x4d, 0x5a])) return false;
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const peOffset = view.getUint32(0x3c, true);
  if (peOffset < 0x40 || peOffset + 4 > bytes.length) return false;
  return (
    bytes[peOffset] === 0x50 &&
    bytes[peOffset + 1] === 0x45 &&
    bytes[peOffset + 2] === 0x00 &&
    bytes[peOffset + 3] === 0x00
  );
};

export const matchesArtifactKind: {
  (bytes: Uint8Array): (kind: ArtifactKind) => boolean;
  (kind: ArtifactKind, bytes: Uint8Array): boolean;
} = dual(2, (kind: ArtifactKind, bytes: Uint8Array): boolean => {
  switch (kind) {
    case "wasm":
      return startsWithBytes(
        bytes,
        [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]
      );
    case "native-elf":
      return isElf(bytes);
    case "native-macho":
      return isMacho(bytes);
    case "native-pe":
      return isPe(bytes);
    case "native":
      return isElf(bytes) || isMacho(bytes) || isPe(bytes);
    case "olean":
      return (
        bytes.length >= 6 &&
        startsWithBytes(bytes, [0x6f, 0x6c, 0x65, 0x61, 0x6e])
      );
    case "script": {
      if (bytes.length < 3) return false;
      if (!startsWithBytes(bytes, [0x23, 0x21])) return false;
      const third = bytes[2] ?? 0;
      return Num.between(third, { minimum: 0x20, maximum: 0x7e });
    }
    case "data":
      return bytes.length >= 1;
  }
});

const formatArtifactRefusalMessage = (i: {
  readonly checkId: string;
  readonly artifactId: string;
  readonly path: string;
  readonly status: ArtifactStatus;
  readonly detail: string;
  readonly buildCommand: string;
}): string =>
  `Check ${i.checkId} artifact ${i.artifactId} (${i.path}) is ${i.status}: ${i.detail}. Rebuild with: ${i.buildCommand}`;

export const evaluateSingleArtifact = (input: {
  readonly checkId: string;
  readonly declaration: ArtifactDeclaration;
  readonly observation: ArtifactObservation | undefined;
  readonly currentInputs: ReadonlyMap<string, InputObservation>;
}): {
  readonly result: ArtifactCheckResult;
  readonly violation?: ArtifactPreconditionFinding;
  readonly rule?: PreconditionRule;
  readonly unreadInput?: string;
} => {
  const { checkId, declaration, observation, currentInputs } = input;
  const base = {
    checkId,
    artifactId: declaration.id,
    path: declaration.path,
    buildCommand: declaration.buildCommand,
  };
  const refuse = (
    status: Exclude<ArtifactStatus, "ready">,
    code: ArtifactPreconditionViolationCode,
    rule: PreconditionRule,
    detailCode: string,
    detail: string,
    unreadInput?: string
  ) => {
    const message = formatArtifactRefusalMessage({
      ...base,
      status,
      detail,
    });
    return {
      result: { ...base, status, detailCode, message },
      violation: {
        code,
        checkId,
        artifactId: declaration.id,
        rule,
        buildCommand: declaration.buildCommand,
        message,
      },
      rule,
      ...(unreadInput === undefined ? {} : { unreadInput }),
    };
  };

  if (observation === undefined) {
    return refuse(
      "unknown",
      "unknown",
      "missing-artifact",
      "missing-observation",
      "artifact observation was not provided",
      declaration.path
    );
  }

  const file = observation.file;
  if (file._tag === "missing") {
    return refuse(
      "missing",
      "missing-artifact",
      "missing-artifact",
      "file-missing",
      "file does not exist"
    );
  }
  if (file._tag === "not-regular-file") {
    return refuse(
      "not-regular-file",
      "not-regular-file",
      "regular-file-only",
      file.detail,
      `expected regular file but found ${file.detail}`
    );
  }
  if (file._tag === "unreadable") {
    return refuse(
      "unknown",
      "unread-source",
      "missing-artifact",
      "unreadable",
      `cannot read artifact: ${file.detail}`,
      declaration.path
    );
  }
  if (file.sizeBytes === 0) {
    return refuse(
      "empty",
      "empty-artifact",
      "empty-artifact",
      "zero-bytes",
      "file is empty (0 bytes)"
    );
  }
  if (!matchesArtifactKind(declaration.kind, hexToBytes(file.headerHex))) {
    return refuse(
      "wrong-kind",
      "wrong-kind",
      "artifact-kind-magic",
      `expected-${declaration.kind}`,
      `file header does not match declared kind ${declaration.kind}`
    );
  }

  const record = observation.buildRecord;
  if (record === null) {
    return refuse(
      "unknown",
      "unknown",
      "input-digest-freshness",
      "missing-build-record",
      "no build record with recorded input digest is available"
    );
  }

  if (file.sha256 !== record.artifactDigest) {
    return refuse(
      "stale",
      "stale",
      "input-digest-freshness",
      "artifact-digest-mismatch",
      `artifact digest ${file.sha256} does not match recorded build digest ${record.artifactDigest}`
    );
  }

  const resolvedInputs: Array<ArtifactInputDigest> = [];
  for (const declaredInput of declaration.recipe.inputs) {
    const obs = currentInputs.get(declaredInput.path);
    if (obs === undefined) {
      return refuse(
        "unknown",
        "unread-source",
        "input-digest-freshness",
        "missing-input-observation",
        `declared input ${declaredInput.path} was not read`,
        declaredInput.path
      );
    }
    if (obs.file._tag === "missing") {
      return refuse(
        "unknown",
        "unknown",
        "input-digest-freshness",
        "missing-input-file",
        `declared input ${declaredInput.path} is missing`
      );
    }
    if (obs.file._tag === "not-regular-file") {
      return refuse(
        "unknown",
        "not-regular-file",
        "regular-file-only",
        `input-${obs.file.detail}`,
        `declared input ${declaredInput.path} is not a regular file (${obs.file.detail})`
      );
    }
    if (obs.file._tag === "unreadable") {
      return refuse(
        "unknown",
        "unread-source",
        "input-digest-freshness",
        "unreadable-input",
        `declared input ${declaredInput.path} could not be read: ${obs.file.detail}`,
        declaredInput.path
      );
    }
    resolvedInputs.push({
      path: declaredInput.path,
      contentDigest: obs.file.sha256,
    });
  }

  const currentInputsDigest = computeInputsDigest(resolvedInputs);
  if (currentInputsDigest !== record.inputsDigest) {
    return refuse(
      "stale",
      "stale",
      "input-digest-freshness",
      "inputs-digest-mismatch",
      `current inputs digest ${currentInputsDigest} differs from recorded ${record.inputsDigest}`
    );
  }

  const expectedKeyResult = evaluateResolvedKey(
    declaration.recipe,
    resolvedInputs
  );
  if (Result.isFailure(expectedKeyResult)) {
    return refuse(
      "unknown",
      "unknown",
      "tool-and-recipe-key",
      "invalid-recipe",
      `cannot compute build cache key: ${expectedKeyResult.failure}`
    );
  }
  const expectedKey = expectedKeyResult.success;
  if (
    record.formatVersion !== declaration.recipe.formatVersion ||
    record.cacheKey !== expectedKey
  ) {
    return refuse(
      "stale",
      "stale",
      "tool-and-recipe-key",
      "recipe-key-mismatch",
      `recorded build key ${record.cacheKey} (format ${record.formatVersion}) differs from current key ${expectedKey} (format ${declaration.recipe.formatVersion})`
    );
  }

  return {
    result: {
      ...base,
      status: "ready",
      detailCode: "ok",
      message: `Check ${checkId} artifact ${declaration.id} (${declaration.path}) is ready`,
    },
  };
};

const isRecordWithKey = (
  v: unknown,
  key: string
): v is Record<string, unknown> => isPlainRecord(v) && Rec.has(v, key);

export const evaluateCacheEntryLookup = (
  entry: CacheEntryObservation
): CacheLookupResult => {
  const miss = (
    reason: CacheMissReason,
    message: string
  ): CacheLookupResult => ({
    _tag: "miss",
    entryId: entry.entryId,
    reason,
    cacheKey: entry.expectedKey,
    message: `Cache miss for ${entry.entryId}: ${message}`,
  });

  if (entry.metadataJson === null) {
    return miss("missing", "cache metadata is missing");
  }

  const parsed = parseStrictJson(entry.metadataJson);
  if (Result.isFailure(parsed)) {
    return miss(
      "malformed-metadata",
      `cache metadata is invalid JSON: ${parsed.failure.message}`
    );
  }

  const raw = parsed.success;
  if (
    isRecordWithKey(raw, "entryKind") &&
    raw["entryKind"] === "check-result"
  ) {
    return miss(
      "check-result-not-cacheable",
      "check results are never cached; only built artifacts are allowed"
    );
  }
  if (isRecordWithKey(raw, "complete") && raw["complete"] === false) {
    return miss("partial-entry", "cache entry is marked incomplete");
  }

  const decoded = decodeStrict(CacheEntryMetadata)(raw);
  if (Result.isFailure(decoded)) {
    return miss(
      "malformed-metadata",
      `cache metadata failed schema validation: ${decoded.failure.message}`
    );
  }

  const meta = decoded.success;
  if (meta.cacheKey !== entry.expectedKey) {
    return miss(
      "foreign-entry",
      `entry key ${meta.cacheKey} does not match expected key ${entry.expectedKey}`
    );
  }
  if (meta.formatVersion !== entry.expectedFormatVersion) {
    return miss(
      "foreign-entry",
      `entry format version ${meta.formatVersion} does not match expected ${entry.expectedFormatVersion}`
    );
  }
  if (meta.inputsDigest !== entry.expectedInputsDigest) {
    return miss(
      "foreign-entry",
      `entry inputs digest ${meta.inputsDigest} does not match expected ${entry.expectedInputsDigest}`
    );
  }
  if (meta.artifactKind !== entry.expectedKind) {
    return miss(
      "wrong-kind",
      `entry kind ${meta.artifactKind} does not match expected ${entry.expectedKind}`
    );
  }

  const file = entry.file;
  if (file._tag === "missing") {
    return miss("missing", "cached artifact file is missing");
  }
  if (file._tag === "not-regular-file") {
    return miss(
      "not-regular-file",
      `cached artifact is not a regular file (${file.detail})`
    );
  }
  if (file._tag === "unreadable") {
    return miss("unreadable", `cached artifact is unreadable: ${file.detail}`);
  }
  if (file.sizeBytes === 0) {
    return miss("empty", "cached artifact file is empty (0 bytes)");
  }
  if (file.sizeBytes !== meta.sizeBytes) {
    return miss(
      "partial-entry",
      `cached artifact size ${String(file.sizeBytes)} does not match recorded size ${String(meta.sizeBytes)}`
    );
  }
  if (!matchesArtifactKind(entry.expectedKind, hexToBytes(file.headerHex))) {
    return miss(
      "wrong-kind",
      `cached artifact header does not match expected kind ${entry.expectedKind}`
    );
  }
  if (file.sha256 !== meta.artifactDigest) {
    return miss(
      "damaged-entry",
      `cached artifact digest ${file.sha256} does not match recorded digest ${meta.artifactDigest}`
    );
  }

  return {
    _tag: "hit",
    entryId: entry.entryId,
    cacheKey: meta.cacheKey,
    artifactDigest: meta.artifactDigest,
    inputsDigest: meta.inputsDigest,
    formatVersion: meta.formatVersion,
    sizeBytes: meta.sizeBytes,
  };
};

export const verifyRunnerCleanupProof = (input: {
  readonly proof: RunnerCleanupProof | null;
  readonly checkStartNs: bigint;
}): ReadonlyArray<string> => {
  const { proof, checkStartNs } = input;
  if (proof === null) {
    return ["missing runner cleanup proof for timed-out check"];
  }
  const issues: Array<string> = [];
  if (!proof.spawnedInOwnProcessGroup) {
    issues.push("child was not spawned in its own process group");
  }
  if (proof.pgid <= 0 || !Number.isSafeInteger(proof.pgid)) {
    issues.push("invalid process group id");
  }
  if (!proof.termSent && !proof.killSent) {
    issues.push("neither SIGTERM nor SIGKILL was sent to the process group");
  }
  if (!proof.groupExited) {
    issues.push("process group exit was not confirmed");
  }
  if (!proof.reapedRootPid) {
    issues.push("root child process was not reaped");
  }
  if (proof.remainingGroupPids.length > 0) {
    issues.push(
      `surviving processes remain in process group: ${Arr.join(
        Arr.map(proof.remainingGroupPids, String),
        ","
      )}`
    );
  }
  if (!proof.stdoutClosed || !proof.stderrClosed) {
    issues.push("child stdout and stderr streams were not both closed");
  }
  const observedNs = BigInt(proof.observedAtNs);
  if (observedNs < checkStartNs) {
    issues.push("cleanup observation timestamp precedes check start");
  }
  if (proof.termSentAtNs !== null) {
    const termNs = BigInt(proof.termSentAtNs);
    if (termNs < checkStartNs || termNs > observedNs) {
      issues.push("term signal timestamp is outside monotonic check bounds");
    }
    if (proof.killSentAtNs !== null && BigInt(proof.killSentAtNs) < termNs) {
      issues.push("kill signal timestamp precedes term signal timestamp");
    }
  }
  if (proof.killSentAtNs !== null) {
    const killNs = BigInt(proof.killSentAtNs);
    if (killNs < checkStartNs || killNs > observedNs) {
      issues.push("kill signal timestamp is outside monotonic check bounds");
    }
  }
  return issues;
};

export const msToNs = (ms: number): bigint => BigInt(ms) * 1_000_000n;

export const readMonotonicElapsedNs = (input: {
  readonly clock: MonotonicClock;
  readonly startNs: bigint;
}): Result.Result<bigint, "non-monotonic-clock"> => {
  const nowNs = input.clock.nowNs();
  if (nowNs < input.startNs) return Result.fail("non-monotonic-clock");
  return Result.succeed(nowNs - input.startNs);
};

export const evaluateTimeLimitPolicy = (input: {
  readonly policy: CheckTimeLimitPolicy;
  readonly checks: ReadonlyArray<{
    readonly checkId: string;
    readonly limitMs: number;
  }>;
}): ReadonlyArray<ArtifactPreconditionFinding> => {
  const { policy, checks } = input;
  const findings: Array<ArtifactPreconditionFinding> = [];
  if (
    !Number.isSafeInteger(policy.totalLimitMs) ||
    policy.totalLimitMs <= 0 ||
    Object.is(policy.totalLimitMs, -0)
  ) {
    findings.push({
      code: "time-limit-violation",
      checkId: "<run>",
      artifactId: "<time-limit>",
      rule: "time-limit-enforcement",
      message: `Run totalLimitMs must be a positive safe integer, got ${String(policy.totalLimitMs)}`,
    });
    return findings;
  }

  let sumMs = 0n;
  for (const check of checks) {
    if (
      !Number.isSafeInteger(check.limitMs) ||
      check.limitMs <= 0 ||
      Object.is(check.limitMs, -0)
    ) {
      findings.push({
        code: "time-limit-violation",
        checkId: check.checkId,
        artifactId: "<time-limit>",
        rule: "time-limit-enforcement",
        message: `Check ${check.checkId} limitMs must be a positive safe integer, got ${String(check.limitMs)}`,
      });
      continue;
    }
    if (check.limitMs > policy.totalLimitMs) {
      findings.push({
        code: "time-limit-violation",
        checkId: check.checkId,
        artifactId: "<time-limit>",
        rule: "time-limit-enforcement",
        message: `Check ${check.checkId} limit ${String(check.limitMs)}ms exceeds total run limit ${String(policy.totalLimitMs)}ms`,
      });
    }
    sumMs += BigInt(check.limitMs);
  }

  const overcommit = policy.overcommitPolicy ?? "reject-sum-exceeding-total";
  if (
    overcommit === "reject-sum-exceeding-total" &&
    sumMs > BigInt(policy.totalLimitMs)
  ) {
    findings.push({
      code: "time-limit-violation",
      checkId: "<run>",
      artifactId: "<time-limit>",
      rule: "time-limit-enforcement",
      message: `Sum of check limits (${sumMs.toString()}ms) exceeds total run limit (${String(policy.totalLimitMs)}ms) under overcommitPolicy=reject-sum-exceeding-total`,
    });
  }
  return findings;
};

export const evaluateCheckTimeLimit = (input: {
  readonly policy: CheckTimeLimitPolicy;
  readonly checkLimitMs: number;
  readonly observation: TimeLimitObservation;
}): TimeLimitEvaluation => {
  const { policy, checkLimitMs, observation } = input;
  const { checkId, rawOutcome } = observation;

  if (
    !Number.isSafeInteger(policy.totalLimitMs) ||
    policy.totalLimitMs <= 0 ||
    Object.is(policy.totalLimitMs, -0) ||
    !Number.isSafeInteger(checkLimitMs) ||
    checkLimitMs <= 0 ||
    Object.is(checkLimitMs, -0)
  ) {
    return {
      checkId,
      status: "failed",
      reportedOutcome: rawOutcome,
      reason: "invalid-limit",
      effectiveLimitMs: null,
      elapsedNs: null,
      runElapsedNs: null,
      cleanupIssues: [],
      message: `Check ${checkId} failed: check and total time limits must be positive safe integers`,
    };
  }

  if (checkLimitMs > policy.totalLimitMs) {
    return {
      checkId,
      status: "failed",
      reportedOutcome: rawOutcome,
      reason: "check-limit-exceeds-total",
      effectiveLimitMs: null,
      elapsedNs: null,
      runElapsedNs: null,
      cleanupIssues: [],
      message: `Check ${checkId} failed: check limit ${String(checkLimitMs)}ms exceeds total limit ${String(policy.totalLimitMs)}ms`,
    };
  }

  const runStartNs = BigInt(observation.runStartNs);
  const checkStartNs = BigInt(observation.checkStartNs);
  const checkEndNs = BigInt(observation.checkEndNs);
  if (checkStartNs < runStartNs || checkEndNs < checkStartNs) {
    return {
      checkId,
      status: "failed",
      reportedOutcome: rawOutcome,
      reason: "non-monotonic-clock",
      effectiveLimitMs: checkLimitMs,
      elapsedNs: null,
      runElapsedNs: null,
      cleanupIssues: [],
      message: `Check ${checkId} failed: monotonic clock moved backwards`,
    };
  }

  const totalLimitNs = msToNs(policy.totalLimitMs);
  const checkLimitNs = msToNs(checkLimitMs);
  const elapsedBeforeStartNs = checkStartNs - runStartNs;
  const remainingRunNs = totalLimitNs - elapsedBeforeStartNs;
  const effectiveLimitNs =
    remainingRunNs < checkLimitNs ? remainingRunNs : checkLimitNs;
  const rawEffectiveMs = Number(effectiveLimitNs / 1_000_000n);
  const effectiveLimitMs =
    effectiveLimitNs <= 0n ? null : Math.max(1, rawEffectiveMs);
  const elapsedNs = checkEndNs - checkStartNs;
  const runElapsedNs = checkEndNs - runStartNs;

  if (runElapsedNs >= totalLimitNs) {
    const cleanupIssues = verifyRunnerCleanupProof({
      proof: observation.cleanupProof,
      checkStartNs,
    });
    return {
      checkId,
      status: "failed",
      reportedOutcome: rawOutcome,
      reason: cleanupIssues.length > 0 ? "cleanup-unproved" : "run-timeout",
      effectiveLimitMs,
      elapsedNs: elapsedNs.toString(),
      runElapsedNs: runElapsedNs.toString(),
      cleanupIssues,
      message: `Check ${checkId} failed: total run limit reached (${runElapsedNs.toString()}ns >= ${totalLimitNs.toString()}ns); raw outcome ${rawOutcome} is discarded${cleanupIssues.length > 0 ? `; cleanup unproved: ${Arr.join(cleanupIssues, "; ")}` : ""}`,
    };
  }

  if (elapsedNs >= effectiveLimitNs) {
    const cleanupIssues = verifyRunnerCleanupProof({
      proof: observation.cleanupProof,
      checkStartNs,
    });
    return {
      checkId,
      status: "failed",
      reportedOutcome: rawOutcome,
      reason: cleanupIssues.length > 0 ? "cleanup-unproved" : "timeout",
      effectiveLimitMs,
      elapsedNs: elapsedNs.toString(),
      runElapsedNs: runElapsedNs.toString(),
      cleanupIssues,
      message: `Check ${checkId} failed: check limit reached (${elapsedNs.toString()}ns >= ${effectiveLimitNs.toString()}ns); raw outcome ${rawOutcome} is discarded${cleanupIssues.length > 0 ? `; cleanup unproved: ${Arr.join(cleanupIssues, "; ")}` : ""}`,
    };
  }

  if (rawOutcome === "failed") {
    return {
      checkId,
      status: "failed",
      reportedOutcome: rawOutcome,
      reason: "check-failed",
      effectiveLimitMs,
      elapsedNs: elapsedNs.toString(),
      runElapsedNs: runElapsedNs.toString(),
      cleanupIssues: [],
      message: `Check ${checkId} failed within time limit (${elapsedNs.toString()}ns < ${effectiveLimitNs.toString()}ns)`,
    };
  }

  return {
    checkId,
    status: "completed",
    reportedOutcome: rawOutcome,
    reason: "ok",
    effectiveLimitMs,
    elapsedNs: elapsedNs.toString(),
    runElapsedNs: runElapsedNs.toString(),
    cleanupIssues: [],
    message: `Check ${checkId} completed within time limit (${elapsedNs.toString()}ns < ${effectiveLimitNs.toString()}ns)`,
  };
};

const evaluateControl = (input: {
  readonly control: PlantedControl;
  readonly baselineArtifact: ArtifactDeclaration;
  readonly baselineArtifactObs: ArtifactObservation;
  readonly baselineInputs: ReadonlyMap<string, InputObservation>;
  readonly baselineCache: CacheEntryObservation;
  readonly baselineTimePolicy: CheckTimeLimitPolicy;
  readonly baselineCheckLimitMs: number;
  readonly baselineTimeObs: TimeLimitObservation;
}): {
  readonly result: ControlCheckResult;
  readonly violation?: ArtifactPreconditionFinding;
} => {
  const {
    control,
    baselineArtifact,
    baselineArtifactObs,
    baselineInputs,
    baselineCache,
    baselineTimePolicy,
    baselineCheckLimitMs,
    baselineTimeObs,
  } = input;

  const baseArtEval = evaluateSingleArtifact({
    checkId: "<control>",
    declaration: baselineArtifact,
    observation: baselineArtifactObs,
    currentInputs: baselineInputs,
  });
  const baseCacheEval = evaluateCacheEntryLookup(baselineCache);
  const baseTimeEval = evaluateCheckTimeLimit({
    policy: baselineTimePolicy,
    checkLimitMs: baselineCheckLimitMs,
    observation: baselineTimeObs,
  });
  if (
    baseArtEval.result.status !== "ready" ||
    baseCacheEval._tag !== "hit" ||
    baseTimeEval.status !== "completed"
  ) {
    const msg = `Planted control ${control.id} cannot run because baseline fixture is not clean`;
    return {
      result: {
        controlId: control.id,
        rule: control.rule,
        noticed: false,
        detectedRules: [],
        message: msg,
      },
      violation: {
        code: "unnoticed-control",
        checkId: "<control>",
        artifactId: control.id,
        rule: control.rule,
        message: msg,
      },
    };
  }

  let mutArtifact = baselineArtifact;
  let mutArtifactObs = baselineArtifactObs;
  let mutInputs = baselineInputs;
  let mutCache = baselineCache;
  let mutTimeObs = baselineTimeObs;
  let changed = false;

  const m = control.mutation;
  switch (m._tag) {
    case "delete-artifact":
      changed = baselineArtifactObs.file._tag !== "missing";
      mutArtifactObs = {
        ...baselineArtifactObs,
        file: { _tag: "missing", path: baselineArtifact.path },
      };
      break;
    case "truncate-artifact":
      changed =
        baselineArtifactObs.file._tag === "file" &&
        baselineArtifactObs.file.sizeBytes !== 0;
      mutArtifactObs = {
        ...baselineArtifactObs,
        file: {
          _tag: "file",
          path: baselineArtifact.path,
          sizeBytes: 0,
          sha256: sha256Digest(""),
          headerHex: "",
        },
      };
      break;
    case "replace-with-symlink":
      changed = baselineArtifactObs.file._tag !== "not-regular-file";
      mutArtifactObs = {
        ...baselineArtifactObs,
        file: {
          _tag: "not-regular-file",
          path: baselineArtifact.path,
          detail: "symlink",
        },
      };
      break;
    case "corrupt-magic": {
      const orig = baselineArtifactObs.file;
      if (orig._tag === "file") {
        const corruptedHeader = "deadbeef00000000";
        changed = orig.headerHex !== corruptedHeader;
        mutArtifactObs = {
          ...baselineArtifactObs,
          file: { ...orig, headerHex: corruptedHeader },
          buildRecord:
            baselineArtifactObs.buildRecord === null
              ? null
              : {
                  ...baselineArtifactObs.buildRecord,
                  artifactDigest: orig.sha256,
                },
        };
      }
      break;
    }
    case "change-input": {
      const firstInput = baselineArtifact.recipe.inputs[0];
      const existing = baselineInputs.get(firstInput.path);
      if (existing !== undefined && existing.file._tag === "file") {
        changed = existing.file.sha256 !== m.newDigest;
        const nextMap = new Map(baselineInputs);
        nextMap.set(firstInput.path, {
          path: firstInput.path,
          file: { ...existing.file, sha256: m.newDigest },
        });
        mutInputs = nextMap;
      }
      break;
    }
    case "upgrade-tool": {
      const firstTool = baselineArtifact.recipe.toolVersions[0];
      changed = firstTool.version !== m.newVersion;
      const mapped = Arr.map(baselineArtifact.recipe.toolVersions, (t, idx) =>
        idx === 0 ? { ...t, version: m.newVersion } : t
      );
      if (isNonEmptyArray(mapped)) {
        mutArtifact = {
          ...baselineArtifact,
          recipe: { ...baselineArtifact.recipe, toolVersions: mapped },
        };
      }
      break;
    }
    case "hit-time-limit": {
      const limitEnd =
        BigInt(baselineTimeObs.checkStartNs) + msToNs(baselineCheckLimitMs);
      const nextEnd = limitEnd + BigInt(m.deltaNs);
      changed = nextEnd !== BigInt(baselineTimeObs.checkEndNs);
      mutTimeObs = {
        ...baselineTimeObs,
        checkEndNs: nextEnd < 0n ? "0" : nextEnd.toString(),
      };
      break;
    }
    case "corrupt-cache-digest": {
      if (baselineCache.metadataJson !== null) {
        const parsed = parseStrictJson(baselineCache.metadataJson);
        if (Result.isSuccess(parsed) && isPlainRecord(parsed.success)) {
          changed = parsed.success["artifactDigest"] !== m.newDigest;
          mutCache = {
            ...baselineCache,
            metadataJson: encodeJsonString(
              Object.assign({}, parsed.success, { artifactDigest: m.newDigest })
            ),
          };
        }
      }
      break;
    }
    case "mark-cache-partial": {
      if (baselineCache.metadataJson !== null) {
        const parsed = parseStrictJson(baselineCache.metadataJson);
        if (Result.isSuccess(parsed) && isPlainRecord(parsed.success)) {
          changed = parsed.success["complete"] !== false;
          mutCache = {
            ...baselineCache,
            metadataJson: encodeJsonString(
              Object.assign({}, parsed.success, { complete: false })
            ),
          };
        }
      }
      break;
    }
    case "swap-cache-key": {
      if (baselineCache.metadataJson !== null) {
        const parsed = parseStrictJson(baselineCache.metadataJson);
        if (Result.isSuccess(parsed) && isPlainRecord(parsed.success)) {
          changed = parsed.success["cacheKey"] !== m.newKey;
          mutCache = {
            ...baselineCache,
            metadataJson: encodeJsonString(
              Object.assign({}, parsed.success, { cacheKey: m.newKey })
            ),
          };
        }
      }
      break;
    }
  }

  if (!changed) {
    const msg = `Planted control ${control.id} for rule ${control.rule} is a no-op mutation`;
    return {
      result: {
        controlId: control.id,
        rule: control.rule,
        noticed: false,
        detectedRules: [],
        message: msg,
      },
      violation: {
        code: "noop-control",
        checkId: "<control>",
        artifactId: control.id,
        rule: control.rule,
        message: msg,
      },
    };
  }

  const detected = new Set<PreconditionRule>();
  const artEval = evaluateSingleArtifact({
    checkId: "<control>",
    declaration: mutArtifact,
    observation: mutArtifactObs,
    currentInputs: mutInputs,
  });
  if (artEval.rule !== undefined) detected.add(artEval.rule);

  const cacheEval = evaluateCacheEntryLookup(mutCache);
  if (cacheEval._tag === "miss") detected.add("cache-entry-integrity");

  const timeEval = evaluateCheckTimeLimit({
    policy: baselineTimePolicy,
    checkLimitMs: baselineCheckLimitMs,
    observation: mutTimeObs,
  });
  if (timeEval.status === "failed") detected.add("time-limit-enforcement");

  const detectedRules: ReadonlyArray<PreconditionRule> = Arr.filter(
    PRECONDITION_RULES,
    (r) => detected.has(r)
  );

  if (!detected.has(control.rule)) {
    const msg = `Planted control ${control.id} was not noticed by rule ${control.rule} (detected: ${detectedRules.length === 0 ? "none" : Arr.join(detectedRules, ",")})`;
    return {
      result: {
        controlId: control.id,
        rule: control.rule,
        noticed: false,
        detectedRules,
        message: msg,
      },
      violation: {
        code: "unnoticed-control",
        checkId: "<control>",
        artifactId: control.id,
        rule: control.rule,
        message: msg,
      },
    };
  }

  const others = Arr.filter(detectedRules, (r) => r !== control.rule);
  if (others.length > 0) {
    const msg = `Planted control ${control.id} for rule ${control.rule} also triggered other rule(s): ${Arr.join(others, ",")}`;
    return {
      result: {
        controlId: control.id,
        rule: control.rule,
        noticed: false,
        detectedRules,
        message: msg,
      },
      violation: {
        code: "cross-rule-control",
        checkId: "<control>",
        artifactId: control.id,
        rule: control.rule,
        message: msg,
      },
    };
  }

  return {
    result: {
      controlId: control.id,
      rule: control.rule,
      noticed: true,
      detectedRules,
      message: `Planted control ${control.id} was noticed exclusively by ${control.rule}`,
    },
  };
};

const dedupeFindings = (
  findings: ReadonlyArray<ArtifactPreconditionFinding>
): ReadonlyArray<ArtifactPreconditionFinding> => {
  const sorted = kit.sortBy(
    findings,
    (f) =>
      `${f.code}\0${f.checkId}\0${f.artifactId}\0${f.rule ?? ""}\0${f.message}`
  );
  const out: Array<ArtifactPreconditionFinding> = [];
  const seen = new Set<string>();
  for (const f of sorted) {
    const key = `${f.code}\0${f.checkId}\0${f.artifactId}\0${f.rule ?? ""}\0${f.message}`;
    if (seen.has(key)) continue;
    seen.add(key);
    out.push(f);
  }
  return out;
};

const buildVerdict = (body: {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly checkedChecks: ReadonlyArray<string>;
  readonly checkedArtifacts: ReadonlyArray<string>;
  readonly checkedCacheEntries: ReadonlyArray<string>;
  readonly checkedControls: ReadonlyArray<string>;
  readonly uncheckedItems: ReadonlyArray<string>;
  readonly totals: ArtifactPreconditionTotals;
  readonly artifactResults: ReadonlyArray<ArtifactCheckResult>;
  readonly cacheResults: ReadonlyArray<CacheLookupResult>;
  readonly timeLimitResults: ReadonlyArray<TimeLimitEvaluation>;
  readonly controlResults: ReadonlyArray<ControlCheckResult>;
  readonly violations: ReadonlyArray<ArtifactPreconditionFinding>;
}): ArtifactPreconditionVerdict => {
  const seamId = isNonBlankWellFormed(body.seamId) ? body.seamId : "<input>";
  const violations = dedupeFindings(body.violations);
  const accepted = violations.length === 0;
  const sealed = {
    schemaVersion: ARTIFACT_PRECONDITION_SCHEMA_VERSION,
    seamId,
    accepted,
    ready: accepted,
    inputDigest: body.inputDigest,
    checkedChecks: sortStrings(Arr.dedupe(body.checkedChecks)),
    checkedArtifacts: sortStrings(Arr.dedupe(body.checkedArtifacts)),
    checkedCacheEntries: sortStrings(Arr.dedupe(body.checkedCacheEntries)),
    checkedControls: sortStrings(Arr.dedupe(body.checkedControls)),
    uncheckedItems: sortStrings(Arr.dedupe(body.uncheckedItems)),
    uncapturedInputs: UNCAPTURED_IDS,
    totals: body.totals,
    artifactResults: body.artifactResults,
    cacheResults: body.cacheResults,
    timeLimitResults: body.timeLimitResults,
    controlResults: body.controlResults,
    violations,
  };
  return {
    ...sealed,
    verdictDigest: digestOf("artifact-precondition-verdict/1", [
      encodeTraceJson(sealed),
    ]),
  };
};

const refuseWithSeamId = (
  message: string,
  seamId: string
): ArtifactPreconditionVerdict =>
  buildVerdict({
    seamId,
    inputDigest: null,
    checkedChecks: [],
    checkedArtifacts: [],
    checkedCacheEntries: [],
    checkedControls: [],
    uncheckedItems: [],
    totals: EMPTY_TOTALS,
    artifactResults: [],
    cacheResults: [],
    timeLimitResults: [],
    controlResults: [],
    violations: [
      {
        code: "invalid-input",
        checkId: "<input>",
        artifactId: "<input>",
        message: isNonBlankWellFormed(message)
          ? message
          : "Artifact precondition input was refused",
      },
    ],
  });

export const refuseArtifactPrecondition = (
  message: string
): ArtifactPreconditionVerdict => refuseWithSeamId(message, "<input>");

const extractSeamId = (raw: unknown): string =>
  isPlainRecord(raw) && isNonBlankWellFormed(raw["seamId"])
    ? raw["seamId"]
    : "<input>";

const makeBaselineControlFixture = () => {
  const inputBytes = "fn main() -> u32 { 1 }";
  const inputDigest = sha256Digest(inputBytes);
  const wasmHeader = new Uint8Array([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x04, 0x01, 0x60,
    0x00, 0x00,
  ]);
  const artifactDigest = sha256Digest(wasmHeader);
  const headerHex = bytesToHex(wasmHeader);
  const recipe: BuildCacheKeyInput = {
    artifactKind: "wasm",
    inputs: [{ path: "src/lib.rs", contentDigest: inputDigest }],
    toolVersions: [{ name: "rustc", version: "1.80.0" }],
    command: "cargo build",
    flags: ["--release", "--target=wasm32-unknown-unknown"],
    target: "wasm32-unknown-unknown",
    env: [{ name: "CARGO_TARGET_DIR", value: "target" }],
    formatVersion: "1",
  };
  const inputsDigest = computeInputsDigest(recipe.inputs);
  const cacheKey = sha256Digest(encodeBuildCacheKeyPreimage(recipe));
  const baselineArtifact: ArtifactDeclaration = {
    id: "control-wasm",
    path: "build/control.wasm",
    kind: "wasm",
    buildCommand: "cargo build --release --target=wasm32-unknown-unknown",
    recipe,
  };
  const baselineArtifactObs: ArtifactObservation = {
    artifactId: "control-wasm",
    file: {
      _tag: "file",
      path: "build/control.wasm",
      sizeBytes: wasmHeader.length,
      sha256: artifactDigest,
      headerHex,
    },
    buildRecord: {
      cacheKey,
      inputsDigest,
      artifactDigest,
      formatVersion: "1",
    },
  };
  const baselineInputs = new Map<string, InputObservation>([
    [
      "src/lib.rs",
      {
        path: "src/lib.rs",
        file: {
          _tag: "file",
          path: "src/lib.rs",
          sizeBytes: inputBytes.length,
          sha256: inputDigest,
          headerHex: bytesToHex(new TextEncoder().encode(inputBytes)),
        },
      },
    ],
  ]);
  const meta: CacheEntryMetadata = {
    schemaVersion: ARTIFACT_CACHE_ENTRY_SCHEMA_VERSION,
    entryKind: "build-artifact",
    cacheKey,
    formatVersion: "1",
    artifactKind: "wasm",
    inputsDigest,
    artifactDigest,
    sizeBytes: wasmHeader.length,
    complete: true,
  };
  const baselineCache: CacheEntryObservation = {
    entryId: "control-cache",
    expectedKey: cacheKey,
    expectedKind: "wasm",
    expectedFormatVersion: "1",
    expectedInputsDigest: inputsDigest,
    metadataJson: encodeJsonString(meta),
    file: {
      _tag: "file",
      path: "cache/control.wasm",
      sizeBytes: wasmHeader.length,
      sha256: artifactDigest,
      headerHex,
    },
  };
  const baselineTimePolicy: CheckTimeLimitPolicy = {
    totalLimitMs: 1000,
    overcommitPolicy: "reject-sum-exceeding-total",
  };
  const baselineCheckLimitMs = 500;
  const baselineTimeObs: TimeLimitObservation = {
    checkId: "control-check",
    runStartNs: "0",
    checkStartNs: "0",
    checkEndNs: "100000000",
    rawOutcome: "passed",
    cleanupProof: {
      spawnedInOwnProcessGroup: true,
      pgid: 42,
      termSent: true,
      termSentAtNs: "500000000",
      killSent: false,
      killSentAtNs: null,
      groupExited: true,
      reapedRootPid: true,
      remainingGroupPids: [],
      stdoutClosed: true,
      stderrClosed: true,
      probeMethod: "pgid-esrch",
      observedAtNs: "500000001",
    },
  };
  return {
    baselineArtifact,
    baselineArtifactObs,
    baselineInputs,
    baselineCache,
    baselineTimePolicy,
    baselineCheckLimitMs,
    baselineTimeObs,
  };
};

export const defaultPlantedControls = (): ReadonlyArray<PlantedControl> => [
  {
    id: "ctl-missing",
    rule: "missing-artifact",
    mutation: { _tag: "delete-artifact" },
  },
  {
    id: "ctl-empty",
    rule: "empty-artifact",
    mutation: { _tag: "truncate-artifact" },
  },
  {
    id: "ctl-symlink",
    rule: "regular-file-only",
    mutation: { _tag: "replace-with-symlink" },
  },
  {
    id: "ctl-kind",
    rule: "artifact-kind-magic",
    mutation: { _tag: "corrupt-magic" },
  },
  {
    id: "ctl-input",
    rule: "input-digest-freshness",
    mutation: {
      _tag: "change-input",
      newDigest: sha256Digest("mutated-input"),
    },
  },
  {
    id: "ctl-tool",
    rule: "tool-and-recipe-key",
    mutation: { _tag: "upgrade-tool", newVersion: "1.81.0" },
  },
  {
    id: "ctl-timeout",
    rule: "time-limit-enforcement",
    mutation: { _tag: "hit-time-limit", deltaNs: "0" },
  },
  {
    id: "ctl-cache",
    rule: "cache-entry-integrity",
    mutation: {
      _tag: "corrupt-cache-digest",
      newDigest: sha256Digest("corrupted-cache"),
    },
  },
];

export const evaluateArtifactPreconditionSeam = (
  raw: unknown
): ArtifactPreconditionVerdict => {
  const seamId = extractSeamId(raw);
  const decoded = decodeStrict(ArtifactPreconditionInput)(raw);
  if (Result.isFailure(decoded)) {
    return refuseWithSeamId(
      `Invalid artifact precondition input: ${decoded.failure.message}`,
      seamId
    );
  }
  const input = decoded.success;
  const inputDigest = digestOf("artifact-precondition-input/1", [
    encodeTraceJson(input),
  ]);

  const violations: Array<ArtifactPreconditionFinding> = [];
  const uncheckedItems: Array<string> = [];
  const checkedChecks: Array<string> = [];
  const checkedArtifacts: Array<string> = [];
  const checkedCacheEntries: Array<string> = [];
  const checkedControls: Array<string> = [];
  const artifactResults: Array<ArtifactCheckResult> = [];
  const cacheResults: Array<CacheLookupResult> = [];
  const timeLimitResults: Array<TimeLimitEvaluation> = [];
  const controlResults: Array<ControlCheckResult> = [];

  if (input.checks.length === 0) {
    violations.push({
      code: "empty-declaration",
      checkId: "<declaration>",
      artifactId: "<declaration>",
      message: "Artifact precondition declaration lists zero checks",
    });
  }
  if (input.checks.length > MAX_PRECONDITION_CHECKS) {
    violations.push({
      code: "invalid-input",
      checkId: "<declaration>",
      artifactId: "<declaration>",
      message: `Check count exceeds ${String(MAX_PRECONDITION_CHECKS)}`,
    });
  }
  if (input.controls.length > MAX_PRECONDITION_CONTROLS) {
    violations.push({
      code: "invalid-input",
      checkId: "<control>",
      artifactId: "<control>",
      message: `Control count exceeds ${String(MAX_PRECONDITION_CONTROLS)}`,
    });
  }

  const inputObsMap = new Map<string, InputObservation>();
  for (const io of input.inputObservations) {
    if (inputObsMap.has(io.path)) {
      violations.push({
        code: "duplicate-input",
        checkId: "<input>",
        artifactId: io.path,
        message: `Duplicate input observation for path ${io.path}`,
      });
    } else {
      inputObsMap.set(io.path, io);
    }
  }

  const artifactObsMap = new Map<string, ArtifactObservation>();
  for (const ao of input.artifactObservations) {
    if (artifactObsMap.has(ao.artifactId)) {
      violations.push({
        code: "duplicate-artifact",
        checkId: "<observation>",
        artifactId: ao.artifactId,
        message: `Duplicate artifact observation for ${ao.artifactId}`,
      });
    } else {
      artifactObsMap.set(ao.artifactId, ao);
    }
  }

  const checkIdsSeen = new Set<string>();
  const artifactIdsSeen = new Set<string>();
  const checkLimitMap = new Map<string, number>();

  let totalArtifacts = 0;
  for (const check of input.checks) {
    if (checkIdsSeen.has(check.checkId)) {
      violations.push({
        code: "duplicate-check",
        checkId: check.checkId,
        artifactId: "<check>",
        message: `Duplicate check declaration: ${check.checkId}`,
      });
      continue;
    }
    checkIdsSeen.add(check.checkId);
    checkedChecks.push(check.checkId);
    checkLimitMap.set(check.checkId, check.limitMs);

    for (const artifact of check.artifacts) {
      totalArtifacts += 1;
      const scopedKey = `${check.checkId}\0${artifact.id}`;
      if (artifactIdsSeen.has(scopedKey)) {
        violations.push({
          code: "duplicate-artifact",
          checkId: check.checkId,
          artifactId: artifact.id,
          message: `Duplicate artifact declaration ${artifact.id} in check ${check.checkId}`,
        });
        continue;
      }
      artifactIdsSeen.add(scopedKey);
      checkedArtifacts.push(artifact.id);

      const evaluated = evaluateSingleArtifact({
        checkId: check.checkId,
        declaration: artifact,
        observation: artifactObsMap.get(artifact.id),
        currentInputs: inputObsMap,
      });
      artifactResults.push(evaluated.result);
      if (evaluated.violation !== undefined) {
        violations.push(evaluated.violation);
      }
      if (evaluated.unreadInput !== undefined) {
        uncheckedItems.push(evaluated.unreadInput);
      }
    }
  }

  if (totalArtifacts === 0 && input.checks.length > 0) {
    violations.push({
      code: "empty-declaration",
      checkId: "<declaration>",
      artifactId: "<declaration>",
      message: "Artifact precondition declaration checks zero artifacts",
    });
  }
  if (totalArtifacts > MAX_PRECONDITION_ARTIFACTS) {
    violations.push({
      code: "invalid-input",
      checkId: "<declaration>",
      artifactId: "<declaration>",
      message: `Artifact count exceeds ${String(MAX_PRECONDITION_ARTIFACTS)}`,
    });
  }
  if (input.inputObservations.length > MAX_PRECONDITION_INPUTS) {
    violations.push({
      code: "invalid-input",
      checkId: "<declaration>",
      artifactId: "<declaration>",
      message: `Input observation count exceeds ${String(MAX_PRECONDITION_INPUTS)}`,
    });
  }

  for (const finding of evaluateTimeLimitPolicy({
    policy: input.timePolicy,
    checks: Arr.map(input.checks, (c) => ({
      checkId: c.checkId,
      limitMs: c.limitMs,
    })),
  })) {
    violations.push(finding);
  }

  for (const timeObs of input.timeObservations) {
    const checkLimitMs = checkLimitMap.get(timeObs.checkId);
    if (checkLimitMs === undefined) {
      violations.push({
        code: "time-limit-violation",
        checkId: timeObs.checkId,
        artifactId: "<time-limit>",
        rule: "time-limit-enforcement",
        message: `Time observation references undeclared check ${timeObs.checkId}`,
      });
      continue;
    }
    const evaluated = evaluateCheckTimeLimit({
      policy: input.timePolicy,
      checkLimitMs,
      observation: timeObs,
    });
    timeLimitResults.push(evaluated);
    if (evaluated.status === "failed") {
      violations.push({
        code: "time-limit-violation",
        checkId: timeObs.checkId,
        artifactId: "<time-limit>",
        rule: "time-limit-enforcement",
        message: evaluated.message,
      });
    }
  }

  const cacheIdsSeen = new Set<string>();
  for (const cacheObs of input.cacheObservations) {
    if (cacheIdsSeen.has(cacheObs.entryId)) {
      violations.push({
        code: "duplicate-cache-entry",
        checkId: "<cache>",
        artifactId: cacheObs.entryId,
        message: `Duplicate cache entry observation: ${cacheObs.entryId}`,
      });
      continue;
    }
    cacheIdsSeen.add(cacheObs.entryId);
    checkedCacheEntries.push(cacheObs.entryId);

    const lookup = evaluateCacheEntryLookup(cacheObs);
    cacheResults.push(lookup);
    if (lookup._tag === "miss") {
      violations.push({
        code: "cache-miss",
        checkId: "<cache>",
        artifactId: cacheObs.entryId,
        rule: "cache-entry-integrity",
        message: lookup.message,
      });
    }
  }

  const controlIdsSeen = new Set<string>();
  const coveredRules = new Set<PreconditionRule>();
  const fixture = makeBaselineControlFixture();
  let controlsPassed = 0;

  for (const control of input.controls) {
    if (controlIdsSeen.has(control.id)) {
      violations.push({
        code: "duplicate-control",
        checkId: "<control>",
        artifactId: control.id,
        rule: control.rule,
        message: `Duplicate planted control id: ${control.id}`,
      });
      continue;
    }
    controlIdsSeen.add(control.id);
    checkedControls.push(control.id);
    coveredRules.add(control.rule);

    const evaluated = evaluateControl({ control, ...fixture });
    controlResults.push(evaluated.result);
    if (evaluated.violation !== undefined) {
      violations.push(evaluated.violation);
    } else if (evaluated.result.noticed) {
      controlsPassed += 1;
    }
  }

  for (const rule of PRECONDITION_RULES) {
    if (!coveredRules.has(rule)) {
      violations.push({
        code: "missing-control",
        checkId: "<control>",
        artifactId: rule,
        rule,
        message: `Missing planted control for rule ${rule}`,
      });
    }
  }

  return buildVerdict({
    seamId: input.seamId,
    inputDigest,
    checkedChecks,
    checkedArtifacts,
    checkedCacheEntries,
    checkedControls,
    uncheckedItems,
    totals: {
      checks: checkedChecks.length,
      artifacts: checkedArtifacts.length,
      inputs: inputObsMap.size,
      cacheEntries: checkedCacheEntries.length,
      timeLimitsChecked: timeLimitResults.length,
      controls: checkedControls.length,
      controlsPassed,
      unreadSources: Arr.dedupe(uncheckedItems).length,
    },
    artifactResults,
    cacheResults,
    timeLimitResults,
    controlResults,
    violations,
  });
};

export const evaluateArtifactPreconditionSeamJson = (
  raw: string
): ArtifactPreconditionVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) {
    return refuseArtifactPrecondition(parsed.failure.message);
  }
  return evaluateArtifactPreconditionSeam(parsed.success);
};

const classifyNonRegular = (stat: {
  readonly isSymbolicLink: () => boolean;
  readonly isDirectory: () => boolean;
  readonly isFIFO: () => boolean;
  readonly isSocket: () => boolean;
  readonly isBlockDevice: () => boolean;
  readonly isCharacterDevice: () => boolean;
}): NonRegularDetail => {
  if (stat.isSymbolicLink()) return "symlink";
  if (stat.isDirectory()) return "directory";
  if (stat.isFIFO()) return "fifo";
  if (stat.isSocket()) return "socket";
  if (stat.isBlockDevice() || stat.isCharacterDevice()) return "device";
  return "other";
};

const errorCodeOf = (err: unknown): string | undefined => {
  if (typeof err !== "object" || err === null) return undefined;
  const desc = Object.getOwnPropertyDescriptor(err, "code");
  return desc !== undefined && typeof desc.value === "string"
    ? desc.value
    : undefined;
};

const readRegularFileFromDisk = (input: {
  readonly rootDir: string;
  readonly relativePath: string;
  readonly maxBytes: number;
}): {
  readonly observation: ArtifactFileObservation;
  readonly bytes: Uint8Array | null;
} => {
  const maxBytes = input.maxBytes;
  const decodedPath = decodeStrict(ArtifactRepoPath)(input.relativePath);
  if (Result.isFailure(decodedPath)) {
    return {
      observation: {
        _tag: "unreadable",
        path: "invalid-path",
        detail: decodedPath.failure.message,
      },
      bytes: null,
    };
  }
  const relPath = decodedPath.success;

  let resolvedRoot: string;
  try {
    resolvedRoot = realpathSync.native(input.rootDir);
    const rootStat = lstatSync(resolvedRoot);
    if (!rootStat.isDirectory()) {
      return {
        observation: {
          _tag: "unreadable",
          path: relPath,
          detail: "rootDir is not a directory",
        },
        bytes: null,
      };
    }
  } catch (err) {
    return {
      observation: {
        _tag: "unreadable",
        path: relPath,
        detail: `cannot access rootDir: ${err instanceof Error ? err.message : String(err)}`,
      },
      bytes: null,
    };
  }

  const segments = Str.split("/")(relPath);
  let cursor = resolvedRoot;
  for (let i = 0; i < segments.length - 1; i += 1) {
    const seg = segments[i] ?? "";
    cursor = P.join(cursor, seg);
    try {
      const parentStat = lstatSync(cursor);
      if (parentStat.isSymbolicLink()) {
        return {
          observation: {
            _tag: "not-regular-file",
            path: relPath,
            detail: "symlink-parent",
          },
          bytes: null,
        };
      }
      if (!parentStat.isDirectory()) {
        return {
          observation: {
            _tag: "unreadable",
            path: relPath,
            detail: `parent path component ${seg} is not a directory`,
          },
          bytes: null,
        };
      }
    } catch (err) {
      if (errorCodeOf(err) === "ENOENT") {
        return { observation: { _tag: "missing", path: relPath }, bytes: null };
      }
      return {
        observation: {
          _tag: "unreadable",
          path: relPath,
          detail: err instanceof Error ? err.message : String(err),
        },
        bytes: null,
      };
    }
  }

  const target = P.join(cursor, segments[segments.length - 1] ?? "");
  try {
    const st = lstatSync(target);
    if (!st.isFile()) {
      return {
        observation: {
          _tag: "not-regular-file",
          path: relPath,
          detail: classifyNonRegular(st),
        },
        bytes: null,
      };
    }
  } catch (err) {
    if (errorCodeOf(err) === "ENOENT") {
      return { observation: { _tag: "missing", path: relPath }, bytes: null };
    }
    return {
      observation: {
        _tag: "unreadable",
        path: relPath,
        detail: err instanceof Error ? err.message : String(err),
      },
      bytes: null,
    };
  }

  let fd: number | undefined;
  try {
    fd = openSync(target, OPEN_NOFOLLOW_FLAGS);
    const st = fstatSync(fd);
    if (!st.isFile()) {
      return {
        observation: {
          _tag: "not-regular-file",
          path: relPath,
          detail: classifyNonRegular(st),
        },
        bytes: null,
      };
    }
    if (st.size > maxBytes) {
      return {
        observation: {
          _tag: "unreadable",
          path: relPath,
          detail: `file size ${String(st.size)} exceeds maximum ${String(maxBytes)} bytes`,
        },
        bytes: null,
      };
    }
    const bytes = readFileSync(fd);
    if (bytes.length > maxBytes) {
      return {
        observation: {
          _tag: "unreadable",
          path: relPath,
          detail: `file grew past maximum ${String(maxBytes)} bytes while reading`,
        },
        bytes: null,
      };
    }
    const headerSlice = bytes.subarray(
      0,
      Math.min(bytes.length, MAX_ARTIFACT_HEADER_BYTES)
    );
    return {
      observation: {
        _tag: "file",
        path: relPath,
        sizeBytes: bytes.length,
        sha256: sha256Digest(bytes),
        headerHex: bytesToHex(headerSlice),
      },
      bytes,
    };
  } catch (err) {
    const code = errorCodeOf(err);
    if (code === "ENOENT") {
      return { observation: { _tag: "missing", path: relPath }, bytes: null };
    }
    if (code === "ELOOP") {
      return {
        observation: {
          _tag: "not-regular-file",
          path: relPath,
          detail: "symlink",
        },
        bytes: null,
      };
    }
    return {
      observation: {
        _tag: "unreadable",
        path: relPath,
        detail: err instanceof Error ? err.message : String(err),
      },
      bytes: null,
    };
  } finally {
    if (fd !== undefined) {
      const openedFd = fd;
      Result.try(() => closeSync(openedFd));
    }
  }
};

export const readArtifactFileFromDisk = (input: {
  readonly rootDir: string;
  readonly relativePath: string;
  readonly maxBytes?: number;
}): ArtifactFileObservation =>
  readRegularFileFromDisk({
    rootDir: input.rootDir,
    relativePath: input.relativePath,
    maxBytes: input.maxBytes ?? MAX_ARTIFACT_READ_BYTES,
  }).observation;

const CACHE_ENTRY_ID_RE = /^[A-Za-z0-9._-]+$/u;

export const readCacheEntryFromDisk = (input: {
  readonly cacheDir: string;
  readonly entryId: string;
  readonly expectedKey: H;
  readonly expectedKind: ArtifactKind;
  readonly expectedFormatVersion: string;
  readonly expectedInputsDigest: H;
  readonly maxBytes?: number;
}): CacheLookupResult => {
  if (
    input.entryId.length === 0 ||
    input.entryId === "." ||
    input.entryId === ".." ||
    !CACHE_ENTRY_ID_RE.test(input.entryId)
  ) {
    return {
      _tag: "miss",
      entryId: isNonBlankWellFormed(input.entryId)
        ? input.entryId
        : "<invalid>",
      reason: "malformed-metadata",
      cacheKey: input.expectedKey,
      message: "Cache miss: entryId must be a single safe filename segment",
    };
  }
  const metaPath = `${input.entryId}.meta.json`;
  const binPath = `${input.entryId}.bin`;
  const metaRead = readRegularFileFromDisk({
    rootDir: input.cacheDir,
    relativePath: metaPath,
    maxBytes: 1_048_576,
  });
  let metadataJson: string | null = null;
  if (metaRead.observation._tag === "file" && metaRead.bytes !== null) {
    const decoded = Result.try(() =>
      new TextDecoder("utf-8", { fatal: true }).decode(
        metaRead.bytes ?? new Uint8Array()
      )
    );
    if (Result.isFailure(decoded)) {
      return {
        _tag: "miss",
        entryId: input.entryId,
        reason: "malformed-metadata",
        cacheKey: input.expectedKey,
        message: `Cache miss for ${input.entryId}: metadata file is not valid UTF-8`,
      };
    }
    metadataJson = decoded.success;
  } else if (metaRead.observation._tag === "not-regular-file") {
    return {
      _tag: "miss",
      entryId: input.entryId,
      reason: "not-regular-file",
      cacheKey: input.expectedKey,
      message: `Cache miss for ${input.entryId}: metadata file is not a regular file (${metaRead.observation.detail})`,
    };
  } else if (metaRead.observation._tag === "unreadable") {
    return {
      _tag: "miss",
      entryId: input.entryId,
      reason: "unreadable",
      cacheKey: input.expectedKey,
      message: `Cache miss for ${input.entryId}: metadata file is unreadable (${metaRead.observation.detail})`,
    };
  }

  const binRead = readRegularFileFromDisk({
    rootDir: input.cacheDir,
    relativePath: binPath,
    maxBytes: input.maxBytes ?? MAX_ARTIFACT_READ_BYTES,
  });

  return evaluateCacheEntryLookup({
    entryId: input.entryId,
    expectedKey: input.expectedKey,
    expectedKind: input.expectedKind,
    expectedFormatVersion: input.expectedFormatVersion,
    expectedInputsDigest: input.expectedInputsDigest,
    metadataJson,
    file: binRead.observation,
  });
};
