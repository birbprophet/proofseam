import { createHmac, timingSafeEqual } from "node:crypto";

import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { canonicalJson, isUsableHmacKey } from "../receipt.ts";
import { type Sha256Digest, sha256Digest, strict } from "../text.ts";
import {
  ARTIFACT_CACHE_SCHEMA_VERSION,
  type ArtifactCacheEntry,
  type ArtifactCacheInvalidReason,
  type BuildArtifactKind,
  type CachedArtifactRecord,
  normalizeRecordEntries,
  type PreconditionCheckStatus,
  type SeamKind,
  sortStrings,
} from "./schema.ts";

export interface SeamArtifactCacheKeyInput {
  readonly seamId: string;
  readonly kind: SeamKind;
  readonly toolchain: Readonly<Record<string, string>>;
  readonly flags: ReadonlyArray<string>;
  readonly argv: ReadonlyArray<string>;
  readonly inputs: ReadonlyArray<{
    readonly path: string;
    readonly sha256: Sha256Digest;
  }>;
  readonly dependencyArtifactDigests: ReadonlyArray<{
    readonly seamId: string;
    readonly sha256: Sha256Digest;
  }>;
  readonly artifactPaths: ReadonlyArray<string>;
}

export interface ComputedSeamArtifactKey {
  readonly inputDigest: Sha256Digest;
  readonly cacheKey: Sha256Digest;
}

export const computeSeamArtifactCacheKey = (
  input: SeamArtifactCacheKeyInput
): ComputedSeamArtifactKey => {
  const sortedInputs = Arr.sortWith(
    input.inputs,
    (x) => `${x.path}\0${x.sha256}`,
    Order.String
  );
  const sortedDeps = Arr.sortWith(
    input.dependencyArtifactDigests,
    (x) => `${x.seamId}\0${x.sha256}`,
    Order.String
  );
  const sortedArts = sortStrings(input.artifactPaths);
  const inputDigest = sha256Digest(
    canonicalJson([
      "proofseam:seam-inputs/1",
      normalizeRecordEntries(input.toolchain),
      [...input.flags],
      [...input.argv],
      Arr.map(sortedInputs, (x) => [x.path, x.sha256]),
      Arr.map(sortedDeps, (x) => [x.seamId, x.sha256]),
      sortedArts,
    ])
  );
  const cacheKey = sha256Digest(
    canonicalJson([
      ARTIFACT_CACHE_SCHEMA_VERSION,
      input.seamId,
      input.kind,
      inputDigest,
    ])
  );
  return { inputDigest, cacheKey };
};

export const computeArtifactCacheManifestDigest = (
  entry: Omit<ArtifactCacheEntry, "manifestDigest" | "hmacSha256">
): Sha256Digest => {
  const sortedArts = Arr.sortWith(
    entry.artifacts,
    (a) => a.relPath,
    Order.String
  );
  return sha256Digest(
    canonicalJson([
      "proofseam:artifact-cache-manifest/1",
      entry.schemaVersion,
      entry.seamId,
      entry.kind,
      entry.cacheKey,
      entry.inputDigest,
      Arr.map(sortedArts, (a) => [a.relPath, a.kind, a.sizeBytes, a.sha256]),
    ])
  );
};

export const signArtifactCacheEntry = (input: {
  readonly entry: Omit<ArtifactCacheEntry, "hmacSha256">;
  readonly hmacKey: string | Uint8Array;
}): Result.Result<ArtifactCacheEntry, string> => {
  const { entry, hmacKey } = input;
  if (!isUsableHmacKey(hmacKey))
    return Result.fail("Artifact cache HMAC key is blank or malformed");
  const digest = computeArtifactCacheManifestDigest(entry);
  if (digest !== entry.manifestDigest)
    return Result.fail("Artifact cache manifestDigest mismatch");
  const tag = `sha256:${createHmac("sha256", hmacKey).update(digest).digest("hex")}`;
  return Result.succeed({ ...entry, hmacSha256: tag });
};

export const verifyArtifactCacheEntryHmac = (input: {
  readonly entry: ArtifactCacheEntry;
  readonly hmacKey: string | Uint8Array;
}): Result.Result<void, string> => {
  const { entry, hmacKey } = input;
  if (!isUsableHmacKey(hmacKey))
    return Result.fail("Artifact cache HMAC key is blank or malformed");
  if (entry.hmacSha256 === undefined)
    return Result.fail("Cached artifact entry is missing required HMAC tag");
  const expected = `sha256:${createHmac("sha256", hmacKey).update(entry.manifestDigest).digest("hex")}`;
  const a = Buffer.from(entry.hmacSha256, "utf8");
  const b = Buffer.from(expected, "utf8");
  if (a.length !== b.length || !timingSafeEqual(a, b))
    return Result.fail("Cached artifact entry HMAC mismatch");
  return Result.succeed(undefined);
};

const WASM_MAGIC = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] as const;
const OLEAN_MAGIC = [0x6f, 0x6c, 0x65, 0x61, 0x6e] as const;
const ELF_MAGIC = [0x7f, 0x45, 0x4c, 0x46] as const;
const MACHO_MAGICS: ReadonlyArray<ReadonlyArray<number>> = [
  [0xfe, 0xed, 0xfa, 0xce],
  [0xfe, 0xed, 0xfa, 0xcf],
  [0xce, 0xfa, 0xed, 0xfe],
  [0xcf, 0xfa, 0xed, 0xfe],
  [0xca, 0xfe, 0xba, 0xbe],
];

const hasPrefix = (
  bytes: Uint8Array,
  magic: ReadonlyArray<number>
): boolean => {
  if (bytes.byteLength < magic.length) return false;
  for (let i = 0; i < magic.length; i += 1) {
    if (bytes[i] !== magic[i]) return false;
  }
  return true;
};

export const validateArtifactMagicBytes = (input: {
  readonly kind: BuildArtifactKind;
  readonly bytes: Uint8Array;
  readonly minBytes?: number | undefined;
}): Result.Result<
  void,
  { readonly status: PreconditionCheckStatus; readonly message: string }
> => {
  const { bytes, kind } = input;
  const minBytes = input.minBytes ?? 1;
  if (bytes.byteLength < minBytes) {
    return Result.fail({
      status: "too-small",
      message: `Artifact size ${String(bytes.byteLength)} bytes is below minimum ${String(minBytes)}`,
    });
  }
  if (kind === "wasm") {
    if (!hasPrefix(bytes, WASM_MAGIC)) {
      return Result.fail({
        status: "invalid-wasm-header",
        message: "WASM artifact lacks valid \\0asm v1 binary header",
      });
    }
    return Result.succeed(undefined);
  }
  if (kind === "olean") {
    if (!hasPrefix(bytes, OLEAN_MAGIC)) {
      return Result.fail({
        status: "invalid-olean-header",
        message: "Lean .olean artifact lacks valid 'olean' magic header",
      });
    }
    return Result.succeed(undefined);
  }
  if (kind === "native") {
    const isElf = hasPrefix(bytes, ELF_MAGIC);
    const isMachO = Arr.some(MACHO_MAGICS, (m) => hasPrefix(bytes, m));
    const isPe = hasPrefix(bytes, [0x4d, 0x5a]);
    const isShebang = hasPrefix(bytes, [0x23, 0x21]);
    if (!isElf && !isMachO && !isPe && !isShebang) {
      return Result.fail({
        status: "invalid-native-header",
        message: "Native binary lacks recognized ELF, Mach-O, PE, or #! header",
      });
    }
    return Result.succeed(undefined);
  }
  return Result.succeed(undefined);
};

export const validateArtifactCacheEntry = (input: {
  readonly raw: unknown;
  readonly expectedCacheKey: Sha256Digest;
  readonly expectedInputDigest: Sha256Digest;
  readonly expectedSeamId: string;
  readonly expectedArtifactPaths: ReadonlyArray<string>;
  readonly hmacKey?: string | Uint8Array | undefined;
}): Result.Result<
  ArtifactCacheEntry,
  { readonly reason: ArtifactCacheInvalidReason; readonly message: string }
> => {
  const decoded = S.decodeUnknownResult(
    S.Struct({
      schemaVersion: S.Literal(ARTIFACT_CACHE_SCHEMA_VERSION),
      seamId: S.NonEmptyString,
      kind: S.Literals(["lean-olean", "wasm", "native", "trace", "contract"]),
      cacheKey: S.NonEmptyString,
      inputDigest: S.NonEmptyString,
      artifacts: S.Array(
        S.Struct({
          relPath: S.NonEmptyString,
          kind: S.Literals(["wasm", "native", "olean", "file"]),
          sizeBytes: S.Int.check(S.isGreaterThanOrEqualTo(1)),
          sha256: S.NonEmptyString.check(S.isPattern(/^sha256:[0-9a-f]{64}$/)),
        })
      ),
      manifestDigest: S.NonEmptyString.check(
        S.isPattern(/^sha256:[0-9a-f]{64}$/)
      ),
      hmacSha256: S.optionalKey(
        S.NonEmptyString.check(S.isPattern(/^sha256:[0-9a-f]{64}$/))
      ),
    })
  )(input.raw, strict);
  if (Result.isFailure(decoded)) {
    return Result.fail({
      reason: "invalid-entry",
      message: decoded.failure.message,
    });
  }
  const entry: ArtifactCacheEntry = decoded.success;
  if (entry.seamId !== input.expectedSeamId) {
    return Result.fail({
      reason: "seam-id-mismatch",
      message: `Cached seamId ${entry.seamId} != ${input.expectedSeamId}`,
    });
  }
  if (entry.cacheKey !== input.expectedCacheKey) {
    return Result.fail({
      reason: "key-mismatch",
      message: `Cached key ${entry.cacheKey} != ${input.expectedCacheKey}`,
    });
  }
  if (entry.inputDigest !== input.expectedInputDigest) {
    return Result.fail({
      reason: "input-digest-mismatch",
      message: `Cached inputDigest ${entry.inputDigest} != ${input.expectedInputDigest}`,
    });
  }
  const expectedManifest = computeArtifactCacheManifestDigest(entry);
  if (entry.manifestDigest !== expectedManifest) {
    return Result.fail({
      reason: "manifest-digest-mismatch",
      message: `manifestDigest ${entry.manifestDigest} != ${expectedManifest}`,
    });
  }
  if (input.hmacKey !== undefined) {
    const hmac = verifyArtifactCacheEntryHmac({
      entry,
      hmacKey: input.hmacKey,
    });
    if (Result.isFailure(hmac)) {
      return Result.fail({
        reason: "hmac-rejected",
        message: hmac.failure,
      });
    }
  }
  const actualPaths = sortStrings(Arr.map(entry.artifacts, (a) => a.relPath));
  const wantPaths = sortStrings(input.expectedArtifactPaths);
  if (
    actualPaths.length !== wantPaths.length ||
    !Arr.every(actualPaths, (p, idx) => p === wantPaths[idx])
  ) {
    return Result.fail({
      reason: "artifact-list-mismatch",
      message: `Cached artifacts [${Arr.join(actualPaths, ", ")}] != expected [${Arr.join(wantPaths, ", ")}]`,
    });
  }
  return Result.succeed(entry);
};

export const combineArtifactDigests = (
  artifacts: ReadonlyArray<CachedArtifactRecord>
): Sha256Digest => {
  const sorted = Arr.sortWith(artifacts, (a) => a.relPath, Order.String);
  return sha256Digest(
    canonicalJson([
      "proofseam:seam-artifact-bundle/1",
      Arr.map(sorted, (a) => [a.relPath, a.kind, a.sizeBytes, a.sha256]),
    ])
  );
};
