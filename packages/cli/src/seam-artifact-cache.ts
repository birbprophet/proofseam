import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as R from "effect/Result";
import * as S from "effect/Schema";

import { ancErr, hexOf, lstat } from "./cache-fs.ts";
import * as Sh from "./cli-shared.ts";
import {
  artifactCacheFs,
  type ArtifactCacheError,
} from "./seam-artifact-cache-fs.ts";

const {
  errOf,
  validateCacheDir,
  readBytesNoFollow,
  ensureCleanDir,
  publishAtomicBytes,
  materializeBlobCow,
} = artifactCacheFs;

export type { ArtifactCacheError } from "./seam-artifact-cache-fs.ts";
export const DEFAULT_ARTIFACT_CACHE_DIR = ".proofseam-cache/artifacts";

export type ArtifactCacheLookupResult =
  | {
      readonly _tag: "Hit";
      readonly entry: C.ArtifactCacheEntry;
      readonly entryPath: string;
      readonly materializationMode: C.MaterializationMode;
      readonly restoredPaths: ReadonlyArray<string>;
    }
  | {
      readonly _tag: "Miss";
      readonly cacheKey: C.Sha256Digest;
      readonly entryPath: string;
    }
  | {
      readonly _tag: "Corrupted";
      readonly reason: C.ArtifactCacheInvalidReason;
      readonly message: string;
      readonly entryPath: string;
    };

export interface ArtifactCacheStoreResult {
  readonly entry: C.ArtifactCacheEntry;
  readonly entryPath: string;
  readonly alreadyCached: boolean;
}

const encEntry = S.encodeSync(S.fromJsonString(C.ArtifactCacheEntry));

const resolveCachePaths = (
  cacheDir: string,
  cacheKey: C.Sha256Digest
): R.Result<
  {
    readonly rootDir: string;
    readonly entriesDir: string;
    readonly blobsDir: string;
    readonly entryPath: string;
    readonly keyHex: string;
  },
  ArtifactCacheError
> => {
  const rd = validateCacheDir(cacheDir);
  if (R.isFailure(rd)) return R.fail(rd.failure);
  const hx = hexOf(cacheKey);
  if (R.isFailure(hx))
    return R.fail(errOf("unsafe-path", hx.failure.message, "unsafe-path"));
  const entriesDir = path.join(rd.success, "entries");
  const blobsDir = path.join(rd.success, "blobs");
  const entryPath = path.join(entriesDir, `${hx.success[1]}.json`);
  return R.succeed({
    rootDir: rd.success,
    entriesDir,
    blobsDir,
    entryPath,
    keyHex: hx.success[1],
  });
};

export const lookupAndRestoreSeamArtifacts = (input: {
  readonly cacheDir: string;
  readonly cwd: string;
  readonly expectedCacheKey: C.Sha256Digest;
  readonly expectedInputDigest: C.Sha256Digest;
  readonly expectedSeamId: string;
  readonly expectedArtifacts: ReadonlyArray<C.SeamArtifactSpec>;
  readonly hmacKey?: string | Uint8Array | undefined;
}): R.Result<ArtifactCacheLookupResult, ArtifactCacheError> => {
  const paths = resolveCachePaths(input.cacheDir, input.expectedCacheKey);
  if (R.isFailure(paths)) return R.fail(paths.failure);
  const { blobsDir, entriesDir, entryPath } = paths.success;
  const corrupt = (
    reason: C.ArtifactCacheInvalidReason,
    message: string
  ): R.Result<ArtifactCacheLookupResult, ArtifactCacheError> =>
    R.succeed({ _tag: "Corrupted", reason, message, entryPath });
  const eAnc = ancErr(entriesDir);
  if (eAnc !== undefined) return corrupt("unsafe-path", eAnc);
  const dSt = lstat(entriesDir);
  if (dSt === undefined) {
    return R.succeed({
      _tag: "Miss",
      cacheKey: input.expectedCacheKey,
      entryPath,
    });
  }
  if (dSt.isSymbolicLink() || !dSt.isDirectory())
    return corrupt("unsafe-path", `Unsafe cache entries dir: ${entriesDir}`);
  const rawRes = readBytesNoFollow(entryPath);
  if (R.isFailure(rawRes)) return R.fail(rawRes.failure);
  if (rawRes.success._tag === "Missing") {
    return R.succeed({
      _tag: "Miss",
      cacheKey: input.expectedCacheKey,
      entryPath,
    });
  }
  if (rawRes.success._tag === "Unsafe")
    return corrupt("unsafe-path", rawRes.success.message);
  const utf8 = Sh.decodeStrictUtf8({
    bytes: rawRes.success.bytes,
    label: entryPath,
  });
  if (R.isFailure(utf8)) return corrupt("corrupt-json", utf8.failure);
  const parsed = C.parseStrictJson(utf8.success);
  if (R.isFailure(parsed))
    return corrupt(
      "corrupt-json",
      `Corrupted cache JSON: ${parsed.failure.message}`
    );
  const validated = C.validateArtifactCacheEntry({
    raw: parsed.success,
    expectedCacheKey: input.expectedCacheKey,
    expectedInputDigest: input.expectedInputDigest,
    expectedSeamId: input.expectedSeamId,
    expectedArtifactPaths: A.map(input.expectedArtifacts, (a) => a.relPath),
    hmacKey: input.hmacKey,
  });
  if (R.isFailure(validated))
    return corrupt(validated.failure.reason, validated.failure.message);
  const entry = validated.success;
  const bAnc = ancErr(blobsDir);
  if (bAnc !== undefined) return corrupt("unsafe-path", bAnc);
  const expectedByPath = new Map(
    A.map(input.expectedArtifacts, (a) => [a.relPath, a.kind] as const)
  );
  const verifiedBlobs: Array<{
    readonly artifact: C.CachedArtifactRecord;
    readonly blobPath: string;
  }> = [];
  for (const art of entry.artifacts) {
    const wantKind = expectedByPath.get(art.relPath);
    if (wantKind !== art.kind) {
      return corrupt(
        "artifact-list-mismatch",
        `Cached artifact kind ${art.kind} != expected ${String(wantKind)} for ${art.relPath}`
      );
    }
    const blobHex = hexOf(art.sha256);
    if (R.isFailure(blobHex))
      return corrupt("unsafe-path", blobHex.failure.message);
    const blobPath = path.join(blobsDir, blobHex.success[1]);
    const blobRead = readBytesNoFollow(blobPath);
    if (R.isFailure(blobRead)) return R.fail(blobRead.failure);
    if (blobRead.success._tag === "Missing")
      return corrupt("missing-blob", `Missing cached blob for ${art.relPath}`);
    if (blobRead.success._tag === "Unsafe")
      return corrupt("unsafe-path", blobRead.success.message);
    const bytes = blobRead.success.bytes;
    if (bytes.byteLength !== art.sizeBytes) {
      return corrupt(
        "blob-size-mismatch",
        `Cached blob size ${String(bytes.byteLength)} != expected ${String(art.sizeBytes)} for ${art.relPath}`
      );
    }
    const actualHash = C.sha256Digest(bytes);
    if (actualHash !== art.sha256) {
      return corrupt(
        "blob-digest-mismatch",
        `Cached blob digest ${actualHash} != expected ${art.sha256} for ${art.relPath}`
      );
    }
    const magic = C.validateArtifactMagicBytes({ kind: art.kind, bytes });
    if (R.isFailure(magic)) {
      return corrupt(
        "invalid-artifact-header",
        `${art.relPath}: ${magic.failure.message}`
      );
    }
    verifiedBlobs.push({ artifact: art, blobPath });
  }
  let overallMode: C.MaterializationMode =
    verifiedBlobs.length === 0 ? "none" : "cow";
  const restoredPaths: Array<string> = [];
  for (const { artifact, blobPath } of verifiedBlobs) {
    const mat = materializeBlobCow({
      blobPath,
      cwd: input.cwd,
      relPath: artifact.relPath,
      expectedSha256: artifact.sha256,
      executable: artifact.kind === "native",
    });
    if (R.isFailure(mat)) {
      if (mat.failure.reason !== undefined)
        return corrupt(mat.failure.reason, mat.failure.message);
      return R.fail(mat.failure);
    }
    if (mat.success === "copy") overallMode = "copy";
    restoredPaths.push(artifact.relPath);
  }
  return R.succeed({
    _tag: "Hit",
    entry,
    entryPath,
    materializationMode: overallMode,
    restoredPaths,
  });
};

export const storeSeamArtifacts = (input: {
  readonly cacheDir: string;
  readonly cwd: string;
  readonly cacheKey: C.Sha256Digest;
  readonly inputDigest: C.Sha256Digest;
  readonly seamId: string;
  readonly kind: C.SeamKind;
  readonly artifacts: ReadonlyArray<C.SeamArtifactSpec>;
  readonly hmacKey?: string | Uint8Array | undefined;
}): R.Result<ArtifactCacheStoreResult, ArtifactCacheError> => {
  const paths = resolveCachePaths(input.cacheDir, input.cacheKey);
  if (R.isFailure(paths)) return R.fail(paths.failure);
  const { blobsDir, entriesDir, entryPath, keyHex } = paths.success;
  const eDirOk = ensureCleanDir(entriesDir);
  if (R.isFailure(eDirOk)) return R.fail(eDirOk.failure);
  const bDirOk = ensureCleanDir(blobsDir);
  if (R.isFailure(bDirOk)) return R.fail(bDirOk.failure);
  const records: Array<C.CachedArtifactRecord> = [];
  for (const art of input.artifacts) {
    if (!C.isSeamRepoPath(art.relPath))
      return R.fail(
        errOf(
          "unsafe-path",
          `Artifact path escapes repo root: ${art.relPath}`,
          "unsafe-path"
        )
      );
    const abs = path.resolve(input.cwd, art.relPath);
    if (Sh.insideCwd({ cwd: input.cwd, file: abs }) === undefined)
      return R.fail(
        errOf(
          "unsafe-path",
          `Artifact path escapes cwd: ${art.relPath}`,
          "unsafe-path"
        )
      );
    const anc = ancErr(path.dirname(abs));
    if (anc !== undefined)
      return R.fail(errOf("unsafe-path", anc, "unsafe-path"));
    const readRes = readBytesNoFollow(abs);
    if (R.isFailure(readRes)) return R.fail(readRes.failure);
    if (readRes.success._tag === "Missing")
      return R.fail(
        errOf(
          "invalid-artifact",
          `Produced artifact is missing: ${art.relPath}`
        )
      );
    if (readRes.success._tag === "Unsafe")
      return R.fail(
        errOf("unsafe-path", readRes.success.message, "unsafe-path")
      );
    const bytes = readRes.success.bytes;
    const magic = C.validateArtifactMagicBytes({ kind: art.kind, bytes });
    if (R.isFailure(magic))
      return R.fail(
        errOf(
          "invalid-artifact",
          `Produced artifact ${art.relPath} invalid: ${magic.failure.message}`,
          "invalid-artifact-header"
        )
      );
    const sha256 = C.sha256Digest(bytes);
    const hx = hexOf(sha256);
    if (R.isFailure(hx))
      return R.fail(errOf("unsafe-path", hx.failure.message, "unsafe-path"));
    const blobPath = path.join(blobsDir, hx.success[1]);
    const pub = publishAtomicBytes({
      dir: blobsDir,
      target: blobPath,
      stem: hx.success[1],
      bytes,
      mode: 0o444,
    });
    if (R.isFailure(pub)) return R.fail(pub.failure);
    if (pub.success === "exists") {
      const existing = readBytesNoFollow(blobPath);
      if (
        R.isFailure(existing) ||
        existing.success._tag !== "Ok" ||
        C.sha256Digest(existing.success.bytes) !== sha256
      ) {
        return R.fail(
          errOf(
            "corrupted",
            `Corrupted existing blob at ${blobPath} for ${art.relPath}`,
            "blob-digest-mismatch"
          )
        );
      }
    }
    records.push({
      relPath: art.relPath,
      kind: art.kind,
      sizeBytes: bytes.byteLength,
      sha256,
    });
  }
  const baseBody = {
    schemaVersion: C.ARTIFACT_CACHE_SCHEMA_VERSION,
    seamId: input.seamId,
    kind: input.kind,
    cacheKey: input.cacheKey,
    inputDigest: input.inputDigest,
    artifacts: records,
  };
  const manifestDigest = C.computeArtifactCacheManifestDigest(baseBody);
  let entry: C.ArtifactCacheEntry = { ...baseBody, manifestDigest };
  if (input.hmacKey !== undefined) {
    const signed = C.signArtifactCacheEntry({ entry, hmacKey: input.hmacKey });
    if (R.isFailure(signed))
      return R.fail(errOf("corrupted", signed.failure, "hmac-rejected"));
    entry = signed.success;
  }
  const encoded = Buffer.from(encEntry(entry), "utf8");
  const pubEntry = publishAtomicBytes({
    dir: entriesDir,
    target: entryPath,
    stem: keyHex,
    bytes: new Uint8Array(encoded),
    mode: 0o600,
  });
  if (R.isFailure(pubEntry)) return R.fail(pubEntry.failure);
  if (pubEntry.success === "exists") {
    const existing = readBytesNoFollow(entryPath);
    if (R.isFailure(existing) || existing.success._tag !== "Ok")
      return R.fail(
        errOf(
          "corrupted",
          `Existing cache entry unreadable: ${entryPath}`,
          "corrupt-json"
        )
      );
    const utf8 = Sh.decodeStrictUtf8({
      bytes: existing.success.bytes,
      label: entryPath,
    });
    if (R.isFailure(utf8))
      return R.fail(errOf("corrupted", utf8.failure, "corrupt-json"));
    const parsed = C.parseStrictJson(utf8.success);
    if (R.isFailure(parsed))
      return R.fail(errOf("corrupted", parsed.failure.message, "corrupt-json"));
    const check = C.validateArtifactCacheEntry({
      raw: parsed.success,
      expectedCacheKey: input.cacheKey,
      expectedInputDigest: input.inputDigest,
      expectedSeamId: input.seamId,
      expectedArtifactPaths: A.map(input.artifacts, (a) => a.relPath),
      hmacKey: input.hmacKey,
    });
    if (
      R.isFailure(check) ||
      check.success.manifestDigest !== entry.manifestDigest
    )
      return R.fail(
        errOf(
          "corrupted",
          `Existing cache entry conflict or corruption at ${entryPath}`,
          R.isFailure(check) ? check.failure.reason : "manifest-digest-mismatch"
        )
      );
    return R.succeed({ entry: check.success, entryPath, alreadyCached: true });
  }
  return R.succeed({ entry, entryPath, alreadyCached: false });
};
