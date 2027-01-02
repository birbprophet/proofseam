import { randomBytes } from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import { ancErr, hexOf, lstat, tryFs } from "./cache-fs.ts";
import * as Sh from "./cli-shared.ts";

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

export interface ArtifactCacheError {
  readonly code: "unsafe-path" | "corrupted" | "invalid-artifact" | "io";
  readonly reason?: C.ArtifactCacheInvalidReason | undefined;
  readonly message: string;
}

const errOf = (
  code: ArtifactCacheError["code"],
  message: string,
  reason?: C.ArtifactCacheInvalidReason
): ArtifactCacheError => ({
  code,
  message,
  ...(reason === undefined ? {} : { reason }),
});

const errno = (e: unknown): string | undefined =>
  Sh.isRec(e) && typeof e["code"] === "string" ? e["code"] : undefined;

const closeFd = (fd: number) => {
  tryFs(() => fs.closeSync(fd));
};

const validateCacheDir = (
  dir: string
): R.Result<string, ArtifactCacheError> => {
  if (!S.is(C.WellFormedString)(dir) || T.includes("\0")(dir))
    return R.fail(
      errOf("unsafe-path", `Invalid cache directory: ${dir}`, "unsafe-path")
    );
  if (A.some(T.split(/[\\/]/u)(dir), (seg) => seg === ".."))
    return R.fail(
      errOf(
        "unsafe-path",
        `Cache directory must not contain '..': ${dir}`,
        "unsafe-path"
      )
    );
  const abs = path.isAbsolute(dir)
    ? path.resolve(dir)
    : path.resolve(
        R.getOrElse(
          tryFs(() => fs.realpathSync(".")),
          () => path.resolve(".")
        ),
        dir
      );
  const anc = ancErr(abs);
  if (anc !== undefined)
    return R.fail(errOf("unsafe-path", anc, "unsafe-path"));
  return R.succeed(abs);
};

const readBytesNoFollow = (
  filePath: string
): R.Result<
  | { readonly _tag: "Ok"; readonly bytes: Uint8Array }
  | { readonly _tag: "Missing" }
  | { readonly _tag: "Unsafe"; readonly message: string },
  ArtifactCacheError
> => {
  let fd: number | undefined;
  const res = tryFs(() => {
    fd = fs.openSync(filePath, fs.constants.O_RDONLY | fs.constants.O_NOFOLLOW);
    const st = fs.fstatSync(fd);
    if (!st.isFile()) {
      return {
        _tag: "Unsafe" as const,
        message: `Path is not a regular file: ${filePath}`,
      };
    }
    return { _tag: "Ok" as const, bytes: new Uint8Array(fs.readFileSync(fd)) };
  });
  if (fd !== undefined) closeFd(fd);
  if (R.isSuccess(res)) return R.succeed(res.success);
  const code = errno(res.failure);
  if (code === "ENOENT") return R.succeed({ _tag: "Missing" });
  if (code === "ELOOP" || code === "EISDIR") {
    return R.succeed({
      _tag: "Unsafe",
      message: `Path ${code === "ELOOP" ? "must not be a symlink" : "is not a regular file"}: ${filePath}`,
    });
  }
  return R.fail(
    errOf("io", `Failed to read ${filePath}: ${Sh.causeMsg(res.failure)}`)
  );
};

const ensureCleanDir = (dir: string): R.Result<void, ArtifactCacheError> => {
  const anc1 = ancErr(dir);
  if (anc1 !== undefined)
    return R.fail(errOf("unsafe-path", anc1, "unsafe-path"));
  if (lstat(dir) === undefined) {
    const mk = tryFs(() => fs.mkdirSync(dir, { recursive: true }));
    if (R.isFailure(mk))
      return R.fail(
        errOf("io", `Failed to create ${dir}: ${Sh.causeMsg(mk.failure)}`)
      );
  }
  const anc2 = ancErr(dir);
  if (anc2 !== undefined)
    return R.fail(errOf("unsafe-path", anc2, "unsafe-path"));
  const st = lstat(dir);
  if (st === undefined || st.isSymbolicLink() || !st.isDirectory())
    return R.fail(
      errOf("unsafe-path", `Unsafe cache directory: ${dir}`, "unsafe-path")
    );
  return R.succeed(undefined);
};

const publishAtomicBytes = (input: {
  readonly dir: string;
  readonly target: string;
  readonly stem: string;
  readonly bytes: Uint8Array;
  readonly mode: number;
}): R.Result<"created" | "exists", ArtifactCacheError> => {
  const tmp = path.join(
    input.dir,
    `.${input.stem}.${String(process.pid)}.${randomBytes(8).toString("hex")}.tmp`
  );
  let fd: number | undefined;
  const cleanup = () => {
    if (fd !== undefined) closeFd(fd);
    fd = undefined;
    tryFs(() => fs.rmSync(tmp, { force: true }));
  };
  const written = tryFs(() => {
    fd = fs.openSync(
      tmp,
      fs.constants.O_WRONLY | fs.constants.O_CREAT | fs.constants.O_EXCL,
      input.mode
    );
    let off = 0;
    while (off < input.bytes.byteLength) {
      off += fs.writeSync(fd, input.bytes, off, input.bytes.byteLength - off);
    }
    fs.fsyncSync(fd);
    fs.closeSync(fd);
    fd = undefined;
  });
  if (R.isFailure(written)) {
    cleanup();
    return R.fail(
      errOf(
        "io",
        `Failed to write ${input.target}: ${Sh.causeMsg(written.failure)}`
      )
    );
  }
  const linked = tryFs(() => {
    fs.linkSync(tmp, input.target);
    return "created" as const;
  });
  cleanup();
  if (R.isSuccess(linked)) return R.succeed(linked.success);
  if (errno(linked.failure) === "EEXIST") return R.succeed("exists");
  return R.fail(
    errOf(
      "io",
      `Failed to publish ${input.target}: ${Sh.causeMsg(linked.failure)}`
    )
  );
};

const COW_FALLBACK_ERRNOS = new Set([
  "ENOSYS",
  "EOPNOTSUPP",
  "ENOTSUP",
  "EXDEV",
  "EINVAL",
  "EPERM",
]);

const materializeBlobCow = (input: {
  readonly blobPath: string;
  readonly cwd: string;
  readonly relPath: string;
  readonly expectedSha256: C.Sha256Digest;
  readonly executable: boolean;
}): R.Result<C.MaterializationMode, ArtifactCacheError> => {
  const { blobPath, cwd, executable, expectedSha256, relPath } = input;
  if (!C.isSeamRepoPath(relPath))
    return R.fail(
      errOf(
        "unsafe-path",
        `Artifact path escapes repo root: ${relPath}`,
        "unsafe-path"
      )
    );
  const dstPath = path.resolve(cwd, relPath);
  if (Sh.insideCwd({ cwd, file: dstPath }) === undefined)
    return R.fail(
      errOf(
        "unsafe-path",
        `Artifact path escapes cwd: ${relPath}`,
        "unsafe-path"
      )
    );
  const dstDir = path.dirname(dstPath);
  const dirOk = ensureCleanDir(dstDir);
  if (R.isFailure(dirOk)) return R.fail(dirOk.failure);
  const dstStat = lstat(dstPath);
  if (dstStat !== undefined && (dstStat.isSymbolicLink() || !dstStat.isFile()))
    return R.fail(
      errOf(
        "unsafe-path",
        `Artifact target is a symlink or directory: ${relPath}`,
        "unsafe-path"
      )
    );
  const tmpDst = path.join(
    dstDir,
    `.${path.basename(dstPath)}.${String(process.pid)}.${randomBytes(6).toString("hex")}.tmp`
  );
  const cleanup = () => {
    tryFs(() => fs.rmSync(tmpDst, { force: true }));
  };
  let mode: C.MaterializationMode = "copy";
  const cowTry = tryFs(() => {
    fs.copyFileSync(blobPath, tmpDst, fs.constants.COPYFILE_FICLONE_FORCE);
  });
  if (R.isSuccess(cowTry)) {
    mode = "cow";
  } else {
    const code = errno(cowTry.failure);
    if (code === undefined || !COW_FALLBACK_ERRNOS.has(code)) {
      cleanup();
      return R.fail(
        errOf(
          "io",
          `Failed to CoW copy artifact ${relPath}: ${Sh.causeMsg(cowTry.failure)}`
        )
      );
    }
    const copyTry = tryFs(() => {
      fs.copyFileSync(blobPath, tmpDst, fs.constants.COPYFILE_FICLONE);
    });
    if (R.isFailure(copyTry)) {
      cleanup();
      return R.fail(
        errOf(
          "io",
          `Failed to copy artifact ${relPath}: ${Sh.causeMsg(copyTry.failure)}`
        )
      );
    }
  }
  const verify = readBytesNoFollow(tmpDst);
  if (R.isFailure(verify) || verify.success._tag !== "Ok") {
    cleanup();
    return R.fail(
      errOf(
        "corrupted",
        `Restored artifact unreadable for ${relPath}`,
        "blob-digest-mismatch"
      )
    );
  }
  const actualDigest = C.sha256Digest(verify.success.bytes);
  if (actualDigest !== expectedSha256) {
    cleanup();
    return R.fail(
      errOf(
        "corrupted",
        `Restored artifact digest mismatch for ${relPath}: ${actualDigest} != ${expectedSha256}`,
        "blob-digest-mismatch"
      )
    );
  }
  const perm = tryFs(() => {
    fs.chmodSync(tmpDst, executable ? 0o755 : 0o644);
    fs.renameSync(tmpDst, dstPath);
  });
  if (R.isFailure(perm)) {
    cleanup();
    return R.fail(
      errOf(
        "io",
        `Failed to finalize artifact ${relPath}: ${Sh.causeMsg(perm.failure)}`
      )
    );
  }
  return R.succeed(mode);
};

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
