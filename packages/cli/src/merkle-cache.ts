import { randomBytes } from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/contract";
import * as A from "effect/Array";
import { dual } from "effect/Function";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

export const MERKLE_CACHE_ENTRY_SCHEMA_VERSION =
  "merkle-cache-entry/1" as const;

export const DEFAULT_MERKLE_CACHE_DIR = ".proofseam-cache/merkle";

const SHA256_HEX = /^sha256:([0-9a-f]{64})$/u;
const STRICT = { onExcessProperty: "error" } as const;
const encodeJson = S.encodeSync(S.fromJsonString(S.Json));
const decodeJsonUnknown = S.decodeUnknownResult(S.fromJsonString(S.Unknown));

export const MerkleCacheKeyInput = S.Struct({
  nodes: S.Array(C.DepNode),
  targetId: C.DepNodeId,
  pin: C.ToolchainPin,
});
export type MerkleCacheKeyInput = typeof MerkleCacheKeyInput.Type;

export const computeMerkleCacheEntryHash: {
  (receipt: C.VerificationReceipt): (key: C.MerkleCacheKey) => C.Sha256Digest;
  (key: C.MerkleCacheKey, receipt: C.VerificationReceipt): C.Sha256Digest;
} = dual(
  2,
  (key: C.MerkleCacheKey, receipt: C.VerificationReceipt): C.Sha256Digest =>
    C.sha256Digest(
      encodeJson([
        "proofseam:merkle-cache-entry/1",
        {
          schemaVersion: key.schemaVersion,
          targetId: key.targetId,
          targetKind: key.targetKind,
          closureHash: key.closureHash,
          pin: {
            toolchain: key.pin.toolchain,
            backend: key.pin.backend,
            kernelVersion: key.pin.kernelVersion,
          },
          cacheKey: key.cacheKey,
        },
        C.receiptDigest(receipt),
      ])
    )
);

const checkReceiptBindsKey = (
  key: C.MerkleCacheKey,
  receipt: C.VerificationReceipt
): string | undefined => {
  if (receipt.mode === "diagnostic")
    return "Diagnostic audit receipt cannot populate cache";
  if (receipt.backend !== key.pin.backend)
    return `Receipt backend ${receipt.backend} does not match key pin ${key.pin.backend}`;
  if (receipt.toolchain !== key.pin.toolchain)
    return `Receipt toolchain ${receipt.toolchain} does not match key pin ${key.pin.toolchain}`;
  if (receipt.specHash !== key.closureHash)
    return `Receipt specHash ${receipt.specHash} does not match key closureHash ${key.closureHash}`;
  if (key.targetKind === "module") {
    if (receipt.moduleName !== key.targetId)
      return `Receipt moduleName ${receipt.moduleName} does not match module targetId ${key.targetId}`;
    return undefined;
  }
  if (!Str.startsWith(`${receipt.moduleName}.`)(key.targetId))
    return `Theorem targetId ${key.targetId} does not belong to receipt module ${receipt.moduleName}`;
  const hasProvenClaim = A.some(
    receipt.claims,
    (c) => c.name === key.targetId && c.status === "proven"
  );
  if (!hasProvenClaim)
    return `Receipt lacks a proven claim for theorem targetId ${key.targetId}`;
  return undefined;
};

export const MerkleReceiptCacheEntry = S.Struct({
  schemaVersion: S.Literal(MERKLE_CACHE_ENTRY_SCHEMA_VERSION),
  key: C.MerkleCacheKey,
  receipt: C.VerificationReceipt,
  entryHash: C.Sha256Digest,
}).check(
  S.makeFilter((e) => {
    if (e.entryHash !== computeMerkleCacheEntryHash(e.key, e.receipt))
      return "entryHash mismatch";
    return checkReceiptBindsKey(e.key, e.receipt);
  })
);
export type MerkleReceiptCacheEntry = typeof MerkleReceiptCacheEntry.Type;

const RawCacheEntryEnvelope = S.Struct({
  schemaVersion: S.Literal(MERKLE_CACHE_ENTRY_SCHEMA_VERSION),
  key: S.Unknown,
  receipt: S.Unknown,
  entryHash: C.Sha256Digest,
});

export const MerkleCacheStoreErrorCode = S.Literals([
  "schema",
  "dag",
  "unsafe-path",
  "conflict",
  "io",
]);
export type MerkleCacheStoreErrorCode = typeof MerkleCacheStoreErrorCode.Type;

export class MerkleCacheStoreError extends S.TaggedError<
  MerkleCacheStoreError,
  { readonly brand: unique symbol }
>()("MerkleCacheStoreError", {
  code: MerkleCacheStoreErrorCode,
  message: S.String,
}) {}

const storeError = (code: MerkleCacheStoreErrorCode, message: string) =>
  MerkleCacheStoreError.make({ code, message });

export const MerkleCacheInvalidReason = S.Literals([
  "corrupt-json",
  "invalid-entry",
  "key-mismatch",
  "entry-hash-mismatch",
  "unsafe-path",
]);
export type MerkleCacheInvalidReason = typeof MerkleCacheInvalidReason.Type;

export const MerkleCacheLookupResult = S.TaggedUnion({
  Hit: {
    entry: MerkleReceiptCacheEntry,
    entryPath: S.String,
  },
  Miss: {
    cacheKey: C.Sha256Digest,
    entryPath: S.String,
  },
  Invalid: {
    reason: MerkleCacheInvalidReason,
    message: S.String,
    entryPath: S.String,
  },
});
export type MerkleCacheLookupResult = typeof MerkleCacheLookupResult.Type;

export const MerkleCacheVerifyResult = S.Struct({
  ok: S.Boolean,
  status: S.Literals(["hit", "miss", "tampered"]),
  cacheKey: C.Sha256Digest,
  entryPath: S.String,
  entry: S.NullOr(MerkleReceiptCacheEntry),
  reason: S.NullOr(S.String),
});
export type MerkleCacheVerifyResult = typeof MerkleCacheVerifyResult.Type;

export interface PutCachedReceiptInput {
  readonly cacheDir: string;
  readonly key: C.MerkleCacheKey;
  readonly receipt: C.VerificationReceipt;
}

export interface PutCachedReceiptResult {
  readonly entry: MerkleReceiptCacheEntry;
  readonly entryPath: string;
  readonly alreadyCached: boolean;
}

export type LookupCachedReceiptInput =
  | {
      readonly cacheDir: string;
      readonly key: C.MerkleCacheKey;
    }
  | {
      readonly cacheDir: string;
      readonly cacheKey: string;
    };

export const formatMerkleDagError = (err: C.MerkleDagError): string => {
  if (err._tag === "DuplicateNode") return `Duplicate DAG node: ${err.nodeId}`;
  if (err._tag === "MissingNode") return `Missing DAG node: ${err.nodeId}`;
  if (err._tag === "CycleDetected")
    return `Cycle detected in DAG: ${A.join(err.path, " -> ")}`;
  return `Ill-formed string in DAG field: ${err.field}`;
};

export const decodeMerkleCacheKeyInput = (
  input: unknown
): Result.Result<MerkleCacheKeyInput, MerkleCacheStoreError> =>
  Result.mapError(
    S.decodeUnknownResult(MerkleCacheKeyInput)(input, STRICT),
    (e) => storeError("schema", `Invalid Merkle DAG input: ${e.message}`)
  );

export const decodeMerkleCacheKey = (
  input: unknown
): Result.Result<C.MerkleCacheKey, MerkleCacheStoreError> =>
  Result.mapError(S.decodeUnknownResult(C.MerkleCacheKey)(input, STRICT), (e) =>
    storeError("schema", `Invalid MerkleCacheKey: ${e.message}`)
  );

export const decodeVerificationReceipt = (
  input: unknown
): Result.Result<C.VerificationReceipt, MerkleCacheStoreError> =>
  Result.mapError(
    S.decodeUnknownResult(C.VerificationReceipt)(input, STRICT),
    (e) => storeError("schema", `Invalid VerificationReceipt: ${e.message}`)
  );

export const computeKey = (
  input: MerkleCacheKeyInput
): Result.Result<C.MerkleCacheKey, C.MerkleDagError> =>
  C.computeMerkleCacheKey(input);

const extractHex = (
  cacheKey: string
): Result.Result<readonly [C.Sha256Digest, string], MerkleCacheStoreError> => {
  const match = SHA256_HEX.exec(cacheKey);
  const hex = match?.[1];
  const digest = S.decodeResult(C.Sha256Digest)(cacheKey);
  if (hex === undefined || Result.isFailure(digest))
    return Result.fail(
      storeError(
        "unsafe-path",
        `Invalid cacheKey digest (expected sha256:<64 hex>): ${cacheKey}`
      )
    );
  return Result.succeed([digest.success, hex]);
};

const hasParentSegment = (rawPath: string): boolean =>
  A.some(Str.split(rawPath, /[\\/]/u), (seg) => seg === "..");

const validateCacheDirString = (
  cacheDir: string
): Result.Result<string, MerkleCacheStoreError> => {
  if (!S.is(C.WellFormedString)(cacheDir) || Str.includes("\0")(cacheDir))
    return Result.fail(
      storeError("unsafe-path", `Invalid cache directory: ${cacheDir}`)
    );
  if (hasParentSegment(cacheDir))
    return Result.fail(
      storeError(
        "unsafe-path",
        `Cache directory must not contain '..': ${cacheDir}`
      )
    );
  if (path.isAbsolute(cacheDir)) return Result.succeed(path.resolve(cacheDir));
  let base: string;
  try {
    base = fs.realpathSync(".");
  } catch {
    base = path.resolve(".");
  }
  return Result.succeed(path.resolve(base, cacheDir));
};

const checkDirectoryAncestors = (resolvedDir: string): string | undefined => {
  const parsed = path.parse(resolvedDir);
  const rel = Str.slice(parsed.root.length)(resolvedDir);
  const parts = A.filter(Str.split(path.sep)(rel), (p) => p !== "");
  let at = parsed.root;
  for (const part of parts) {
    at = path.join(at, part);
    const st = fs.lstatSync(at, { throwIfNoEntry: false });
    if (st === undefined) break;
    if (st.isSymbolicLink())
      return `Cache directory must not traverse a symlink: ${at}`;
    if (!st.isDirectory())
      return `Cache directory path component is not a directory: ${at}`;
  }
  return undefined;
};

export const cacheEntryPath: {
  (
    cacheKey: string
  ): (cacheDir: string) => Result.Result<string, MerkleCacheStoreError>;
  (
    cacheDir: string,
    cacheKey: string
  ): Result.Result<string, MerkleCacheStoreError>;
} = dual(
  2,
  (
    cacheDir: string,
    cacheKey: string
  ): Result.Result<string, MerkleCacheStoreError> =>
    Result.flatMap(validateCacheDirString(cacheDir), (resolvedDir) =>
      Result.flatMap(extractHex(cacheKey), ([, hex]) => {
        const fileName = `${hex}.json`;
        const entryPath = path.resolve(resolvedDir, fileName);
        if (
          path.dirname(entryPath) !== resolvedDir ||
          path.basename(entryPath) !== fileName
        )
          return Result.fail(
            storeError(
              "unsafe-path",
              `Cache entry escapes cache directory: ${cacheKey}`
            )
          );
        return Result.succeed(entryPath);
      })
    )
);

const checkKeyMatchesExpected = (
  actual: C.MerkleCacheKey,
  expected: C.MerkleCacheKey
): string | undefined => {
  if (actual.cacheKey !== expected.cacheKey)
    return `cacheKey mismatch: stored ${actual.cacheKey} != expected ${expected.cacheKey}`;
  if (actual.closureHash !== expected.closureHash)
    return `closureHash mismatch: stored ${actual.closureHash} != expected ${expected.closureHash}`;
  if (actual.targetId !== expected.targetId)
    return `targetId mismatch: stored ${actual.targetId} != expected ${expected.targetId}`;
  if (actual.targetKind !== expected.targetKind)
    return `targetKind mismatch: stored ${actual.targetKind} != expected ${expected.targetKind}`;
  if (actual.pin.toolchain !== expected.pin.toolchain)
    return `toolchain mismatch: stored ${actual.pin.toolchain} != expected ${expected.pin.toolchain}`;
  if (actual.pin.backend !== expected.pin.backend)
    return `backend mismatch: stored ${actual.pin.backend} != expected ${expected.pin.backend}`;
  if (actual.pin.kernelVersion !== expected.pin.kernelVersion)
    return `kernelVersion mismatch: stored ${actual.pin.kernelVersion} != expected ${expected.pin.kernelVersion}`;
  return undefined;
};

const encodeEntry = S.encodeSync(S.fromJsonString(MerkleReceiptCacheEntry));

const writeAllSync = (fd: number, buf: Buffer): void => {
  let offset = 0;
  while (offset < buf.length) {
    offset += fs.writeSync(fd, buf, offset, buf.length - offset);
  }
};

const errnoCode = (cause: unknown): string | undefined =>
  typeof cause === "object" &&
  cause !== null &&
  "code" in cause &&
  typeof cause.code === "string"
    ? cause.code
    : undefined;

const readNoFollow = (
  entryPath: string
): Result.Result<
  | { readonly _tag: "Ok"; readonly text: string }
  | { readonly _tag: "Missing" }
  | { readonly _tag: "Unsafe"; readonly message: string },
  MerkleCacheStoreError
> => {
  let fd: number | undefined;
  try {
    fd = fs.openSync(
      entryPath,
      fs.constants.O_RDONLY | fs.constants.O_NOFOLLOW
    );
    const st = fs.fstatSync(fd);
    if (!st.isFile())
      return Result.succeed({
        _tag: "Unsafe",
        message: `Cache entry is not a regular file: ${entryPath}`,
      });
    const text = fs.readFileSync(fd, "utf8");
    return Result.succeed({ _tag: "Ok", text });
  } catch (cause) {
    const code = errnoCode(cause);
    if (code === "ENOENT") return Result.succeed({ _tag: "Missing" });
    if (code === "ELOOP" || code === "EISDIR")
      return Result.succeed({
        _tag: "Unsafe",
        message:
          code === "ELOOP"
            ? `Cache entry must not be a symlink: ${entryPath}`
            : `Cache entry is not a regular file: ${entryPath}`,
      });
    return Result.fail(
      storeError(
        "io",
        `Failed to read cache entry ${entryPath}: ${cause instanceof Error ? cause.message : String(cause)}`
      )
    );
  } finally {
    if (fd !== undefined) {
      try {
        fs.closeSync(fd);
      } catch {
        fd = undefined;
      }
    }
  }
};

const publishImmutable = (
  dir: string,
  targetPath: string,
  hex: string,
  content: string
): Result.Result<"created" | "exists", MerkleCacheStoreError> => {
  const nonce = randomBytes(8).toString("hex");
  const tmpPath = path.join(dir, `.${hex}.${String(process.pid)}.${nonce}.tmp`);
  let fd: number | undefined;
  try {
    fd = fs.openSync(
      tmpPath,
      fs.constants.O_WRONLY | fs.constants.O_CREAT | fs.constants.O_EXCL,
      0o600
    );
    writeAllSync(fd, Buffer.from(content, "utf8"));
    fs.fsyncSync(fd);
    fs.closeSync(fd);
    fd = undefined;
    try {
      fs.linkSync(tmpPath, targetPath);
      return Result.succeed("created");
    } catch (cause) {
      if (errnoCode(cause) === "EEXIST") return Result.succeed("exists");
      return Result.fail(
        storeError(
          "io",
          `Failed to publish cache entry ${targetPath}: ${cause instanceof Error ? cause.message : String(cause)}`
        )
      );
    }
  } catch (cause) {
    return Result.fail(
      storeError(
        "io",
        `Failed to write cache entry ${targetPath}: ${cause instanceof Error ? cause.message : String(cause)}`
      )
    );
  } finally {
    if (fd !== undefined) {
      try {
        fs.closeSync(fd);
      } catch {
        fd = undefined;
      }
    }
    try {
      fs.rmSync(tmpPath, { force: true });
    } catch {
      fd = undefined;
    }
  }
};

const reconcileExisting = (
  cacheDir: string,
  key: C.MerkleCacheKey,
  entry: MerkleReceiptCacheEntry,
  entryPath: string
): Result.Result<PutCachedReceiptResult, MerkleCacheStoreError> => {
  const existing = getCachedReceipt({ cacheDir, key });
  if (Result.isFailure(existing)) return Result.fail(existing.failure);
  const found = existing.success;
  if (found._tag === "Hit" && found.entry.entryHash === entry.entryHash)
    return Result.succeed({
      entry: found.entry,
      entryPath,
      alreadyCached: true,
    });
  if (found._tag === "Hit")
    return Result.fail(
      storeError(
        "conflict",
        `Immutable cache entry already exists for ${key.cacheKey} with different entryHash ${found.entry.entryHash} != ${entry.entryHash}`
      )
    );
  if (found._tag === "Invalid")
    return Result.fail(
      storeError(
        found.reason === "unsafe-path" ? "unsafe-path" : "conflict",
        `Refusing to overwrite invalid existing cache entry at ${entryPath}: ${found.reason}: ${found.message}`
      )
    );
  return Result.fail(
    storeError(
      "conflict",
      `Cache entry disappeared during immutable reconciliation: ${entryPath}`
    )
  );
};

export const putCachedReceipt = (
  input: PutCachedReceiptInput
): Result.Result<PutCachedReceiptResult, MerkleCacheStoreError> => {
  const validKey = decodeMerkleCacheKey(input.key);
  if (Result.isFailure(validKey)) return Result.fail(validKey.failure);
  const validReceipt = decodeVerificationReceipt(input.receipt);
  if (Result.isFailure(validReceipt)) return Result.fail(validReceipt.failure);
  const key = validKey.success;
  const receipt = validReceipt.success;
  const bindErr = checkReceiptBindsKey(key, receipt);
  if (bindErr !== undefined) return Result.fail(storeError("schema", bindErr));
  const entryHash = computeMerkleCacheEntryHash(key, receipt);
  const decodedEntry = S.decodeResult(MerkleReceiptCacheEntry)(
    {
      schemaVersion: MERKLE_CACHE_ENTRY_SCHEMA_VERSION,
      key,
      receipt,
      entryHash,
    },
    STRICT
  );
  if (Result.isFailure(decodedEntry))
    return Result.fail(
      storeError(
        "schema",
        `Invalid cache entry: ${decodedEntry.failure.message}`
      )
    );
  const entry = decodedEntry.success;
  const entryPathRes = cacheEntryPath(input.cacheDir, key.cacheKey);
  if (Result.isFailure(entryPathRes)) return Result.fail(entryPathRes.failure);
  const hexRes = extractHex(key.cacheKey);
  if (Result.isFailure(hexRes)) return Result.fail(hexRes.failure);
  const [, hex] = hexRes.success;
  const entryPath = entryPathRes.success;
  const resolvedDir = path.dirname(entryPath);
  const ancestorErrBefore = checkDirectoryAncestors(resolvedDir);
  if (ancestorErrBefore !== undefined)
    return Result.fail(storeError("unsafe-path", ancestorErrBefore));
  const dirStat = fs.lstatSync(resolvedDir, { throwIfNoEntry: false });
  if (dirStat === undefined) {
    try {
      fs.mkdirSync(resolvedDir, { recursive: true });
    } catch (cause) {
      return Result.fail(
        storeError(
          "io",
          `Failed to create cache directory ${resolvedDir}: ${cause instanceof Error ? cause.message : String(cause)}`
        )
      );
    }
  }
  const ancestorErrAfter = checkDirectoryAncestors(resolvedDir);
  if (ancestorErrAfter !== undefined)
    return Result.fail(storeError("unsafe-path", ancestorErrAfter));
  const createdStat = fs.lstatSync(resolvedDir, { throwIfNoEntry: false });
  if (
    createdStat === undefined ||
    createdStat.isSymbolicLink() ||
    !createdStat.isDirectory()
  )
    return Result.fail(
      storeError(
        "unsafe-path",
        `Cache directory is unsafe after creation: ${resolvedDir}`
      )
    );
  const existing = fs.lstatSync(entryPath, { throwIfNoEntry: false });
  if (existing !== undefined) {
    if (existing.isSymbolicLink())
      return Result.fail(
        storeError(
          "unsafe-path",
          `Cache entry must not be a symlink: ${entryPath}`
        )
      );
    if (!existing.isFile())
      return Result.fail(
        storeError(
          "unsafe-path",
          `Cache entry is not a regular file: ${entryPath}`
        )
      );
    return reconcileExisting(input.cacheDir, key, entry, entryPath);
  }
  const published = publishImmutable(
    resolvedDir,
    entryPath,
    hex,
    encodeEntry(entry)
  );
  if (Result.isFailure(published)) return Result.fail(published.failure);
  if (published.success === "exists")
    return reconcileExisting(input.cacheDir, key, entry, entryPath);
  return Result.succeed({ entry, entryPath, alreadyCached: false });
};

const invalid = (
  reason: MerkleCacheInvalidReason,
  message: string,
  entryPath: string
): MerkleCacheLookupResult => ({
  _tag: "Invalid",
  reason,
  message,
  entryPath,
});

const resolveLookupTarget = (
  input: LookupCachedReceiptInput
): Result.Result<
  readonly [C.Sha256Digest, C.MerkleCacheKey | undefined, string],
  MerkleCacheStoreError
> => {
  if ("key" in input) {
    const validKey = decodeMerkleCacheKey(input.key);
    if (Result.isFailure(validKey)) return Result.fail(validKey.failure);
    const entryPathRes = cacheEntryPath(
      input.cacheDir,
      validKey.success.cacheKey
    );
    if (Result.isFailure(entryPathRes))
      return Result.fail(entryPathRes.failure);
    return Result.succeed([
      validKey.success.cacheKey,
      validKey.success,
      entryPathRes.success,
    ]);
  }
  const hexRes = extractHex(input.cacheKey);
  if (Result.isFailure(hexRes)) return Result.fail(hexRes.failure);
  const entryPathRes = cacheEntryPath(input.cacheDir, input.cacheKey);
  if (Result.isFailure(entryPathRes)) return Result.fail(entryPathRes.failure);
  return Result.succeed([hexRes.success[0], undefined, entryPathRes.success]);
};

export const getCachedReceipt = (
  input: LookupCachedReceiptInput
): Result.Result<MerkleCacheLookupResult, MerkleCacheStoreError> => {
  const targetRes = resolveLookupTarget(input);
  if (Result.isFailure(targetRes)) return Result.fail(targetRes.failure);
  const [cacheKey, expectedKey, entryPath] = targetRes.success;
  const resolvedDir = path.dirname(entryPath);
  const ancestorErr = checkDirectoryAncestors(resolvedDir);
  if (ancestorErr !== undefined)
    return Result.succeed(invalid("unsafe-path", ancestorErr, entryPath));
  const dirStat = fs.lstatSync(resolvedDir, { throwIfNoEntry: false });
  if (dirStat === undefined)
    return Result.succeed({ _tag: "Miss", cacheKey, entryPath });
  if (dirStat.isSymbolicLink())
    return Result.succeed(
      invalid(
        "unsafe-path",
        `Cache directory must not be a symlink: ${resolvedDir}`,
        entryPath
      )
    );
  if (!dirStat.isDirectory())
    return Result.succeed(
      invalid(
        "unsafe-path",
        `Cache directory is not a directory: ${resolvedDir}`,
        entryPath
      )
    );
  const fileStat = fs.lstatSync(entryPath, { throwIfNoEntry: false });
  if (fileStat === undefined)
    return Result.succeed({ _tag: "Miss", cacheKey, entryPath });
  if (fileStat.isSymbolicLink())
    return Result.succeed(
      invalid(
        "unsafe-path",
        `Cache entry must not be a symlink: ${entryPath}`,
        entryPath
      )
    );
  if (!fileStat.isFile())
    return Result.succeed(
      invalid(
        "unsafe-path",
        `Cache entry is not a regular file: ${entryPath}`,
        entryPath
      )
    );
  const readRes = readNoFollow(entryPath);
  if (Result.isFailure(readRes)) return Result.fail(readRes.failure);
  if (readRes.success._tag === "Missing")
    return Result.succeed({ _tag: "Miss", cacheKey, entryPath });
  if (readRes.success._tag === "Unsafe")
    return Result.succeed(
      invalid("unsafe-path", readRes.success.message, entryPath)
    );
  const parsed = decodeJsonUnknown(readRes.success.text);
  if (Result.isFailure(parsed))
    return Result.succeed(
      invalid(
        "corrupt-json",
        `Corrupted cache JSON: ${parsed.failure.message}`,
        entryPath
      )
    );
  const envelope = S.decodeUnknownResult(RawCacheEntryEnvelope)(
    parsed.success,
    STRICT
  );
  if (Result.isFailure(envelope))
    return Result.succeed(
      invalid(
        "invalid-entry",
        `Invalid cache entry envelope: ${envelope.failure.message}`,
        entryPath
      )
    );
  const decodedKey = S.decodeUnknownResult(C.MerkleCacheKey)(
    envelope.success.key,
    STRICT
  );
  if (Result.isFailure(decodedKey))
    return Result.succeed(
      invalid(
        "key-mismatch",
        `Invalid or mismatched cached key: ${decodedKey.failure.message}`,
        entryPath
      )
    );
  if (decodedKey.success.cacheKey !== cacheKey)
    return Result.succeed(
      invalid(
        "key-mismatch",
        `Cached cacheKey ${decodedKey.success.cacheKey} does not match requested ${cacheKey}`,
        entryPath
      )
    );
  if (expectedKey !== undefined) {
    const mismatch = checkKeyMatchesExpected(decodedKey.success, expectedKey);
    if (mismatch !== undefined)
      return Result.succeed(invalid("key-mismatch", mismatch, entryPath));
  }
  const decodedReceipt = S.decodeUnknownResult(C.VerificationReceipt)(
    envelope.success.receipt,
    STRICT
  );
  if (Result.isFailure(decodedReceipt))
    return Result.succeed(
      invalid(
        "invalid-entry",
        `Invalid cached VerificationReceipt: ${decodedReceipt.failure.message}`,
        entryPath
      )
    );
  const bindErr = checkReceiptBindsKey(
    decodedKey.success,
    decodedReceipt.success
  );
  if (bindErr !== undefined)
    return Result.succeed(invalid("key-mismatch", bindErr, entryPath));
  const expectedHash = computeMerkleCacheEntryHash(
    decodedKey.success,
    decodedReceipt.success
  );
  if (envelope.success.entryHash !== expectedHash)
    return Result.succeed(
      invalid(
        "entry-hash-mismatch",
        `Cached entryHash ${envelope.success.entryHash} != expected ${expectedHash}`,
        entryPath
      )
    );
  const finalEntry = S.decodeUnknownResult(MerkleReceiptCacheEntry)(
    parsed.success,
    STRICT
  );
  if (Result.isFailure(finalEntry))
    return Result.succeed(
      invalid(
        "invalid-entry",
        `Invalid cache entry: ${finalEntry.failure.message}`,
        entryPath
      )
    );
  return Result.succeed({
    _tag: "Hit",
    entry: finalEntry.success,
    entryPath,
  });
};

export const verifyCachedReceipt = (
  input: LookupCachedReceiptInput
): Result.Result<MerkleCacheVerifyResult, MerkleCacheStoreError> => {
  const targetRes = resolveLookupTarget(input);
  if (Result.isFailure(targetRes)) return Result.fail(targetRes.failure);
  const [cacheKey] = targetRes.success;
  return Result.map(getCachedReceipt(input), (lookup) => {
    if (lookup._tag === "Hit")
      return {
        ok: true,
        status: "hit",
        cacheKey: lookup.entry.key.cacheKey,
        entryPath: lookup.entryPath,
        entry: lookup.entry,
        reason: null,
      };
    if (lookup._tag === "Miss")
      return {
        ok: false,
        status: "miss",
        cacheKey: lookup.cacheKey,
        entryPath: lookup.entryPath,
        entry: null,
        reason: "cache miss",
      };
    return {
      ok: false,
      status: "tampered",
      cacheKey,
      entryPath: lookup.entryPath,
      entry: null,
      reason: `${lookup.reason}: ${lookup.message}`,
    };
  });
};
