import { randomBytes } from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/contract";
import * as V from "@proofseam/verifier";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import { dual } from "effect/Function";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import type { AnalyzeReport } from "./analyze.ts";
import * as B from "./boundary-gate.ts";
import {
  decJson,
  errorMessage,
  fail as failObj,
  GATE_USAGE,
  type GateError,
  GateName,
  GateReport,
  isRec,
  ProofseamCliError,
  UNPINNED,
  VERIFY_USAGE,
  verifyModules,
} from "./cli-shared.ts";
import { statefulDrift } from "./stateful-drift.ts";

export const MERKLE_CACHE_ENTRY_SCHEMA_VERSION =
  "merkle-cache-entry/1" as const;
export const DEFAULT_MERKLE_CACHE_DIR = ".proofseam-cache/merkle";
export const CACHE_USAGE = `proofseam cache key [INPUT] [--input PATH] [--json]
proofseam cache put (--key PATH | --dag PATH) --receipt PATH [--cache-dir DIR] [--json]
proofseam cache get (--key PATH | --dag PATH | --cache-key DIGEST) [--cache-dir DIR] [--json]
proofseam cache verify (--key PATH | --dag PATH | --cache-key DIGEST) [--cache-dir DIR] [--json]
Default --cache-dir is ${DEFAULT_MERKLE_CACHE_DIR}.
Exit 0 on hit/ok, 1 on usage, IO, schema, or DAG error, 2 on cache miss or tampered entry.`;

const SHA256_HEX = /^sha256:([0-9a-f]{64})$/u;
const STRICT = { onExcessProperty: "error" } as const;
const encodeJson = S.encodeSync(S.fromJsonString(S.Json));
const decodeJsonUnknown = S.decodeUnknownResult(S.fromJsonString(S.Unknown));
const fail = (code: ProofseamCliError["code"], message: string) =>
  failObj({ code, message });
const causeMsg = (e: unknown) => (e instanceof Error ? e.message : String(e));
const lstat = (p: string) => fs.lstatSync(p, { throwIfNoEntry: false });
const closeFd = (fd: number) => {
  Result.try({ try: () => fs.closeSync(fd), catch: () => undefined });
};
const sf = (code: MerkleCacheStoreErrorCode, message: string) =>
  Result.fail(storeError(code, message));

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
  if (key.targetKind === "module")
    return receipt.moduleName === key.targetId
      ? undefined
      : `Receipt moduleName ${receipt.moduleName} does not match module targetId ${key.targetId}`;
  if (!Str.startsWith(`${receipt.moduleName}.`)(key.targetId))
    return `Theorem targetId ${key.targetId} does not belong to receipt module ${receipt.moduleName}`;
  return A.some(
    receipt.claims,
    (c) => c.name === key.targetId && c.status === "proven"
  )
    ? undefined
    : `Receipt lacks a proven claim for theorem targetId ${key.targetId}`;
};

export const MerkleReceiptCacheEntry = S.Struct({
  schemaVersion: S.Literal(MERKLE_CACHE_ENTRY_SCHEMA_VERSION),
  key: C.MerkleCacheKey,
  receipt: C.VerificationReceipt,
  entryHash: C.Sha256Digest,
}).check(
  S.makeFilter((e) =>
    e.entryHash !== computeMerkleCacheEntryHash(e.key, e.receipt)
      ? "entryHash mismatch"
      : checkReceiptBindsKey(e.key, e.receipt)
  )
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
  Hit: { entry: MerkleReceiptCacheEntry, entryPath: S.String },
  Miss: { cacheKey: C.Sha256Digest, entryPath: S.String },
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
  | { readonly cacheDir: string; readonly key: C.MerkleCacheKey }
  | { readonly cacheDir: string; readonly cacheKey: string };

export const CacheAction = S.Literals(["key", "put", "get", "verify"]);
export type CacheAction = typeof CacheAction.Type;
export const CacheReport = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("cache"),
  action: CacheAction,
  ok: S.Boolean,
  hit: S.NullOr(S.Boolean),
  status: S.Literals(["ok", "hit", "miss", "tampered"]),
  cacheDir: S.NullOr(S.String),
  entryPath: S.NullOr(S.String),
  key: S.NullOr(C.MerkleCacheKey),
  entry: S.NullOr(MerkleReceiptCacheEntry),
  reason: S.NullOr(S.String),
});
export type CacheReport = typeof CacheReport.Type;

export interface CliResult {
  readonly output: string;
  readonly exitCode: number;
  readonly check?: import("./cli-shared.ts").CheckReport | undefined;
  readonly analyze?: AnalyzeReport | undefined;
  readonly gate?: GateReport | undefined;
  readonly cache?: CacheReport | undefined;
}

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
  const hex = SHA256_HEX.exec(cacheKey)?.[1];
  const digest = S.decodeResult(C.Sha256Digest)(cacheKey);
  return hex === undefined || Result.isFailure(digest)
    ? sf(
        "unsafe-path",
        `Invalid cacheKey digest (expected sha256:<64 hex>): ${cacheKey}`
      )
    : Result.succeed([digest.success, hex]);
};

const validateCacheDirString = (
  cacheDir: string
): Result.Result<string, MerkleCacheStoreError> => {
  if (!S.is(C.WellFormedString)(cacheDir) || Str.includes("\0")(cacheDir))
    return sf("unsafe-path", `Invalid cache directory: ${cacheDir}`);
  if (A.some(Str.split(/[\\/]/u)(cacheDir), (seg) => seg === ".."))
    return sf(
      "unsafe-path",
      `Cache directory must not contain '..': ${cacheDir}`
    );
  if (path.isAbsolute(cacheDir)) return Result.succeed(path.resolve(cacheDir));
  const real = Result.try({
    try: () => fs.realpathSync("."),
    catch: () => path.resolve("."),
  });
  const base = Result.isSuccess(real) ? real.success : path.resolve(".");
  return Result.succeed(path.resolve(base, cacheDir));
};

const checkDirectoryAncestors = (resolvedDir: string): string | undefined => {
  const parsed = path.parse(resolvedDir);
  const parts = A.filter(
    Str.split(path.sep)(Str.slice(parsed.root.length)(resolvedDir)),
    (p) => p !== ""
  );
  let at = parsed.root;
  for (const part of parts) {
    at = path.join(at, part);
    const st = lstat(at);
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
        return path.dirname(entryPath) === resolvedDir &&
          path.basename(entryPath) === fileName
          ? Result.succeed(entryPath)
          : sf(
              "unsafe-path",
              `Cache entry escapes cache directory: ${cacheKey}`
            );
      })
    )
);

const checkKeyMatchesExpected = (
  actual: C.MerkleCacheKey,
  expected: C.MerkleCacheKey
): string | undefined => {
  const fields: ReadonlyArray<readonly [string, string, string]> = [
    ["cacheKey", actual.cacheKey, expected.cacheKey],
    ["closureHash", actual.closureHash, expected.closureHash],
    ["targetId", actual.targetId, expected.targetId],
    ["targetKind", actual.targetKind, expected.targetKind],
    ["toolchain", actual.pin.toolchain, expected.pin.toolchain],
    ["backend", actual.pin.backend, expected.pin.backend],
    ["kernelVersion", actual.pin.kernelVersion, expected.pin.kernelVersion],
  ];
  for (const [field, a, b] of fields)
    if (a !== b) return `${field} mismatch: stored ${a} != expected ${b}`;
  return undefined;
};

const encodeEntry = S.encodeSync(S.fromJsonString(MerkleReceiptCacheEntry));
const writeAllSync = (fd: number, buf: Buffer): void => {
  for (let offset = 0; offset < buf.length;)
    offset += fs.writeSync(fd, buf, offset, buf.length - offset);
};
const errnoCode = (cause: unknown): string | undefined =>
  typeof cause === "object" &&
  cause !== null &&
  "code" in cause &&
  typeof cause.code === "string"
    ? cause.code
    : undefined;

type ReadResult =
  | { readonly _tag: "Ok"; readonly text: string }
  | { readonly _tag: "Missing" }
  | { readonly _tag: "Unsafe"; readonly message: string };

const readNoFollow = (
  entryPath: string
): Result.Result<ReadResult, MerkleCacheStoreError> => {
  let fd: number | undefined;
  const raw = Result.try({
    try: () => {
      const opened = fs.openSync(
        entryPath,
        fs.constants.O_RDONLY | fs.constants.O_NOFOLLOW
      );
      fd = opened;
      if (!fs.fstatSync(opened).isFile())
        return {
          _tag: "Unsafe" as const,
          message: `Cache entry is not a regular file: ${entryPath}`,
        };
      return { _tag: "Ok" as const, text: fs.readFileSync(opened, "utf8") };
    },
    catch: (cause) => cause,
  });
  if (fd !== undefined) closeFd(fd);
  if (Result.isSuccess(raw)) return Result.succeed(raw.success);
  const code = errnoCode(raw.failure);
  if (code === "ENOENT") return Result.succeed({ _tag: "Missing" });
  if (code === "ELOOP" || code === "EISDIR")
    return Result.succeed({
      _tag: "Unsafe",
      message: `Cache entry ${code === "ELOOP" ? "must not be a symlink" : "is not a regular file"}: ${entryPath}`,
    });
  return sf(
    "io",
    `Failed to read cache entry ${entryPath}: ${causeMsg(raw.failure)}`
  );
};

const publishImmutable = (
  dir: string,
  targetPath: string,
  hex: string,
  content: string
): Result.Result<"created" | "exists", MerkleCacheStoreError> => {
  const tmpPath = path.join(
    dir,
    `.${hex}.${String(process.pid)}.${randomBytes(8).toString("hex")}.tmp`
  );
  let fd: number | undefined;
  const cleanup = () => {
    const current = fd;
    if (current !== undefined) closeFd(current);
    Result.try({
      try: () => fs.rmSync(tmpPath, { force: true }),
      catch: () => undefined,
    });
  };
  const written = Result.try({
    try: () => {
      const opened = fs.openSync(
        tmpPath,
        fs.constants.O_WRONLY | fs.constants.O_CREAT | fs.constants.O_EXCL,
        0o600
      );
      fd = opened;
      writeAllSync(opened, Buffer.from(content, "utf8"));
      fs.fsyncSync(opened);
      fs.closeSync(opened);
      fd = undefined;
    },
    catch: (cause) => cause,
  });
  if (Result.isFailure(written)) {
    cleanup();
    return sf(
      "io",
      `Failed to write cache entry ${targetPath}: ${causeMsg(written.failure)}`
    );
  }
  const linked = Result.try({
    try: () => {
      fs.linkSync(tmpPath, targetPath);
      return "created" as const;
    },
    catch: (cause) => cause,
  });
  cleanup();
  if (Result.isSuccess(linked)) return Result.succeed(linked.success);
  return errnoCode(linked.failure) === "EEXIST"
    ? Result.succeed("exists")
    : sf(
        "io",
        `Failed to publish cache entry ${targetPath}: ${causeMsg(linked.failure)}`
      );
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
    return sf(
      "conflict",
      `Immutable cache entry already exists for ${key.cacheKey} with different entryHash ${found.entry.entryHash} != ${entry.entryHash}`
    );
  if (found._tag === "Invalid")
    return sf(
      found.reason === "unsafe-path" ? "unsafe-path" : "conflict",
      `Refusing to overwrite invalid existing cache entry at ${entryPath}: ${found.reason}: ${found.message}`
    );
  return sf(
    "conflict",
    `Cache entry disappeared during immutable reconciliation: ${entryPath}`
  );
};

export const putCachedReceipt = (
  input: PutCachedReceiptInput
): Result.Result<PutCachedReceiptResult, MerkleCacheStoreError> => {
  const keyRes = decodeMerkleCacheKey(input.key);
  if (Result.isFailure(keyRes)) return Result.fail(keyRes.failure);
  const receiptRes = decodeVerificationReceipt(input.receipt);
  if (Result.isFailure(receiptRes)) return Result.fail(receiptRes.failure);
  const key = keyRes.success;
  const receipt = receiptRes.success;
  const bindErr = checkReceiptBindsKey(key, receipt);
  if (bindErr !== undefined) return sf("schema", bindErr);
  const decoded = S.decodeResult(MerkleReceiptCacheEntry)(
    {
      schemaVersion: MERKLE_CACHE_ENTRY_SCHEMA_VERSION,
      key,
      receipt,
      entryHash: computeMerkleCacheEntryHash(key, receipt),
    },
    STRICT
  );
  if (Result.isFailure(decoded))
    return sf("schema", `Invalid cache entry: ${decoded.failure.message}`);
  const entry = decoded.success;
  const pathRes = cacheEntryPath(input.cacheDir, key.cacheKey);
  if (Result.isFailure(pathRes)) return Result.fail(pathRes.failure);
  const hexRes = extractHex(key.cacheKey);
  if (Result.isFailure(hexRes)) return Result.fail(hexRes.failure);
  const entryPath = pathRes.success;
  const resolvedDir = path.dirname(entryPath);
  const before = checkDirectoryAncestors(resolvedDir);
  if (before !== undefined) return sf("unsafe-path", before);
  if (lstat(resolvedDir) === undefined) {
    const made = Result.try({
      try: () => fs.mkdirSync(resolvedDir, { recursive: true }),
      catch: (cause) => cause,
    });
    if (Result.isFailure(made))
      return sf(
        "io",
        `Failed to create cache directory ${resolvedDir}: ${causeMsg(made.failure)}`
      );
  }
  const after = checkDirectoryAncestors(resolvedDir);
  if (after !== undefined) return sf("unsafe-path", after);
  const dirStat = lstat(resolvedDir);
  if (
    dirStat === undefined ||
    dirStat.isSymbolicLink() ||
    !dirStat.isDirectory()
  )
    return sf(
      "unsafe-path",
      `Cache directory is unsafe after creation: ${resolvedDir}`
    );
  const existing = lstat(entryPath);
  if (existing !== undefined) {
    if (existing.isSymbolicLink())
      return sf(
        "unsafe-path",
        `Cache entry must not be a symlink: ${entryPath}`
      );
    if (!existing.isFile())
      return sf(
        "unsafe-path",
        `Cache entry is not a regular file: ${entryPath}`
      );
    return reconcileExisting(input.cacheDir, key, entry, entryPath);
  }
  const published = publishImmutable(
    resolvedDir,
    entryPath,
    hexRes.success[1],
    encodeEntry(entry)
  );
  if (Result.isFailure(published)) return Result.fail(published.failure);
  return published.success === "exists"
    ? reconcileExisting(input.cacheDir, key, entry, entryPath)
    : Result.succeed({ entry, entryPath, alreadyCached: false });
};

const invalid = (
  reason: MerkleCacheInvalidReason,
  message: string,
  entryPath: string
): MerkleCacheLookupResult => ({ _tag: "Invalid", reason, message, entryPath });

const resolveLookupTarget = (
  input: LookupCachedReceiptInput
): Result.Result<
  readonly [C.Sha256Digest, C.MerkleCacheKey | undefined, string],
  MerkleCacheStoreError
> => {
  if ("key" in input) {
    const keyRes = decodeMerkleCacheKey(input.key);
    if (Result.isFailure(keyRes)) return Result.fail(keyRes.failure);
    const pathRes = cacheEntryPath(input.cacheDir, keyRes.success.cacheKey);
    if (Result.isFailure(pathRes)) return Result.fail(pathRes.failure);
    return Result.succeed([
      keyRes.success.cacheKey,
      keyRes.success,
      pathRes.success,
    ]);
  }
  const hexRes = extractHex(input.cacheKey);
  if (Result.isFailure(hexRes)) return Result.fail(hexRes.failure);
  const pathRes = cacheEntryPath(input.cacheDir, input.cacheKey);
  if (Result.isFailure(pathRes)) return Result.fail(pathRes.failure);
  return Result.succeed([hexRes.success[0], undefined, pathRes.success]);
};

export const getCachedReceipt = (
  input: LookupCachedReceiptInput
): Result.Result<MerkleCacheLookupResult, MerkleCacheStoreError> => {
  const targetRes = resolveLookupTarget(input);
  if (Result.isFailure(targetRes)) return Result.fail(targetRes.failure);
  const [cacheKey, expectedKey, entryPath] = targetRes.success;
  const bad = (
    reason: MerkleCacheInvalidReason,
    message: string
  ): Result.Result<MerkleCacheLookupResult, MerkleCacheStoreError> =>
    Result.succeed(invalid(reason, message, entryPath));
  const miss = (): Result.Result<
    MerkleCacheLookupResult,
    MerkleCacheStoreError
  > => Result.succeed({ _tag: "Miss", cacheKey, entryPath });
  const resolvedDir = path.dirname(entryPath);
  const ancestorErr = checkDirectoryAncestors(resolvedDir);
  if (ancestorErr !== undefined) return bad("unsafe-path", ancestorErr);
  const dirStat = lstat(resolvedDir);
  if (dirStat === undefined) return miss();
  if (dirStat.isSymbolicLink())
    return bad(
      "unsafe-path",
      `Cache directory must not be a symlink: ${resolvedDir}`
    );
  if (!dirStat.isDirectory())
    return bad(
      "unsafe-path",
      `Cache directory is not a directory: ${resolvedDir}`
    );
  const fileStat = lstat(entryPath);
  if (fileStat === undefined) return miss();
  if (fileStat.isSymbolicLink())
    return bad(
      "unsafe-path",
      `Cache entry must not be a symlink: ${entryPath}`
    );
  if (!fileStat.isFile())
    return bad(
      "unsafe-path",
      `Cache entry is not a regular file: ${entryPath}`
    );
  const readRes = readNoFollow(entryPath);
  if (Result.isFailure(readRes)) return Result.fail(readRes.failure);
  if (readRes.success._tag === "Missing") return miss();
  if (readRes.success._tag === "Unsafe")
    return bad("unsafe-path", readRes.success.message);
  const parsed = decodeJsonUnknown(readRes.success.text);
  if (Result.isFailure(parsed))
    return bad(
      "corrupt-json",
      `Corrupted cache JSON: ${parsed.failure.message}`
    );
  const envelope = S.decodeUnknownResult(RawCacheEntryEnvelope)(
    parsed.success,
    STRICT
  );
  if (Result.isFailure(envelope))
    return bad(
      "invalid-entry",
      `Invalid cache entry envelope: ${envelope.failure.message}`
    );
  const keyRes = S.decodeUnknownResult(C.MerkleCacheKey)(
    envelope.success.key,
    STRICT
  );
  if (Result.isFailure(keyRes))
    return bad(
      "key-mismatch",
      `Invalid or mismatched cached key: ${keyRes.failure.message}`
    );
  if (keyRes.success.cacheKey !== cacheKey)
    return bad(
      "key-mismatch",
      `Cached cacheKey ${keyRes.success.cacheKey} does not match requested ${cacheKey}`
    );
  if (expectedKey !== undefined) {
    const mismatch = checkKeyMatchesExpected(keyRes.success, expectedKey);
    if (mismatch !== undefined) return bad("key-mismatch", mismatch);
  }
  const receiptRes = S.decodeUnknownResult(C.VerificationReceipt)(
    envelope.success.receipt,
    STRICT
  );
  if (Result.isFailure(receiptRes))
    return bad(
      "invalid-entry",
      `Invalid cached VerificationReceipt: ${receiptRes.failure.message}`
    );
  const bindErr = checkReceiptBindsKey(keyRes.success, receiptRes.success);
  if (bindErr !== undefined) return bad("key-mismatch", bindErr);
  const expectedHash = computeMerkleCacheEntryHash(
    keyRes.success,
    receiptRes.success
  );
  if (envelope.success.entryHash !== expectedHash)
    return bad(
      "entry-hash-mismatch",
      `Cached entryHash ${envelope.success.entryHash} != expected ${expectedHash}`
    );
  const finalEntry = S.decodeUnknownResult(MerkleReceiptCacheEntry)(
    parsed.success,
    STRICT
  );
  if (Result.isFailure(finalEntry))
    return bad(
      "invalid-entry",
      `Invalid cache entry: ${finalEntry.failure.message}`
    );
  return Result.succeed({ _tag: "Hit", entry: finalEntry.success, entryPath });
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

const encReceipts = S.encodeEffect(
  S.fromJsonString(S.Array(C.VerificationReceipt))
);
const encStatementInspect = S.encodeEffect(
  S.fromJsonString(V.StatementInspectReport)
);
const encGate = S.encodeEffect(S.fromJsonString(GateReport));
const encCache = S.encodeEffect(S.fromJsonString(CacheReport));
const decodeSandbox = S.decodeUnknownResult(V.SandboxMode);
const decodeGateName = S.decodeUnknownResult(GateName);

const cacheReport = (
  action: CacheAction,
  patch: Partial<CacheReport>
): CacheReport => ({
  tool: "proofseam",
  command: "cache",
  action,
  ok: false,
  hit: null,
  status: "ok",
  cacheDir: null,
  entryPath: null,
  key: null,
  entry: null,
  reason: null,
  ...patch,
});

const renderCache = (r: CacheReport): string => {
  if (r.action === "key")
    return `cache key: ${r.key?.cacheKey ?? ""} (closure ${r.key?.closureHash ?? ""})`;
  if (r.action === "put")
    return `cache put: ${r.key?.cacheKey ?? ""} -> ${r.entryPath ?? ""}`;
  if (r.status === "hit")
    return `cache ${r.action}: HIT ${r.key?.cacheKey ?? ""} (${r.entry?.receipt.moduleName ?? ""})`;
  if (r.status === "miss")
    return `cache ${r.action}: MISS (${r.reason ?? "cache miss"})`;
  return `cache ${r.action}: TAMPERED (${r.reason ?? "invalid cache entry"})`;
};

const finishCache = (
  report: CacheReport,
  json: boolean,
  exitCode: number
): E.Effect<CliResult, ProofseamCliError> =>
  json
    ? encCache(report).pipe(
        E.mapBoth({
          onFailure: (e) => fail("encode", String(e)),
          onSuccess: (output) => ({ output, exitCode, cache: report }),
        })
      )
    : E.succeed({ output: renderCache(report), exitCode, cache: report });

const mapStoreError = (
  err: MerkleCacheStoreError,
  unsafeAsUsage: boolean
): ProofseamCliError => {
  if (err.code === "unsafe-path")
    return fail(unsafeAsUsage ? "usage" : "io", err.message);
  return fail(err.code, err.message);
};

const readGateInput = E.fnUntraced(function* (input: string | undefined) {
  const label = input === undefined || input === "-" ? "stdin" : input;
  const unreadable = `Input unreadable: ${label}`;
  if (input === undefined || input === "-")
    return yield* E.result(
      E.try({ try: () => fs.readFileSync(0, "utf8"), catch: () => unreadable })
    );
  const file = path.resolve(input);
  const st = yield* E.result(
    E.try({ try: () => lstat(file), catch: () => unreadable })
  );
  if (Result.isFailure(st)) return Result.fail(st.failure);
  if (st.success === undefined || !st.success.isFile())
    return Result.fail(`Input is not a regular file: ${input}`);
  return yield* E.result(
    E.try({ try: () => fs.readFileSync(file, "utf8"), catch: () => unreadable })
  );
});

type GateVerdict =
  | C.AntiTheaterVerdict
  | C.TranscriptVerdict
  | C.QuorumVerdict
  | B.BoundaryGateVerdict;

const evaluateGate = (
  gate: GateName,
  input: unknown
): Result.Result<GateVerdict, string> => {
  if (gate === "anti-theater") {
    const d = C.decodeAntiTheaterReceipt(input);
    return Result.isFailure(d)
      ? Result.fail(d.failure.message)
      : Result.succeed(C.acceptAntiTheaterReceipt(d.success));
  }
  if (gate === "transcript") {
    const d = C.decodeWitnessTranscript(input);
    return Result.isFailure(d)
      ? Result.fail(d.failure.message)
      : Result.succeed(C.verifyWitnessTranscript(d.success));
  }
  if (gate === "boundary") {
    const d = S.decodeUnknownResult(B.BoundaryGateInput)(input, STRICT);
    return Result.isFailure(d)
      ? Result.fail(d.failure.message)
      : B.evaluateBoundaryGate(d.success);
  }
  const d = C.decodeKernelQuorumInput(input);
  return Result.isFailure(d)
    ? Result.fail(d.failure.message)
    : Result.succeed(C.evaluateKernelQuorum(d.success));
};

const gateReport = (
  gate: GateName,
  ok: boolean,
  verdict: unknown,
  error: GateError | null = null
): GateReport => ({
  tool: "proofseam",
  command: "gate",
  gate,
  ok,
  verdict,
  error,
});

const gateExitCode = (report: GateReport) => {
  if (report.gate === "stateful-drift" && S.is(C.GateVerdict)(report.verdict))
    return C.gateExitCode(report.verdict);
  if (report.ok) return 0;
  return report.error === null ? 2 : 1;
};

const finishGate = (report: GateReport) =>
  encGate(report).pipe(
    E.mapBoth({
      onFailure: (e) => fail("encode", String(e)),
      onSuccess: (output) => ({
        output,
        exitCode: gateExitCode(report),
        gate: report,
      }),
    })
  );

const readJsonInput = E.fnUntraced(function* (
  input: string | undefined,
  allowStdin: boolean
) {
  if (!allowStdin && (input === undefined || input === "-"))
    return yield* fail("usage", "Input file path is required");
  const raw = yield* readGateInput(input);
  if (Result.isFailure(raw)) return yield* fail("io", raw.failure);
  const parsed = decJson(raw.success);
  if (Result.isFailure(parsed))
    return yield* fail("schema", `Invalid JSON: ${parsed.failure.message}`);
  return parsed.success;
});

const readKeyFromDagFile = E.fnUntraced(function* (
  input: string | undefined,
  allowStdin: boolean
) {
  const raw = yield* readJsonInput(input, allowStdin);
  const decoded = decodeMerkleCacheKeyInput(raw);
  if (Result.isFailure(decoded))
    return yield* fail("schema", decoded.failure.message);
  const computed = computeKey(decoded.success);
  if (Result.isFailure(computed))
    return yield* fail("dag", formatMerkleDagError(computed.failure));
  return computed.success;
});

const readKeyFromKeyFile = E.fnUntraced(function* (filePath: string) {
  const json = yield* readJsonInput(filePath, false);
  if (
    isRec(json) &&
    json["tool"] === "proofseam" &&
    json["command"] === "cache" &&
    json["action"] === "key"
  ) {
    const report = S.decodeUnknownResult(CacheReport)(json, STRICT);
    if (Result.isFailure(report) || report.success.key === null)
      return yield* fail(
        "schema",
        `Invalid cache key report: ${Result.isFailure(report) ? report.failure.message : "missing key"}`
      );
    return report.success.key;
  }
  const decoded = decodeMerkleCacheKey(json);
  if (Result.isFailure(decoded))
    return yield* fail("schema", decoded.failure.message);
  return decoded.success;
});

const resolveCacheLookup = E.fnUntraced(function* (
  cacheDir: string,
  keyFlag: Option.Option<string>,
  dagFlag: Option.Option<string>,
  cacheKeyFlag: Option.Option<string>
) {
  const keyFile = Option.getOrUndefined(keyFlag);
  const dagFile = Option.getOrUndefined(dagFlag);
  const cacheKey = Option.getOrUndefined(cacheKeyFlag);
  if (
    (keyFile === undefined ? 0 : 1) +
      (dagFile === undefined ? 0 : 1) +
      (cacheKey === undefined ? 0 : 1) !==
    1
  )
    return yield* fail(
      "usage",
      `Specify exactly one of --key, --dag, or --cache-key\n${CACHE_USAGE}`
    );
  if (keyFile !== undefined) {
    const key = yield* readKeyFromKeyFile(keyFile);
    return {
      lookup: { cacheDir, key } satisfies LookupCachedReceiptInput,
      key,
    };
  }
  if (dagFile !== undefined) {
    const key = yield* readKeyFromDagFile(dagFile, false);
    return {
      lookup: { cacheDir, key } satisfies LookupCachedReceiptInput,
      key,
    };
  }
  return {
    lookup: {
      cacheDir,
      cacheKey: cacheKey ?? "",
    } satisfies LookupCachedReceiptInput,
    key: null,
  };
});

export const executeVerify = (cfg: {
  readonly moduleName: Option.Option<string>;
  readonly project: Option.Option<string>;
  readonly source: Option.Option<string>;
  readonly cwd: Option.Option<string>;
  readonly sandbox: Option.Option<string>;
  readonly specHash: Option.Option<string>;
  readonly show: boolean;
  readonly theorem: ReadonlyArray<string>;
  readonly json: boolean;
}) =>
  E.gen(function* () {
    const g = Option.getOrUndefined;
    const moduleName = g(cfg.moduleName);
    if (moduleName === undefined)
      return yield* fail(
        "usage",
        `verify needs exactly one MODULE\n${VERIFY_USAGE}`
      );
    const sandboxRaw = g(cfg.sandbox);
    const sandbox =
      sandboxRaw === undefined ? undefined : decodeSandbox(sandboxRaw);
    if (sandbox !== undefined && Result.isFailure(sandbox))
      return yield* fail("usage", `Invalid --sandbox: ${sandboxRaw ?? ""}`);
    if (!cfg.show && cfg.theorem.length > 0)
      return yield* fail("usage", "--theorem requires --show");
    const cwd = path.resolve(g(cfg.cwd) ?? ".");
    const project = g(cfg.project) ?? "lean";
    const sourcePath =
      g(cfg.source) ??
      path.join(project, `${Str.replaceAll(".", "/")(moduleName)}.lean`);
    const pinned = g(cfg.specHash);
    const vfail = (message: string): CliResult => ({
      output: `verify: ${message}`,
      exitCode: 2,
    });
    const config = {
      projectDir: path.resolve(cwd, project),
      workspaceDir: cwd,
      ...(sandbox === undefined ? {} : { sandboxMode: sandbox.success }),
    };
    if (cfg.show) {
      const theorems = yield* E.try({
        try: () => {
          const out: Array<string> = [];
          for (const raw of cfg.theorem)
            for (const part of Str.split(",")(raw)) {
              const name = Str.trim(part);
              if (name === "")
                throw fail("usage", "Empty theorem name in --theorem");
              out.push(name);
            }
          return out;
        },
        catch: (e) =>
          S.is(ProofseamCliError)(e) ? e : fail("usage", "Invalid --theorem"),
      });
      const exit = yield* E.exit(
        V.inspectStatements({
          config: { ...config, zeroCache: true },
          request: {
            moduleName,
            sourcePath,
            ...(theorems.length === 0 ? {} : { theorems }),
            ...(pinned === undefined ? {} : { specHash: pinned }),
          },
        })
      );
      if (Exit.isFailure(exit)) return vfail(errorMessage(exit.cause));
      const output = cfg.json
        ? yield* encStatementInspect(exit.value).pipe(
            E.mapError((e) => fail("encode", String(e)))
          )
        : V.formatStatementInspectReport(exit.value);
      return { output, exitCode: 0 } satisfies CliResult;
    }
    const specPin =
      pinned === undefined
        ? Result.succeed(UNPINNED)
        : S.decodeResult(C.Sha256Digest)(pinned);
    if (Result.isFailure(specPin))
      return vfail(`${moduleName} invalid spec hash pin: ${pinned ?? ""}`);
    const exit = yield* E.exit(
      verifyModules({
        config,
        requests: [{ moduleName, specHash: specPin.success, sourcePath }],
      })
    );
    if (Exit.isFailure(exit)) return vfail(errorMessage(exit.cause));
    const receipt = exit.value[0];
    if (receipt === undefined)
      return yield* fail("encode", "verifier returned no receipt");
    if (pinned !== undefined && pinned !== receipt.specHash)
      return vfail(
        `${moduleName} spec hash ${receipt.specHash} != pinned ${pinned}`
      );
    const output = cfg.json
      ? yield* encReceipts(exit.value).pipe(
          E.mapError((e) => fail("encode", String(e)))
        )
      : `verify: ${moduleName} kernel-checked ${String(receipt.theoremCount)} theorems | spec ${receipt.specHash} | ${receipt.toolchain}`;
    return { output, exitCode: 0 } satisfies CliResult;
  });

export const executeGate = (cfg: {
  readonly name: Option.Option<string>;
  readonly inputArg: Option.Option<string>;
  readonly inputFlag: Option.Option<string>;
  readonly json: boolean;
}) =>
  E.gen(function* () {
    const g = Option.getOrUndefined;
    const decodedName = decodeGateName(g(cfg.name));
    if (Result.isFailure(decodedName))
      return yield* fail(
        "usage",
        `gate needs a gate name and input\n${GATE_USAGE}`
      );
    const name = decodedName.success;
    const inputFlag = g(cfg.inputFlag);
    const inputPos = g(cfg.inputArg);
    if (inputFlag !== undefined && inputPos !== undefined)
      return yield* fail("usage", "Use either INPUT or --input, not both");
    const raw = yield* readGateInput(inputFlag ?? inputPos);
    const gateFail = (error: GateError) =>
      finishGate(gateReport(name, false, null, error));
    if (Result.isFailure(raw))
      return yield* gateFail({ code: "io", message: raw.failure });
    const json = decJson(raw.success);
    if (Result.isFailure(json))
      return yield* gateFail({
        code: "schema",
        message: `Invalid JSON: ${json.failure.message}`,
      });
    if (name === "stateful-drift") {
      const verdict = yield* statefulDrift(json.success);
      return yield* finishGate(
        gateReport(name, verdict.verdict === "PASS_SEALED", verdict)
      );
    }
    const evaluated = evaluateGate(name, json.success);
    if (Result.isFailure(evaluated))
      return yield* gateFail({ code: "schema", message: evaluated.failure });
    return yield* finishGate(
      gateReport(name, evaluated.success.accepted, evaluated.success)
    );
  });

export const executeCache = (cfg: {
  readonly action: Option.Option<string>;
  readonly inputArg: Option.Option<string>;
  readonly inputFlag: Option.Option<string>;
  readonly key: Option.Option<string>;
  readonly dag: Option.Option<string>;
  readonly cacheKey: Option.Option<string>;
  readonly receipt: Option.Option<string>;
  readonly cacheDir: Option.Option<string>;
  readonly json: boolean;
}) =>
  E.gen(function* () {
    const g = Option.getOrUndefined;
    const decodedAction = S.decodeUnknownResult(CacheAction)(g(cfg.action));
    const usage = (message: string) => fail("usage", message);
    if (Result.isFailure(decodedAction))
      return yield* usage(
        `cache needs a subcommand (key|put|get|verify)\n${CACHE_USAGE}`
      );
    const action = decodedAction.success;
    const inputFlag = g(cfg.inputFlag);
    const inputPos = g(cfg.inputArg);
    const keyFile = g(cfg.key);
    const dagFile = g(cfg.dag);
    const cacheKey = g(cfg.cacheKey);
    const receiptFile = g(cfg.receipt);
    const cacheDirFlag = g(cfg.cacheDir);
    const finish = (
      a: CacheAction,
      patch: Partial<CacheReport>,
      code: number
    ) => finishCache(cacheReport(a, patch), cfg.json, code);
    if (action === "key") {
      if (
        keyFile !== undefined ||
        dagFile !== undefined ||
        cacheKey !== undefined ||
        receiptFile !== undefined ||
        cacheDirFlag !== undefined
      )
        return yield* usage(`Unexpected flag for cache key\n${CACHE_USAGE}`);
      if (inputFlag !== undefined && inputPos !== undefined)
        return yield* usage("Use either INPUT or --input, not both");
      const key = yield* readKeyFromDagFile(inputFlag ?? inputPos, true);
      return yield* finish("key", { ok: true, key }, 0);
    }
    if (inputPos !== undefined || inputFlag !== undefined)
      return yield* usage(
        `Unexpected input argument for cache ${action}\n${CACHE_USAGE}`
      );
    const cacheDir = cacheDirFlag ?? DEFAULT_MERKLE_CACHE_DIR;
    if (action === "put") {
      if (cacheKey !== undefined)
        return yield* usage(
          `cache put does not accept --cache-key\n${CACHE_USAGE}`
        );
      if ((keyFile === undefined) === (dagFile === undefined))
        return yield* usage(
          `cache put needs exactly one of --key or --dag\n${CACHE_USAGE}`
        );
      if (receiptFile === undefined)
        return yield* usage(`cache put needs --receipt PATH\n${CACHE_USAGE}`);
      const key =
        keyFile !== undefined
          ? yield* readKeyFromKeyFile(keyFile)
          : yield* readKeyFromDagFile(dagFile, false);
      const receiptRaw = yield* readJsonInput(receiptFile, false);
      const receiptDec = decodeVerificationReceipt(receiptRaw);
      if (Result.isFailure(receiptDec))
        return yield* fail("schema", receiptDec.failure.message);
      const stored = putCachedReceipt({
        cacheDir,
        key,
        receipt: receiptDec.success,
      });
      if (Result.isFailure(stored))
        return yield* mapStoreError(stored.failure, false);
      return yield* finish(
        "put",
        {
          ok: true,
          cacheDir,
          entryPath: stored.success.entryPath,
          key: stored.success.entry.key,
          entry: stored.success.entry,
        },
        0
      );
    }
    if (receiptFile !== undefined)
      return yield* usage(
        `cache ${action} does not accept --receipt\n${CACHE_USAGE}`
      );
    const { lookup, key } = yield* resolveCacheLookup(
      cacheDir,
      cfg.key,
      cfg.dag,
      cfg.cacheKey
    );
    if (action === "get") {
      const res = getCachedReceipt(lookup);
      if (Result.isFailure(res)) return yield* mapStoreError(res.failure, true);
      const found = res.success;
      if (found._tag === "Invalid")
        return yield* finish(
          "get",
          {
            status: "tampered",
            cacheDir,
            entryPath: found.entryPath,
            key,
            reason: `${found.reason}: ${found.message}`,
          },
          2
        );
      const hit = found._tag === "Hit";
      return yield* finish(
        "get",
        {
          ok: hit,
          hit,
          status: hit ? "hit" : "miss",
          cacheDir,
          entryPath: found.entryPath,
          key: hit ? found.entry.key : key,
          entry: hit ? found.entry : null,
          reason: hit ? null : "cache miss",
        },
        hit ? 0 : 2
      );
    }
    const res = verifyCachedReceipt(lookup);
    if (Result.isFailure(res)) return yield* mapStoreError(res.failure, true);
    const verified = res.success;
    return yield* finish(
      "verify",
      {
        ok: verified.ok,
        hit: verified.status === "hit",
        status: verified.status,
        cacheDir,
        entryPath: verified.entryPath,
        key: verified.entry?.key ?? key,
        entry: verified.entry,
        reason: verified.reason,
      },
      verified.ok ? 0 : 2
    );
  });
