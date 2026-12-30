import {
  chmodSync,
  closeSync,
  constants,
  copyFileSync,
  fstatSync,
  fsyncSync,
  lstatSync,
  mkdirSync,
  openSync,
  readdirSync,
  readFileSync,
  realpathSync,
  renameSync,
  rmSync,
  statSync,
  writeSync,
} from "node:fs";
import * as path from "node:path";

import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { isConfinedPath } from "./contract/source-glob.ts";
import { Sha256Digest, sha256Digest } from "./contract/text.ts";
import { decodeStrictUtf8 } from "./strict-utf8.ts";

export const BUILD_STORE_ENTRY_SCHEMA_VERSION = "proofseam-build-store/1";

export const BuildArtifactKind = S.Literals(["olean", "wasm"]);
export type BuildArtifactKind = typeof BuildArtifactKind.Type;

export const BuildStoreEntryMeta = S.Struct({
  schemaVersion: S.Literal(BUILD_STORE_ENTRY_SCHEMA_VERSION),
  key: Sha256Digest,
  kind: BuildArtifactKind,
  artifactFile: S.NonEmptyString,
  digest: Sha256Digest,
  sizeBytes: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  createdAtSeq: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  lastUsedAtSeq: S.Int.check(S.isGreaterThanOrEqualTo(0)),
});
export type BuildStoreEntryMeta = typeof BuildStoreEntryMeta.Type;

export type CopyMode = "cow" | "copy";

export type StoreMissIssue =
  | "missing"
  | "invalid-key"
  | "path-escape"
  | "partial-entry"
  | "damaged-entry"
  | "foreign-entry"
  | "io-error";

export interface StoreEntryInfo {
  readonly key: Sha256Digest;
  readonly kind: BuildArtifactKind;
  readonly digest: Sha256Digest;
  readonly sizeBytes: number;
  readonly createdAtSeq: number;
  readonly lastUsedAtSeq: number;
}

export interface StoreStat {
  readonly kind: "file" | "dir" | "symlink" | "other";
  readonly size: number;
  readonly mode: number;
  readonly nlink: number;
  readonly ino?: number;
}

export interface StoreFs {
  readonly mkdirp: (relPath: string) => void;
  readonly readdir: (relPath: string) => ReadonlyArray<string>;
  readonly lstat: (relPath: string) => StoreStat | undefined;
  readonly realpath: (relPath: string) => string;
  readonly readFile: (relPath: string) => Uint8Array;
  readonly writeFileAtomic: (
    relPath: string,
    bytes: Uint8Array,
    mode: number
  ) => void;
  readonly copyArtifact: (
    srcAbsOrRel: string,
    dstRel: string,
    options: { readonly allowCow: boolean; readonly srcIsExternal: boolean }
  ) => CopyMode;
  readonly chmod: (relPath: string, mode: number) => void;
  readonly rename: (fromRel: string, toRel: string) => void;
  readonly rmrf: (relPath: string) => void;
  readonly fsyncDir: (relPath: string) => void;
  readonly nextId: () => string;
}

export type PutArtifactResult =
  | {
      readonly status: "stored" | "already-present";
      readonly entry: StoreEntryInfo;
      readonly copyMode: CopyMode;
      readonly evictedKeys: ReadonlyArray<Sha256Digest>;
    }
  | {
      readonly status: "refused";
      readonly reason:
        | "invalid-key"
        | "path-escape"
        | "symlink-refused"
        | "not-a-file"
        | "conflict"
        | "damaged-existing"
        | "store-full"
        | "disk-full"
        | "io-error";
      readonly message: string;
    };

export interface StoreLease {
  readonly key: Sha256Digest;
  readonly leaseId: string;
}

export type ReadArtifactResult =
  | {
      readonly status: "hit";
      readonly entry: StoreEntryInfo;
      readonly bytes: Uint8Array;
      readonly copyMode?: CopyMode;
      readonly lease?: StoreLease;
    }
  | {
      readonly status: "miss";
      readonly issue: StoreMissIssue;
      readonly message: string;
    };

export interface EvictionPlan {
  readonly remove: ReadonlyArray<Sha256Digest>;
  readonly kept: ReadonlyArray<Sha256Digest>;
  readonly remainingBytes: number;
  readonly fits: boolean;
}

export interface EvictResult {
  readonly evictedKeys: ReadonlyArray<Sha256Digest>;
  readonly remainingBytes: number;
  readonly fits: boolean;
}

const KEY_HEX_RE = /^sha256:([0-9a-f]{64})$/;
const LEASE_ID_RE = /^[A-Za-z0-9_-]{1,128}$/;
const ENTRY_SHARD_RE = /^[0-9a-f]{2}$/;
const ENTRY_HEX_RE = /^[0-9a-f]{64}$/;
const ENTRIES_DIR = "entries";
const STAGING_DIR = "staging";
const LEASES_DIR = "leases";
const META_FILE = "meta.json";
const READ_ONLY_MODE = 0o444;
const WRITABLE_COPY_MODE = 0o644;
const DIR_MODE = 0o700;

const isRecord = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null && !Arr.isArray(value);

const errorCode = (error: unknown): string | undefined => {
  if (!isRecord(error)) return undefined;
  const code = error["code"];
  return typeof code === "string" ? code : undefined;
};

const errorMessage = (error: unknown): string =>
  error instanceof Error ? error.message : String(error);

export const isCowUnsupportedCode = (code: string | undefined): boolean =>
  code === "ENOTSUP" ||
  code === "EOPNOTSUPP" ||
  code === "EXDEV" ||
  code === "EINVAL" ||
  code === "ENOSYS";

const isAlreadyExistsCode = (code: string | undefined): boolean =>
  code === "EEXIST" || code === "ENOTEMPTY";

export const isDiskFullCode = (code: string | undefined): boolean =>
  code === "ENOSPC" || code === "EDQUOT";

export const validateStoreKey = (
  key: string
): Result.Result<
  { readonly key: Sha256Digest; readonly hex: string },
  string
> => {
  const match = KEY_HEX_RE.exec(key);
  if (match === null || match[1] === undefined) {
    return Result.fail(
      `Invalid build store key (expected sha256:<64 lowercase hex>): ${key}`
    );
  }
  return Result.succeed({ key: key, hex: match[1] });
};

export const artifactFileName = (kind: BuildArtifactKind): string =>
  `artifact.${kind}`;

export const entryRelativeDir = (
  key: Sha256Digest
): Result.Result<string, string> => {
  const parsed = validateStoreKey(key);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
  const hex = parsed.success.hex;
  return Result.succeed(`${ENTRIES_DIR}/${Str.slice(0, 2)(hex)}/${hex}`);
};

export const isValidLeaseId = (leaseId: string): boolean =>
  LEASE_ID_RE.test(leaseId);

export const isRelConfined = (relPath: string): boolean => {
  if (relPath === "") return true;
  if (!isConfinedPath(relPath)) return false;
  const parts = Str.split("/")(relPath);
  return Arr.every(
    parts,
    (part) => part !== "" && part !== "." && part !== ".."
  );
};

export const resolveConfinedStorePath = (input: {
  readonly storeRoot: string;
  readonly relPath: string;
}): Result.Result<string, string> => {
  if (!isRelConfined(input.relPath)) {
    return Result.fail(`Store path escapes root: ${input.relPath}`);
  }
  const rootResolved = path.resolve(input.storeRoot);
  const full =
    input.relPath === ""
      ? rootResolved
      : path.join(rootResolved, input.relPath);
  const prefix = Str.endsWith(path.sep)(rootResolved)
    ? rootResolved
    : `${rootResolved}${path.sep}`;
  if (full !== rootResolved && !Str.startsWith(prefix)(full)) {
    return Result.fail(`Store path escapes root: ${input.relPath}`);
  }
  return Result.succeed(full);
};

const isPathInsideRealRoot = (
  realRoot: string,
  candidateReal: string
): boolean => {
  const prefix = Str.endsWith(path.sep)(realRoot)
    ? realRoot
    : `${realRoot}${path.sep}`;
  return candidateReal === realRoot || Str.startsWith(prefix)(candidateReal);
};

const decodeMetaJson = (text: string) =>
  S.decodeResult(S.fromJsonString(BuildStoreEntryMeta))(text, {
    onExcessProperty: "error",
  });
const encodeMetaJson = S.encodeSync(S.fromJsonString(BuildStoreEntryMeta));

export const validateEntryMetaBytes = (input: {
  readonly bytes: Uint8Array;
  readonly expectedKey: Sha256Digest;
  readonly expectedKind: BuildArtifactKind;
}): Result.Result<
  BuildStoreEntryMeta,
  { readonly issue: StoreMissIssue; readonly message: string }
> => {
  const textRes = Result.try({
    try: () => decodeStrictUtf8(input.bytes),
    catch: () => "metadata is not valid UTF-8",
  });
  if (Result.isFailure(textRes)) {
    return Result.fail({ issue: "damaged-entry", message: textRes.failure });
  }
  const decoded = decodeMetaJson(textRes.success);
  if (Result.isFailure(decoded)) {
    return Result.fail({
      issue: "damaged-entry",
      message: "metadata schema validation failed",
    });
  }
  const meta = decoded.success;
  if (meta.key !== input.expectedKey) {
    return Result.fail({
      issue: "foreign-entry",
      message: `entry key mismatch: expected ${input.expectedKey}, got ${meta.key}`,
    });
  }
  if (meta.kind !== input.expectedKind) {
    return Result.fail({
      issue: "foreign-entry",
      message: `entry kind mismatch: expected ${input.expectedKind}, got ${meta.kind}`,
    });
  }
  const expectedFile = artifactFileName(input.expectedKind);
  if (
    meta.artifactFile !== expectedFile ||
    !isRelConfined(meta.artifactFile) ||
    Str.includes("/")(meta.artifactFile)
  ) {
    return Result.fail({
      issue: "foreign-entry",
      message: `entry artifactFile mismatch: expected ${expectedFile}, got ${meta.artifactFile}`,
    });
  }
  return Result.succeed(meta);
};

const toEntryInfo = (meta: BuildStoreEntryMeta): StoreEntryInfo => ({
  key: meta.key,
  kind: meta.kind,
  digest: meta.digest,
  sizeBytes: meta.sizeBytes,
  createdAtSeq: meta.createdAtSeq,
  lastUsedAtSeq: meta.lastUsedAtSeq,
});

const isReadOnlyMode = (mode: number): boolean => (mode & 0o222) === 0;

const inspectEntry = (input: {
  readonly fs: StoreFs;
  readonly key: Sha256Digest;
  readonly kind: BuildArtifactKind;
}):
  | {
      readonly ok: true;
      readonly meta: BuildStoreEntryMeta;
      readonly dirRel: string;
      readonly artifactRel: string;
      readonly bytes: Uint8Array;
    }
  | {
      readonly ok: false;
      readonly issue: StoreMissIssue;
      readonly message: string;
    } => {
  const dirRes = entryRelativeDir(input.key);
  if (Result.isFailure(dirRes)) {
    return { ok: false, issue: "invalid-key", message: dirRes.failure };
  }
  const dirRel = dirRes.success;
  const dirStatRes = Result.try({
    try: () => input.fs.lstat(dirRel),
    catch: (error) => errorMessage(error),
  });
  if (Result.isFailure(dirStatRes)) {
    return { ok: false, issue: "io-error", message: dirStatRes.failure };
  }
  const dirStat = dirStatRes.success;
  if (dirStat === undefined) {
    return {
      ok: false,
      issue: "missing",
      message: `No cached entry for ${input.key}`,
    };
  }
  if (dirStat.kind === "symlink") {
    return {
      ok: false,
      issue: "path-escape",
      message: `Entry directory is a symlink: ${dirRel}`,
    };
  }
  if (dirStat.kind !== "dir") {
    return {
      ok: false,
      issue: "foreign-entry",
      message: `Entry path is not a directory: ${dirRel}`,
    };
  }

  const realCheck = Result.try({
    try: () => {
      const rootReal = input.fs.realpath("");
      const dirReal = input.fs.realpath(dirRel);
      return isPathInsideRealRoot(rootReal, dirReal);
    },
    catch: (error) => errorMessage(error),
  });
  if (Result.isFailure(realCheck)) {
    return { ok: false, issue: "io-error", message: realCheck.failure };
  }
  if (!realCheck.success) {
    return {
      ok: false,
      issue: "path-escape",
      message: `Entry directory resolves outside store root: ${dirRel}`,
    };
  }

  const listRes = Result.try({
    try: () => input.fs.readdir(dirRel),
    catch: (error) => errorMessage(error),
  });
  if (Result.isFailure(listRes)) {
    return { ok: false, issue: "io-error", message: listRes.failure };
  }
  const expectedArtifact = artifactFileName(input.kind);
  const expectedNames = new Set([META_FILE, expectedArtifact]);
  const names = listRes.success;
  for (const name of names) {
    if (!expectedNames.has(name)) {
      return {
        ok: false,
        issue: "foreign-entry",
        message: `Unexpected file in cache entry ${input.key}: ${name}`,
      };
    }
  }
  const metaRel = `${dirRel}/${META_FILE}`;
  const artifactRel = `${dirRel}/${expectedArtifact}`;
  if (
    !Arr.contains(names, META_FILE) ||
    !Arr.contains(names, expectedArtifact)
  ) {
    return {
      ok: false,
      issue: "partial-entry",
      message: `Incomplete cache entry for ${input.key}`,
    };
  }

  const metaStatRes = Result.try({
    try: () => input.fs.lstat(metaRel),
    catch: (error) => errorMessage(error),
  });
  const artStatRes = Result.try({
    try: () => input.fs.lstat(artifactRel),
    catch: (error) => errorMessage(error),
  });
  if (Result.isFailure(metaStatRes) || Result.isFailure(artStatRes)) {
    return {
      ok: false,
      issue: "io-error",
      message: `Failed to stat entry files for ${input.key}`,
    };
  }
  const metaStat = metaStatRes.success;
  const artStat = artStatRes.success;
  if (metaStat === undefined || artStat === undefined) {
    return {
      ok: false,
      issue: "partial-entry",
      message: `Entry files missing for ${input.key}`,
    };
  }
  if (metaStat.kind === "symlink" || artStat.kind === "symlink") {
    return {
      ok: false,
      issue: "path-escape",
      message: `Cache entry file must not be a symlink: ${input.key}`,
    };
  }
  if (metaStat.kind !== "file" || artStat.kind !== "file") {
    return {
      ok: false,
      issue: "foreign-entry",
      message: `Cache entry contains a non-regular file: ${input.key}`,
    };
  }
  if (metaStat.nlink !== 1 || artStat.nlink !== 1) {
    return {
      ok: false,
      issue: "damaged-entry",
      message: `Cache entry file has hard links (nlink != 1): ${input.key}`,
    };
  }
  if (!isReadOnlyMode(metaStat.mode) || !isReadOnlyMode(artStat.mode)) {
    return {
      ok: false,
      issue: "damaged-entry",
      message: `Cache entry file is writable (must be read-only): ${input.key}`,
    };
  }

  const metaBytesRes = Result.try({
    try: () => input.fs.readFile(metaRel),
    catch: (error) => errorMessage(error),
  });
  if (Result.isFailure(metaBytesRes)) {
    return { ok: false, issue: "io-error", message: metaBytesRes.failure };
  }
  const metaValid = validateEntryMetaBytes({
    bytes: metaBytesRes.success,
    expectedKey: input.key,
    expectedKind: input.kind,
  });
  if (Result.isFailure(metaValid)) {
    return {
      ok: false,
      issue: metaValid.failure.issue,
      message: metaValid.failure.message,
    };
  }
  const meta = metaValid.success;

  const artBytesRes = Result.try({
    try: () => input.fs.readFile(artifactRel),
    catch: (error) => errorMessage(error),
  });
  if (Result.isFailure(artBytesRes)) {
    return { ok: false, issue: "io-error", message: artBytesRes.failure };
  }
  const bytes = artBytesRes.success;
  if (bytes.byteLength !== meta.sizeBytes || artStat.size !== meta.sizeBytes) {
    return {
      ok: false,
      issue: "damaged-entry",
      message: `Artifact size mismatch for ${input.key}: expected ${String(meta.sizeBytes)}, got ${String(bytes.byteLength)}`,
    };
  }
  const actualDigest = sha256Digest(bytes);
  if (actualDigest !== meta.digest) {
    return {
      ok: false,
      issue: "damaged-entry",
      message: `Artifact digest mismatch for ${input.key}: expected ${meta.digest}, got ${actualDigest}`,
    };
  }

  return { ok: true, meta, dirRel, artifactRel, bytes };
};

const listLeasedKeys = (fs: StoreFs): ReadonlySet<Sha256Digest> => {
  const active = new Set<Sha256Digest>();
  const dirStat = Result.try(() => fs.lstat(LEASES_DIR));
  if (Result.isFailure(dirStat) || dirStat.success?.kind !== "dir") {
    return active;
  }
  const shards = Result.try(() => fs.readdir(LEASES_DIR));
  if (Result.isFailure(shards)) return active;
  for (const hex of shards.success) {
    if (!ENTRY_HEX_RE.test(hex)) continue;
    const leaseFiles = Result.try(() => fs.readdir(`${LEASES_DIR}/${hex}`));
    if (Result.isFailure(leaseFiles)) continue;
    if (leaseFiles.success.length > 0) {
      active.add(`sha256:${hex}`);
    }
  }
  return active;
};

const listStoredEntriesForEviction = (
  fs: StoreFs
): ReadonlyArray<StoreEntryInfo> => {
  const entries: Array<StoreEntryInfo> = [];
  const rootStat = Result.try(() => fs.lstat(ENTRIES_DIR));
  if (Result.isFailure(rootStat) || rootStat.success?.kind !== "dir") {
    return entries;
  }
  const shards = Result.try(() => fs.readdir(ENTRIES_DIR));
  if (Result.isFailure(shards)) return entries;
  for (const shard of shards.success) {
    if (!ENTRY_SHARD_RE.test(shard)) continue;
    const shardRel = `${ENTRIES_DIR}/${shard}`;
    const shardStat = Result.try(() => fs.lstat(shardRel));
    if (Result.isFailure(shardStat) || shardStat.success?.kind !== "dir") {
      continue;
    }
    const hexes = Result.try(() => fs.readdir(shardRel));
    if (Result.isFailure(hexes)) continue;
    for (const hex of hexes.success) {
      if (!ENTRY_HEX_RE.test(hex)) continue;
      if (!Str.startsWith(shard)(hex)) continue;
      const key = `sha256:${hex}`;
      const dirRel = `${shardRel}/${hex}`;
      const metaBytes = Result.try(() => fs.readFile(`${dirRel}/${META_FILE}`));
      if (Result.isSuccess(metaBytes)) {
        const text = Result.try(() => decodeStrictUtf8(metaBytes.success));
        if (Result.isSuccess(text)) {
          const decoded = decodeMetaJson(text.success);
          if (Result.isSuccess(decoded) && decoded.success.key === key) {
            entries.push(toEntryInfo(decoded.success));
            continue;
          }
        }
      }
      const names = Result.try(() => fs.readdir(dirRel));
      let sizeBytes = 0;
      if (Result.isSuccess(names)) {
        for (const name of names.success) {
          const st = Result.try(() => fs.lstat(`${dirRel}/${name}`));
          if (Result.isSuccess(st) && st.success !== undefined) {
            sizeBytes += st.success.size;
          }
        }
      }
      entries.push({
        key,
        kind: "wasm",
        digest: key,
        sizeBytes,
        createdAtSeq: 0,
        lastUsedAtSeq: 0,
      });
    }
  }
  return entries;
};

const entryEvictionOrder: Order.Order<StoreEntryInfo> = Order.make((a, b) => {
  if (a.lastUsedAtSeq !== b.lastUsedAtSeq) {
    return a.lastUsedAtSeq < b.lastUsedAtSeq ? -1 : 1;
  }
  if (a.createdAtSeq !== b.createdAtSeq) {
    return a.createdAtSeq < b.createdAtSeq ? -1 : 1;
  }
  return Order.String(a.key, b.key);
});

export const planEviction = (input: {
  readonly entries: ReadonlyArray<StoreEntryInfo>;
  readonly maxBytes: number;
  readonly inUseKeys: ReadonlySet<Sha256Digest>;
  readonly incomingBytes?: number;
}): EvictionPlan => {
  const incoming = input.incomingBytes ?? 0;
  let total = incoming;
  for (const entry of input.entries) total += entry.sizeBytes;
  if (total <= input.maxBytes) {
    return {
      remove: [],
      kept: Arr.map(input.entries, (e) => e.key),
      remainingBytes: total,
      fits: true,
    };
  }
  const sorted = Arr.sort(input.entries, entryEvictionOrder);
  const remove: Array<Sha256Digest> = [];
  const kept: Array<Sha256Digest> = [];
  let remaining = total;
  for (const entry of sorted) {
    if (remaining > input.maxBytes && !input.inUseKeys.has(entry.key)) {
      remove.push(entry.key);
      remaining -= entry.sizeBytes;
    } else {
      kept.push(entry.key);
    }
  }
  return {
    remove,
    kept,
    remainingBytes: remaining,
    fits: remaining <= input.maxBytes,
  };
};

export const evictBuildStore = (input: {
  readonly fs: StoreFs;
  readonly maxBytes: number;
  readonly inUseKeys?: ReadonlySet<Sha256Digest>;
  readonly incomingBytes?: number;
}): EvictResult => {
  const entries = listStoredEntriesForEviction(input.fs);
  const leased = listLeasedKeys(input.fs);
  const protectedKeys = new Set<Sha256Digest>(leased);
  if (input.inUseKeys !== undefined) {
    for (const key of input.inUseKeys) protectedKeys.add(key);
  }
  const plan = planEviction({
    entries,
    maxBytes: input.maxBytes,
    inUseKeys: protectedKeys,
    ...(input.incomingBytes === undefined
      ? {}
      : { incomingBytes: input.incomingBytes }),
  });
  const evictedKeys: Array<Sha256Digest> = [];
  for (const key of plan.remove) {
    const dirRes = entryRelativeDir(key);
    if (Result.isFailure(dirRes)) continue;
    const removed = Result.try(() => input.fs.rmrf(dirRes.success));
    if (Result.isSuccess(removed)) evictedKeys.push(key);
  }
  return {
    evictedKeys,
    remainingBytes: plan.remainingBytes,
    fits: plan.fits,
  };
};

export const acquireBuildLease = (input: {
  readonly fs: StoreFs;
  readonly key: Sha256Digest;
}): Result.Result<StoreLease, string> => {
  const parsed = validateStoreKey(input.key);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
  const leaseId = input.fs.nextId();
  if (!isValidLeaseId(leaseId)) {
    return Result.fail(`Invalid lease id generated: ${leaseId}`);
  }
  const leaseDir = `${LEASES_DIR}/${parsed.success.hex}`;
  const res = Result.try({
    try: () => {
      input.fs.mkdirp(leaseDir);
      input.fs.writeFileAtomic(
        `${leaseDir}/${leaseId}`,
        new TextEncoder().encode(input.key),
        READ_ONLY_MODE
      );
      input.fs.fsyncDir(leaseDir);
    },
    catch: (error) => errorMessage(error),
  });
  if (Result.isFailure(res)) return Result.fail(res.failure);
  return Result.succeed({ key: input.key, leaseId });
};

export const releaseBuildLease = (input: {
  readonly fs: StoreFs;
  readonly lease: StoreLease;
}): void => {
  const parsed = validateStoreKey(input.lease.key);
  if (Result.isFailure(parsed) || !isValidLeaseId(input.lease.leaseId)) return;
  const leaseDir = `${LEASES_DIR}/${parsed.success.hex}`;
  const leaseFile = `${leaseDir}/${input.lease.leaseId}`;
  Result.try(() => input.fs.rmrf(leaseFile));
  const left = Result.try(() => input.fs.readdir(leaseDir));
  if (Result.isSuccess(left) && left.success.length === 0) {
    Result.try(() => input.fs.rmrf(leaseDir));
  }
};

export const putBuildArtifact = (input: {
  readonly fs: StoreFs;
  readonly key: Sha256Digest;
  readonly kind: BuildArtifactKind;
  readonly bytes: Uint8Array;
  readonly seq: number;
  readonly maxBytes?: number;
  readonly inUseKeys?: ReadonlySet<Sha256Digest>;
}): PutArtifactResult => {
  const parsed = validateStoreKey(input.key);
  if (Result.isFailure(parsed)) {
    return {
      status: "refused",
      reason: "invalid-key",
      message: parsed.failure,
    };
  }
  const hex = parsed.success.hex;
  const shard = Str.slice(0, 2)(hex);
  const shardRel = `${ENTRIES_DIR}/${shard}`;
  const targetRel = `${shardRel}/${hex}`;
  const digest = sha256Digest(input.bytes);
  const sizeBytes = input.bytes.byteLength;

  if (input.maxBytes !== undefined && sizeBytes > input.maxBytes) {
    return {
      status: "refused",
      reason: "store-full",
      message: `Artifact size (${String(sizeBytes)}) exceeds store limit (${String(input.maxBytes)})`,
    };
  }

  let evictedKeys: ReadonlyArray<Sha256Digest> = [];
  const existingPre = inspectEntry({
    fs: input.fs,
    key: parsed.success.key,
    kind: input.kind,
  });
  if (existingPre.ok) {
    if (
      existingPre.meta.digest !== digest ||
      existingPre.meta.sizeBytes !== sizeBytes
    ) {
      return {
        status: "refused",
        reason: "conflict",
        message: `Key ${input.key} already stores different bytes (${existingPre.meta.digest})`,
      };
    }
    return {
      status: "already-present",
      entry: toEntryInfo(existingPre.meta),
      copyMode: "copy",
      evictedKeys: [],
    };
  }
  if (existingPre.issue !== "missing") {
    return {
      status: "refused",
      reason: "damaged-existing",
      message: existingPre.message,
    };
  }

  if (input.maxBytes !== undefined) {
    const ev = evictBuildStore({
      fs: input.fs,
      maxBytes: input.maxBytes,
      incomingBytes: sizeBytes,
      ...(input.inUseKeys === undefined ? {} : { inUseKeys: input.inUseKeys }),
    });
    evictedKeys = ev.evictedKeys;
    if (!ev.fits) {
      return {
        status: "refused",
        reason: "store-full",
        message: `Store cannot fit ${String(sizeBytes)} bytes within limit ${String(input.maxBytes)} without evicting an in-use entry`,
      };
    }
  }

  const stageId = input.fs.nextId();
  const stageRel = `${STAGING_DIR}/${hex}-${stageId}`;
  const artFile = artifactFileName(input.kind);
  const stageArtRel = `${stageRel}/${artFile}`;
  const stageMetaRel = `${stageRel}/${META_FILE}`;
  const meta: BuildStoreEntryMeta = {
    schemaVersion: BUILD_STORE_ENTRY_SCHEMA_VERSION,
    key: parsed.success.key,
    kind: input.kind,
    artifactFile: artFile,
    digest,
    sizeBytes,
    createdAtSeq: input.seq,
    lastUsedAtSeq: input.seq,
  };
  const metaBytes = new TextEncoder().encode(encodeMetaJson(meta));

  const cleanupStage = (): void => {
    Result.try(() => input.fs.rmrf(stageRel));
  };

  const writeRes = Result.try({
    try: () => {
      input.fs.mkdirp(STAGING_DIR);
      input.fs.mkdirp(stageRel);
      input.fs.writeFileAtomic(stageArtRel, input.bytes, READ_ONLY_MODE);
      input.fs.writeFileAtomic(stageMetaRel, metaBytes, READ_ONLY_MODE);
      input.fs.fsyncDir(stageRel);
      input.fs.mkdirp(shardRel);
    },
    catch: (error) => ({
      code: errorCode(error),
      message: errorMessage(error),
    }),
  });
  if (Result.isFailure(writeRes)) {
    cleanupStage();
    const isFull = isDiskFullCode(writeRes.failure.code);
    return {
      status: "refused",
      reason: isFull ? "disk-full" : "io-error",
      message: writeRes.failure.message,
    };
  }

  const publishRes = Result.try({
    try: () => {
      input.fs.rename(stageRel, targetRel);
      input.fs.fsyncDir(shardRel);
    },
    catch: (error) => ({
      code: errorCode(error),
      message: errorMessage(error),
    }),
  });
  if (Result.isFailure(publishRes)) {
    cleanupStage();
    if (isAlreadyExistsCode(publishRes.failure.code)) {
      const winner = inspectEntry({
        fs: input.fs,
        key: parsed.success.key,
        kind: input.kind,
      });
      if (winner.ok) {
        if (
          winner.meta.digest !== digest ||
          winner.meta.sizeBytes !== sizeBytes
        ) {
          return {
            status: "refused",
            reason: "conflict",
            message: `Concurrent writer stored different bytes for ${input.key}`,
          };
        }
        return {
          status: "already-present",
          entry: toEntryInfo(winner.meta),
          copyMode: "copy",
          evictedKeys,
        };
      }
      return {
        status: "refused",
        reason: "damaged-existing",
        message: winner.message,
      };
    }
    const isFull = isDiskFullCode(publishRes.failure.code);
    return {
      status: "refused",
      reason: isFull ? "disk-full" : "io-error",
      message: publishRes.failure.message,
    };
  }

  return {
    status: "stored",
    entry: toEntryInfo(meta),
    copyMode: "copy",
    evictedKeys,
  };
};

export const readBuildArtifact = (input: {
  readonly fs: StoreFs;
  readonly key: Sha256Digest;
  readonly kind: BuildArtifactKind;
  readonly destPath?: string;
  readonly acquireLease?: boolean;
  readonly allowCow?: boolean;
}): ReadArtifactResult => {
  let lease: StoreLease | undefined;
  if (input.acquireLease === true) {
    const leaseRes = acquireBuildLease({ fs: input.fs, key: input.key });
    if (Result.isSuccess(leaseRes)) lease = leaseRes.success;
  }
  const inspected = inspectEntry({
    fs: input.fs,
    key: input.key,
    kind: input.kind,
  });
  if (!inspected.ok) {
    if (lease !== undefined) releaseBuildLease({ fs: input.fs, lease });
    return {
      status: "miss",
      issue: inspected.issue,
      message: inspected.message,
    };
  }
  let copyMode: CopyMode | undefined;
  if (input.destPath !== undefined) {
    const copyRes = Result.try({
      try: () =>
        input.fs.copyArtifact(inspected.artifactRel, input.destPath ?? "", {
          allowCow: input.allowCow ?? true,
          srcIsExternal: false,
        }),
      catch: (error) => errorMessage(error),
    });
    if (Result.isFailure(copyRes)) {
      if (lease !== undefined) releaseBuildLease({ fs: input.fs, lease });
      return {
        status: "miss",
        issue: "io-error",
        message: copyRes.failure,
      };
    }
    copyMode = copyRes.success;
  }
  return {
    status: "hit",
    entry: toEntryInfo(inspected.meta),
    bytes: inspected.bytes,
    ...(copyMode === undefined ? {} : { copyMode }),
    ...(lease === undefined ? {} : { lease }),
  };
};

const safeFsyncDirAbs = (absDir: string): void => {
  const fd = openSync(absDir, constants.O_RDONLY);
  try {
    fsyncSync(fd);
  } finally {
    closeSync(fd);
  }
};

const writeRegularFileAtomicAbs = (
  absPath: string,
  bytes: Uint8Array,
  mode: number
): void => {
  const parent = path.dirname(absPath);
  const tmpPath = `${absPath}.tmp`;
  const fd = openSync(
    tmpPath,
    constants.O_WRONLY | constants.O_CREAT | constants.O_EXCL,
    WRITABLE_COPY_MODE
  );
  try {
    let offset = 0;
    while (offset < bytes.byteLength) {
      offset += writeSync(fd, bytes, offset, bytes.byteLength - offset);
    }
    fsyncSync(fd);
  } catch (error) {
    closeSync(fd);
    Result.try(() => rmSync(tmpPath, { force: true }));
    throw error;
  }
  closeSync(fd);
  chmodSync(tmpPath, mode);
  renameSync(tmpPath, absPath);
  safeFsyncDirAbs(parent);
};

const statKindOf = (st: {
  readonly isSymbolicLink: () => boolean;
  readonly isFile: () => boolean;
  readonly isDirectory: () => boolean;
}): StoreStat["kind"] => {
  if (st.isSymbolicLink()) return "symlink";
  if (st.isFile()) return "file";
  if (st.isDirectory()) return "dir";
  return "other";
};

export const copyFileCowOrNormal = (input: {
  readonly srcAbs: string;
  readonly dstAbs: string;
  readonly allowCow: boolean;
  readonly mode?: number;
}): CopyMode => {
  const { srcAbs, dstAbs, allowCow } = input;
  const mode = input.mode ?? WRITABLE_COPY_MODE;
  const srcStat = lstatSync(srcAbs);
  if (srcStat.isSymbolicLink()) {
    throw new Error(`Refusing to copy symlink: ${srcAbs}`);
  }
  if (!srcStat.isFile()) {
    throw new Error(`Refusing to copy non-regular file: ${srcAbs}`);
  }
  mkdirSync(path.dirname(dstAbs), { recursive: true });
  let copyMode: CopyMode = "copy";
  if (allowCow) {
    const cloned = Result.try({
      try: () => {
        copyFileSync(srcAbs, dstAbs, constants.COPYFILE_FICLONE_FORCE);
      },
      catch: (error) => ({ code: errorCode(error), error }),
    });
    if (Result.isSuccess(cloned)) {
      copyMode = "cow";
    } else if (!isCowUnsupportedCode(cloned.failure.code)) {
      throw cloned.failure.error;
    } else {
      copyFileSync(srcAbs, dstAbs);
    }
  } else {
    copyFileSync(srcAbs, dstAbs);
  }
  const fd = openSync(dstAbs, constants.O_RDONLY);
  try {
    fsyncSync(fd);
  } finally {
    closeSync(fd);
  }
  chmodSync(dstAbs, mode);
  safeFsyncDirAbs(path.dirname(dstAbs));
  return copyMode;
};

export const createNodeStoreFs = (input: {
  readonly storeRoot: string;
  readonly writerPrefix?: string;
}): Result.Result<StoreFs, string> => {
  const { storeRoot } = input;
  const initRes = Result.try({
    try: () => {
      const rootAbs = path.resolve(storeRoot);
      mkdirSync(rootAbs, { recursive: true, mode: DIR_MODE });
      const st = lstatSync(rootAbs);
      if (st.isSymbolicLink()) {
        return Result.fail(`Store root must not be a symlink: ${storeRoot}`);
      }
      if (!st.isDirectory()) {
        return Result.fail(`Store root is not a directory: ${storeRoot}`);
      }
      return Result.succeed(realpathSync.native(rootAbs));
    },
    catch: (error) => errorMessage(error),
  });
  if (Result.isFailure(initRes)) return Result.fail(initRes.failure);
  if (Result.isFailure(initRes.success)) {
    return Result.fail(initRes.success.failure);
  }
  const rootReal = initRes.success.success;
  let counter = 0;
  const prefix = input.writerPrefix ?? `p${String(process.pid)}`;

  const abs = (relPath: string): string => {
    const resolved = resolveConfinedStorePath({ storeRoot: rootReal, relPath });
    if (Result.isFailure(resolved)) throw new Error(resolved.failure);
    return resolved.success;
  };

  return Result.succeed({
    mkdirp: (relPath) => {
      mkdirSync(abs(relPath), { recursive: true, mode: DIR_MODE });
    },
    readdir: (relPath) => readdirSync(abs(relPath)),
    lstat: (relPath) => {
      const st = lstatSync(abs(relPath), { throwIfNoEntry: false });
      if (st === undefined) return undefined;
      return {
        kind: statKindOf(st),
        size: st.size,
        mode: st.mode & 0o777,
        nlink: st.nlink,
        ino: st.ino,
      };
    },
    realpath: (relPath) => realpathSync.native(abs(relPath)),
    readFile: (relPath) => {
      const target = abs(relPath);
      const fd = openSync(
        target,
        constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK
      );
      try {
        const st = fstatSync(fd);
        if (!st.isFile()) throw new Error(`Not a regular file: ${relPath}`);
        return new Uint8Array(readFileSync(fd));
      } finally {
        closeSync(fd);
      }
    },
    writeFileAtomic: (relPath, bytes, mode) => {
      writeRegularFileAtomicAbs(abs(relPath), bytes, mode);
    },
    copyArtifact: (srcAbsOrRel, dstRel, opts) => {
      const srcAbs = opts.srcIsExternal
        ? path.resolve(srcAbsOrRel)
        : abs(srcAbsOrRel);
      const dstAbs = opts.srcIsExternal ? abs(dstRel) : path.resolve(dstRel);
      if (!opts.srcIsExternal) {
        const dstRealParent = Result.try(() =>
          realpathSync.native(path.dirname(dstAbs))
        );
        if (
          Result.isSuccess(dstRealParent) &&
          isPathInsideRealRoot(rootReal, dstRealParent.success)
        ) {
          throw new Error(
            `Destination must not lie inside build store: ${dstRel}`
          );
        }
      }
      return copyFileCowOrNormal({
        srcAbs,
        dstAbs,
        allowCow: opts.allowCow,
        mode: opts.srcIsExternal ? READ_ONLY_MODE : WRITABLE_COPY_MODE,
      });
    },
    chmod: (relPath, mode) => {
      chmodSync(abs(relPath), mode);
    },
    rename: (fromRel, toRel) => {
      renameSync(abs(fromRel), abs(toRel));
    },
    rmrf: (relPath) => {
      const target = abs(relPath);
      if (target === rootReal) {
        throw new Error("Refusing to remove store root");
      }
      rmSync(target, { recursive: true, force: true });
    },
    fsyncDir: (relPath) => {
      safeFsyncDirAbs(abs(relPath));
    },
    nextId: () => {
      counter += 1;
      return `${prefix}-${String(counter)}`;
    },
  });
};

export const putBuildArtifactFromFile = (input: {
  readonly fs: StoreFs;
  readonly key: Sha256Digest;
  readonly kind: BuildArtifactKind;
  readonly sourcePath: string;
  readonly seq: number;
  readonly maxBytes?: number;
  readonly inUseKeys?: ReadonlySet<Sha256Digest>;
  readonly allowCow?: boolean;
}): PutArtifactResult => {
  const parsed = validateStoreKey(input.key);
  if (Result.isFailure(parsed)) {
    return {
      status: "refused",
      reason: "invalid-key",
      message: parsed.failure,
    };
  }
  const sourceAbs = path.resolve(input.sourcePath);
  const stRes = Result.try({
    try: () => lstatSync(sourceAbs),
    catch: (error) => errorMessage(error),
  });
  if (Result.isFailure(stRes)) {
    return {
      status: "refused",
      reason: "io-error",
      message: stRes.failure,
    };
  }
  if (stRes.success.isSymbolicLink()) {
    return {
      status: "refused",
      reason: "symlink-refused",
      message: `Source artifact must not be a symlink: ${input.sourcePath}`,
    };
  }
  if (!stRes.success.isFile()) {
    return {
      status: "refused",
      reason: "not-a-file",
      message: `Source artifact is not a regular file: ${input.sourcePath}`,
    };
  }

  const hex = parsed.success.hex;
  const shard = Str.slice(0, 2)(hex);
  const shardRel = `${ENTRIES_DIR}/${shard}`;
  const targetRel = `${shardRel}/${hex}`;
  const stageId = input.fs.nextId();
  const stageRel = `${STAGING_DIR}/${hex}-${stageId}`;
  const artFile = artifactFileName(input.kind);
  const stageArtRel = `${stageRel}/${artFile}`;
  const stageMetaRel = `${stageRel}/${META_FILE}`;

  const cleanupStage = (): void => {
    Result.try(() => input.fs.rmrf(stageRel));
  };

  let copyMode: CopyMode = "copy";
  let bytes: Uint8Array;
  const cloneRes = Result.try({
    try: () => {
      input.fs.mkdirp(STAGING_DIR);
      input.fs.mkdirp(stageRel);
      copyMode = input.fs.copyArtifact(sourceAbs, stageArtRel, {
        allowCow: input.allowCow ?? true,
        srcIsExternal: true,
      });
      return input.fs.readFile(stageArtRel);
    },
    catch: (error) => ({
      code: errorCode(error),
      message: errorMessage(error),
    }),
  });
  if (Result.isFailure(cloneRes)) {
    cleanupStage();
    const isFull = isDiskFullCode(cloneRes.failure.code);
    return {
      status: "refused",
      reason: isFull ? "disk-full" : "io-error",
      message: cloneRes.failure.message,
    };
  }
  bytes = cloneRes.success;
  const digest = sha256Digest(bytes);
  const sizeBytes = bytes.byteLength;

  if (input.maxBytes !== undefined && sizeBytes > input.maxBytes) {
    cleanupStage();
    return {
      status: "refused",
      reason: "store-full",
      message: `Artifact size (${String(sizeBytes)}) exceeds store limit (${String(input.maxBytes)})`,
    };
  }

  const existingPre = inspectEntry({
    fs: input.fs,
    key: parsed.success.key,
    kind: input.kind,
  });
  if (existingPre.ok) {
    cleanupStage();
    if (
      existingPre.meta.digest !== digest ||
      existingPre.meta.sizeBytes !== sizeBytes
    ) {
      return {
        status: "refused",
        reason: "conflict",
        message: `Key ${input.key} already stores different bytes (${existingPre.meta.digest})`,
      };
    }
    return {
      status: "already-present",
      entry: toEntryInfo(existingPre.meta),
      copyMode,
      evictedKeys: [],
    };
  }
  if (existingPre.issue !== "missing") {
    cleanupStage();
    return {
      status: "refused",
      reason: "damaged-existing",
      message: existingPre.message,
    };
  }

  let evictedKeys: ReadonlyArray<Sha256Digest> = [];
  if (input.maxBytes !== undefined) {
    const ev = evictBuildStore({
      fs: input.fs,
      maxBytes: input.maxBytes,
      incomingBytes: sizeBytes,
      ...(input.inUseKeys === undefined ? {} : { inUseKeys: input.inUseKeys }),
    });
    evictedKeys = ev.evictedKeys;
    if (!ev.fits) {
      cleanupStage();
      return {
        status: "refused",
        reason: "store-full",
        message: `Store cannot fit ${String(sizeBytes)} bytes within limit ${String(input.maxBytes)} without evicting an in-use entry`,
      };
    }
  }

  const meta: BuildStoreEntryMeta = {
    schemaVersion: BUILD_STORE_ENTRY_SCHEMA_VERSION,
    key: parsed.success.key,
    kind: input.kind,
    artifactFile: artFile,
    digest,
    sizeBytes,
    createdAtSeq: input.seq,
    lastUsedAtSeq: input.seq,
  };
  const metaBytes = new TextEncoder().encode(encodeMetaJson(meta));
  const publishRes = Result.try({
    try: () => {
      input.fs.writeFileAtomic(stageMetaRel, metaBytes, READ_ONLY_MODE);
      input.fs.fsyncDir(stageRel);
      input.fs.mkdirp(shardRel);
      input.fs.rename(stageRel, targetRel);
      input.fs.fsyncDir(shardRel);
    },
    catch: (error) => ({
      code: errorCode(error),
      message: errorMessage(error),
    }),
  });
  if (Result.isFailure(publishRes)) {
    cleanupStage();
    if (isAlreadyExistsCode(publishRes.failure.code)) {
      const winner = inspectEntry({
        fs: input.fs,
        key: parsed.success.key,
        kind: input.kind,
      });
      if (winner.ok) {
        if (
          winner.meta.digest !== digest ||
          winner.meta.sizeBytes !== sizeBytes
        ) {
          return {
            status: "refused",
            reason: "conflict",
            message: `Concurrent writer stored different bytes for ${input.key}`,
          };
        }
        return {
          status: "already-present",
          entry: toEntryInfo(winner.meta),
          copyMode,
          evictedKeys,
        };
      }
      return {
        status: "refused",
        reason: "damaged-existing",
        message: winner.message,
      };
    }
    const isFull = isDiskFullCode(publishRes.failure.code);
    return {
      status: "refused",
      reason: isFull ? "disk-full" : "io-error",
      message: publishRes.failure.message,
    };
  }

  return {
    status: "stored",
    entry: toEntryInfo(meta),
    copyMode,
    evictedKeys,
  };
};

export const statStorePath = (absPath: string): StoreStat | undefined => {
  const st = statSync(absPath, { throwIfNoEntry: false });
  if (st === undefined) return undefined;
  return {
    kind: statKindOf(st),
    size: st.size,
    mode: st.mode & 0o777,
    nlink: st.nlink,
    ino: st.ino,
  };
};
