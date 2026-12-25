import { randomBytes } from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as Cfg from "effect/Config";
import * as CP from "effect/ConfigProvider";
import * as E from "effect/Effect";
import { dual } from "effect/Function";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import type { CliResult } from "./cli-commands.ts";
import * as Sh from "./cli-shared.ts";

export const MERKLE_CACHE_ENTRY_SCHEMA_VERSION =
  "merkle-cache-entry/1" as const;
export const DEFAULT_MERKLE_CACHE_DIR = ".proofseam-cache/merkle";
const RECEIPT_HMAC_KEY_ENV = "PROOFSEAM_RECEIPT_HMAC_KEY";
export const CACHE_USAGE = `proofseam cache key [INPUT] [--input PATH] [--json]
proofseam cache put (--key PATH | --dag PATH) --receipt PATH [--cache-dir DIR] [--json]
proofseam cache get (--key PATH | --dag PATH | --cache-key DIGEST) [--cache-dir DIR] [--json]
proofseam cache verify (--key PATH | --dag PATH | --cache-key DIGEST) [--cache-dir DIR] [--json]
Default --cache-dir is ${DEFAULT_MERKLE_CACHE_DIR}.
The key input takes the policyDigest of the receipt it will store. put, get, and verify refuse a receipt with another policy.
When ${RECEIPT_HMAC_KEY_ENV} is set, put, get, and verify require a valid receipt HMAC tag; a blank key is an error. watch shows a hit only for an entry that get accepts.
Exit 0 on hit/ok, 1 on usage, IO, schema, or DAG error, 2 on cache miss or tampered entry.`;

const HEX_RE = /^sha256:([0-9a-f]{64})$/u;
const encJson = S.encodeSync(S.fromJsonString(S.Json));
const lstat = (p: string) => fs.lstatSync(p, { throwIfNoEntry: false });
const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });
const tryFs = <X>(f: () => X) => R.try({ try: f, catch: (e) => e });
const closeFd = (fd: number) => {
  tryFs(() => fs.closeSync(fd));
};
const errno = (e: unknown) =>
  Sh.isRec(e) && typeof e["code"] === "string" ? e["code"] : undefined;

export const MerkleCacheKeyInput = S.Struct({
  nodes: S.Array(C.DepNode),
  targetId: C.DepNodeId,
  pin: C.ToolchainPin,
  policyDigest: S.optionalKey(C.Sha256Digest),
});
export type MerkleCacheKeyInput = typeof MerkleCacheKeyInput.Type;
export const computeMerkleCacheEntryHash: {
  (receipt: C.VerificationReceipt): (key: C.MerkleCacheKey) => C.Sha256Digest;
  (key: C.MerkleCacheKey, receipt: C.VerificationReceipt): C.Sha256Digest;
} = dual(2, (k: C.MerkleCacheKey, r: C.VerificationReceipt) => {
  const { schemaVersion, targetId, targetKind, closureHash, pin, cacheKey } = k;
  const { policyDigest } = k;
  const { toolchain, backend, kernelVersion } = pin;
  return C.sha256Digest(
    encJson([
      "proofseam:merkle-cache-entry/1",
      {
        schemaVersion,
        targetId,
        targetKind,
        closureHash,
        pin: { toolchain, backend, kernelVersion },
        ...(policyDigest === undefined ? {} : { policyDigest }),
        cacheKey,
      },
      C.receiptDigest(r),
    ])
  );
});

const checkBind = (k: C.MerkleCacheKey, r: C.VerificationReceipt) => {
  if (r.mode === "diagnostic")
    return "Diagnostic audit receipt cannot populate cache";
  if (r.backend !== k.pin.backend)
    return `Receipt backend ${r.backend} does not match key pin ${k.pin.backend}`;
  if (r.toolchain !== k.pin.toolchain)
    return `Receipt toolchain ${r.toolchain} does not match key pin ${k.pin.toolchain}`;
  if (r.specHash !== k.closureHash)
    return `Receipt specHash ${r.specHash} does not match key closureHash ${k.closureHash}`;
  if (r.policy?.policyDigest !== k.policyDigest)
    return `Receipt policyDigest ${r.policy?.policyDigest ?? "none"} does not match key policyDigest ${k.policyDigest ?? "none"}`;
  if (k.targetKind === "module")
    return r.moduleName === k.targetId
      ? undefined
      : `Receipt moduleName ${r.moduleName} does not match module targetId ${k.targetId}`;
  if (!T.startsWith(`${r.moduleName}.`)(k.targetId))
    return `Theorem targetId ${k.targetId} does not belong to receipt module ${r.moduleName}`;
  return A.some(r.claims, (c) => c.name === k.targetId && c.status === "proven")
    ? undefined
    : `Receipt lacks a proven claim for theorem targetId ${k.targetId}`;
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
      : checkBind(e.key, e.receipt)
  )
);
export type MerkleReceiptCacheEntry = typeof MerkleReceiptCacheEntry.Type;

const RawEnv = S.Struct({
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
const se = (code: MerkleCacheStoreErrorCode, message: string) =>
  MerkleCacheStoreError.make({ code, message });
const sf = (code: MerkleCacheStoreErrorCode, message: string) =>
  R.fail(se(code, message));

export const MerkleCacheInvalidReason = S.Literals([
  "corrupt-json",
  "invalid-entry",
  "key-mismatch",
  "entry-hash-mismatch",
  "hmac-rejected",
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
interface ReceiptHmacOption {
  readonly hmacKey?: string | Uint8Array;
}
export interface PutCachedReceiptInput extends ReceiptHmacOption {
  readonly cacheDir: string;
  readonly key: C.MerkleCacheKey;
  readonly receipt: C.VerificationReceipt;
}
export interface PutCachedReceiptResult {
  readonly entry: MerkleReceiptCacheEntry;
  readonly entryPath: string;
  readonly alreadyCached: boolean;
}
export type LookupCachedReceiptInput = ReceiptHmacOption &
  (
    | { readonly cacheDir: string; readonly key: C.MerkleCacheKey }
    | { readonly cacheDir: string; readonly cacheKey: string }
  );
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

const mkRep = (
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
const renderCache = (r: CacheReport) => {
  const k = r.key?.cacheKey ?? "";
  if (r.action === "key")
    return `cache key: ${k} (closure ${r.key?.closureHash ?? ""})`;
  if (r.action === "put") return `cache put: ${k} -> ${r.entryPath ?? ""}`;
  if (r.status === "hit")
    return `cache ${r.action}: HIT ${k} (${r.entry?.receipt.moduleName ?? ""})`;
  if (r.status === "miss")
    return `cache ${r.action}: MISS (${r.reason ?? "cache miss"})`;
  return `cache ${r.action}: TAMPERED (${r.reason ?? "invalid cache entry"})`;
};
const mapErr = (e: MerkleCacheStoreError, asUsage: boolean) => {
  if (e.code === "unsafe-path") return cf(asUsage ? "usage" : "io", e.message);
  return cf(e.code, e.message);
};

export const formatMerkleDagError = (e: C.MerkleDagError) => {
  if (e._tag === "DuplicateNode") return `Duplicate DAG node: ${e.nodeId}`;
  if (e._tag === "MissingNode") return `Missing DAG node: ${e.nodeId}`;
  if (e._tag === "CycleDetected")
    return `Cycle detected in DAG: ${A.join(e.path, " -> ")}`;
  return `Ill-formed string in DAG field: ${e.field}`;
};
const decStore =
  <X, I>(s: S.Codec<X, I>, label: string) =>
  (v: unknown) =>
    R.mapError(S.decodeUnknownResult(s)(v, Sh.STRICT), (e) =>
      se("schema", `Invalid ${label}: ${e.message}`)
    );
export const decodeMerkleCacheKeyInput = decStore(
  MerkleCacheKeyInput,
  "Merkle DAG input"
);
export const decodeMerkleCacheKey = decStore(
  C.MerkleCacheKey,
  "MerkleCacheKey"
);
export const decodeVerificationReceipt = decStore(
  C.VerificationReceipt,
  "VerificationReceipt"
);
export const computeKey = (i: MerkleCacheKeyInput) =>
  C.computeMerkleCacheKey(i);

const keyErr = ({ hmacKey }: ReceiptHmacOption) =>
  hmacKey === undefined || C.isUsableHmacKey(hmacKey)
    ? undefined
    : "Receipt HMAC key is blank or malformed";
const tagErr = (r: C.VerificationReceipt, { hmacKey }: ReceiptHmacOption) => {
  if (hmacKey === undefined) return undefined;
  const v = C.verifyReceiptHmac(r, hmacKey);
  return R.isFailure(v) ? `Receipt HMAC rejected: ${v.failure}` : undefined;
};
const hexOf = (k: string) => {
  const hex = HEX_RE.exec(k)?.[1];
  const d = S.decodeResult(C.Sha256Digest)(k);
  return hex === undefined || R.isFailure(d)
    ? sf("unsafe-path", `Invalid cacheKey digest: ${k}`)
    : R.succeed([d.success, hex] as const);
};
const statErr = (p: string, st: fs.Stats, wantDir: boolean) => {
  const kind = wantDir ? "directory" : "entry";
  if (st.isSymbolicLink()) return `Cache ${kind} must not be a symlink: ${p}`;
  if (wantDir ? !st.isDirectory() : !st.isFile())
    return `Cache ${kind} is not a ${wantDir ? "directory" : "regular file"}: ${p}`;
  return undefined;
};
const ancErr = (dir: string) => {
  const { root } = path.parse(dir);
  let at = root;
  for (const part of A.filter(
    T.split(path.sep)(T.slice(root.length)(dir)),
    (x) => x !== ""
  )) {
    at = path.join(at, part);
    const st = lstat(at);
    if (st === undefined) break;
    const err = statErr(at, st, true);
    if (err !== undefined) return err;
  }
  return undefined;
};
const valDir = (dir: string) => {
  if (!S.is(C.WellFormedString)(dir) || T.includes("\0")(dir))
    return sf("unsafe-path", `Invalid cache directory: ${dir}`);
  if (A.some(T.split(/[\\/]/u)(dir), (s) => s === ".."))
    return sf("unsafe-path", `Cache directory must not contain '..': ${dir}`);
  if (path.isAbsolute(dir)) return R.succeed(path.resolve(dir));
  const real = tryFs(() => fs.realpathSync("."));
  return R.succeed(
    path.resolve(R.isSuccess(real) ? real.success : path.resolve("."), dir)
  );
};
export const cacheEntryPath: {
  (
    cacheKey: string
  ): (cacheDir: string) => R.Result<string, MerkleCacheStoreError>;
  (cacheDir: string, cacheKey: string): R.Result<string, MerkleCacheStoreError>;
} = dual(2, (dir: string, key: string) =>
  R.flatMap(valDir(dir), (rd) =>
    R.flatMap(hexOf(key), ([, hex]) => {
      const f = `${hex}.json`;
      const p = path.resolve(rd, f);
      return path.dirname(p) === rd && path.basename(p) === f
        ? R.succeed(p)
        : sf("unsafe-path", `Cache entry escapes dir: ${key}`);
    })
  )
);
const keyDiff = (a: C.MerkleCacheKey, b: C.MerkleCacheKey) => {
  for (const [f, x, y] of [
    ["cacheKey", a.cacheKey, b.cacheKey],
    ["closureHash", a.closureHash, b.closureHash],
    ["targetId", a.targetId, b.targetId],
    ["targetKind", a.targetKind, b.targetKind],
    ["toolchain", a.pin.toolchain, b.pin.toolchain],
    ["backend", a.pin.backend, b.pin.backend],
    ["kernelVersion", a.pin.kernelVersion, b.pin.kernelVersion],
    ["policyDigest", a.policyDigest ?? "none", b.policyDigest ?? "none"],
  ] as const)
    if (x !== y) return `${f} mismatch: ${x} != ${y}`;
  return undefined;
};
const encEntry = S.encodeSync(S.fromJsonString(MerkleReceiptCacheEntry));
type ReadRes =
  | { readonly _tag: "Ok"; readonly text: string }
  | { readonly _tag: "Missing" }
  | { readonly _tag: "Unsafe"; readonly message: string };
const readNoFollow = (p: string): R.Result<ReadRes, MerkleCacheStoreError> => {
  let fd: number | undefined;
  const raw = tryFs(() => {
    fd = fs.openSync(p, fs.constants.O_RDONLY | fs.constants.O_NOFOLLOW);
    return fs.fstatSync(fd).isFile()
      ? { _tag: "Ok" as const, text: fs.readFileSync(fd, "utf8") }
      : {
          _tag: "Unsafe" as const,
          message: `Cache entry is not a regular file: ${p}`,
        };
  });
  if (fd !== undefined) closeFd(fd);
  if (R.isSuccess(raw)) return R.succeed(raw.success);
  const c = errno(raw.failure);
  if (c === "ENOENT") return R.succeed({ _tag: "Missing" });
  if (c === "ELOOP" || c === "EISDIR")
    return R.succeed({
      _tag: "Unsafe",
      message: `Cache entry ${c === "ELOOP" ? "must not be a symlink" : "is not a regular file"}: ${p}`,
    });
  return sf("io", `Failed to read ${p}: ${Sh.causeMsg(raw.failure)}`);
};
const publish = (dir: string, target: string, hex: string, body: string) => {
  const tmp = path.join(
    dir,
    `.${hex}.${process.pid}.${randomBytes(8).toString("hex")}.tmp`
  );
  let fd: number | undefined;
  const drop = () => {
    if (fd !== undefined) closeFd(fd);
    fd = undefined;
    tryFs(() => fs.rmSync(tmp, { force: true }));
  };
  const w = tryFs(() => {
    fd = fs.openSync(
      tmp,
      fs.constants.O_WRONLY | fs.constants.O_CREAT | fs.constants.O_EXCL,
      0o600
    );
    const buf = Buffer.from(body, "utf8");
    for (let o = 0; o < buf.length;)
      o += fs.writeSync(fd, buf, o, buf.length - o);
    fs.fsyncSync(fd);
    fs.closeSync(fd);
    fd = undefined;
  });
  if (R.isFailure(w)) {
    drop();
    return sf("io", `Failed to write ${target}: ${Sh.causeMsg(w.failure)}`);
  }
  const ln = tryFs(() => (fs.linkSync(tmp, target), "created" as const));
  drop();
  if (R.isSuccess(ln)) return R.succeed(ln.success);
  if (errno(ln.failure) === "EEXIST") return R.succeed("exists" as const);
  return sf("io", `Failed to publish ${target}: ${Sh.causeMsg(ln.failure)}`);
};
const reconcile = (
  input: PutCachedReceiptInput,
  entry: MerkleReceiptCacheEntry,
  entryPath: string
): R.Result<PutCachedReceiptResult, MerkleCacheStoreError> => {
  const ex = getCachedReceipt(input);
  if (R.isFailure(ex)) return R.fail(ex.failure);
  const f = ex.success;
  if (f._tag === "Hit")
    return f.entry.entryHash === entry.entryHash
      ? R.succeed({ entry: f.entry, entryPath, alreadyCached: true })
      : sf("conflict", `Immutable entry conflict for ${entry.key.cacheKey}`);
  if (f._tag === "Invalid")
    return sf(
      f.reason === "unsafe-path" ? "unsafe-path" : "conflict",
      `Invalid existing entry at ${entryPath}: ${f.reason}: ${f.message}`
    );
  return sf("conflict", `Cache entry disappeared: ${entryPath}`);
};
export const putCachedReceipt = (
  input: PutCachedReceiptInput
): R.Result<PutCachedReceiptResult, MerkleCacheStoreError> => {
  const k = decodeMerkleCacheKey(input.key);
  if (R.isFailure(k)) return R.fail(k.failure);
  const r = decodeVerificationReceipt(input.receipt);
  if (R.isFailure(r)) return R.fail(r.failure);
  const bind = checkBind(k.success, r.success);
  if (bind !== undefined) return sf("schema", bind);
  const badTag = tagErr(r.success, input);
  if (badTag !== undefined) return sf("schema", badTag);
  const entry: MerkleReceiptCacheEntry = {
    schemaVersion: MERKLE_CACHE_ENTRY_SCHEMA_VERSION,
    key: k.success,
    receipt: r.success,
    entryHash: computeMerkleCacheEntryHash(k.success, r.success),
  };
  const p = cacheEntryPath(input.cacheDir, k.success.cacheKey);
  if (R.isFailure(p)) return R.fail(p.failure);
  const hex = hexOf(k.success.cacheKey);
  if (R.isFailure(hex)) return R.fail(hex.failure);
  const dir = path.dirname(p.success);
  const a1 = ancErr(dir);
  if (a1 !== undefined) return sf("unsafe-path", a1);
  if (lstat(dir) === undefined) {
    const mk = tryFs(() => fs.mkdirSync(dir, { recursive: true }));
    if (R.isFailure(mk))
      return sf("io", `Failed to create ${dir}: ${Sh.causeMsg(mk.failure)}`);
  }
  const a2 = ancErr(dir);
  if (a2 !== undefined) return sf("unsafe-path", a2);
  const dSt = lstat(dir);
  if (dSt === undefined || statErr(dir, dSt, true) !== undefined)
    return sf("unsafe-path", `Unsafe cache dir: ${dir}`);
  const ex = lstat(p.success);
  if (ex !== undefined) {
    const bad = statErr(p.success, ex, false);
    return bad !== undefined
      ? sf("unsafe-path", bad)
      : reconcile(input, entry, p.success);
  }
  const pub = publish(dir, p.success, hex.success[1], encEntry(entry));
  if (R.isFailure(pub)) return R.fail(pub.failure);
  return pub.success === "exists"
    ? reconcile(input, entry, p.success)
    : R.succeed({ entry, entryPath: p.success, alreadyCached: false });
};

const targetOf = (
  i: LookupCachedReceiptInput
): R.Result<
  readonly [C.Sha256Digest, C.MerkleCacheKey | undefined, string],
  MerkleCacheStoreError
> => {
  if ("key" in i) {
    const k = decodeMerkleCacheKey(i.key);
    if (R.isFailure(k)) return R.fail(k.failure);
    return R.map(
      cacheEntryPath(i.cacheDir, k.success.cacheKey),
      (p) => [k.success.cacheKey, k.success, p] as const
    );
  }
  const h = hexOf(i.cacheKey);
  if (R.isFailure(h)) return R.fail(h.failure);
  return R.map(
    cacheEntryPath(i.cacheDir, i.cacheKey),
    (p) => [h.success[0], undefined, p] as const
  );
};
const validateEntry = (
  text: string,
  cacheKey: C.Sha256Digest,
  expected: C.MerkleCacheKey | undefined,
  entryPath: string,
  hmac: ReceiptHmacOption
): MerkleCacheLookupResult => {
  const bad = (
    reason: MerkleCacheInvalidReason,
    message: string
  ): MerkleCacheLookupResult => ({
    _tag: "Invalid",
    reason,
    message,
    entryPath,
  });
  const parsed = Sh.decJson(text);
  if (R.isFailure(parsed))
    return bad(
      "corrupt-json",
      `Corrupted cache JSON: ${parsed.failure.message}`
    );
  const env = S.decodeUnknownResult(RawEnv)(parsed.success, Sh.STRICT);
  if (R.isFailure(env)) return bad("invalid-entry", env.failure.message);
  const k = S.decodeUnknownResult(C.MerkleCacheKey)(env.success.key, Sh.STRICT);
  if (R.isFailure(k)) return bad("key-mismatch", k.failure.message);
  if (k.success.cacheKey !== cacheKey)
    return bad("key-mismatch", `Cached ${k.success.cacheKey} != ${cacheKey}`);
  const diff =
    expected === undefined ? undefined : keyDiff(k.success, expected);
  if (diff !== undefined) return bad("key-mismatch", diff);
  const rec = S.decodeUnknownResult(C.VerificationReceipt)(
    env.success.receipt,
    Sh.STRICT
  );
  if (R.isFailure(rec)) return bad("invalid-entry", rec.failure.message);
  const bind = checkBind(k.success, rec.success);
  if (bind !== undefined) return bad("key-mismatch", bind);
  const hash = computeMerkleCacheEntryHash(k.success, rec.success);
  if (env.success.entryHash !== hash)
    return bad(
      "entry-hash-mismatch",
      `entryHash ${env.success.entryHash} != ${hash}`
    );
  const forged = tagErr(rec.success, hmac);
  if (forged !== undefined) return bad("hmac-rejected", forged);
  return {
    _tag: "Hit",
    entry: {
      schemaVersion: MERKLE_CACHE_ENTRY_SCHEMA_VERSION,
      key: k.success,
      receipt: rec.success,
      entryHash: hash,
    },
    entryPath,
  };
};
export const getCachedReceipt = (
  input: LookupCachedReceiptInput
): R.Result<MerkleCacheLookupResult, MerkleCacheStoreError> => {
  const badKey = keyErr(input);
  if (badKey !== undefined) return sf("schema", badKey);
  const t = targetOf(input);
  if (R.isFailure(t)) return R.fail(t.failure);
  const [cacheKey, expected, entryPath] = t.success;
  const bad = (reason: MerkleCacheInvalidReason, message: string) =>
    R.succeed<MerkleCacheLookupResult>({
      _tag: "Invalid",
      reason,
      message,
      entryPath,
    });
  const miss = () =>
    R.succeed<MerkleCacheLookupResult>({ _tag: "Miss", cacheKey, entryPath });
  const dir = path.dirname(entryPath);
  const anc = ancErr(dir);
  if (anc !== undefined) return bad("unsafe-path", anc);
  const dSt = lstat(dir);
  if (dSt === undefined) return miss();
  const dErr = statErr(dir, dSt, true);
  if (dErr !== undefined) return bad("unsafe-path", dErr);
  const fSt = lstat(entryPath);
  if (fSt === undefined) return miss();
  const fErr = statErr(entryPath, fSt, false);
  if (fErr !== undefined) return bad("unsafe-path", fErr);
  const raw = readNoFollow(entryPath);
  if (R.isFailure(raw)) return R.fail(raw.failure);
  if (raw.success._tag === "Missing") return miss();
  if (raw.success._tag === "Unsafe")
    return bad("unsafe-path", raw.success.message);
  return R.succeed(
    validateEntry(raw.success.text, cacheKey, expected, entryPath, input)
  );
};
export const verifyCachedReceipt = (
  input: LookupCachedReceiptInput
): R.Result<MerkleCacheVerifyResult, MerkleCacheStoreError> => {
  const t = targetOf(input);
  if (R.isFailure(t)) return R.fail(t.failure);
  const [cacheKey] = t.success;
  return R.map(getCachedReceipt(input), (r) => {
    if (r._tag === "Hit")
      return {
        ok: true,
        status: "hit",
        cacheKey: r.entry.key.cacheKey,
        entryPath: r.entryPath,
        entry: r.entry,
        reason: null,
      };
    if (r._tag === "Miss")
      return {
        ok: false,
        status: "miss",
        cacheKey: r.cacheKey,
        entryPath: r.entryPath,
        entry: null,
        reason: "cache miss",
      };
    return {
      ok: false,
      status: "tampered",
      cacheKey,
      entryPath: r.entryPath,
      entry: null,
      reason: `${r.reason}: ${r.message}`,
    };
  });
};

const encCache = S.encodeEffect(S.fromJsonString(CacheReport));
const finishCache = (
  rep: CacheReport,
  json: boolean,
  exitCode: number
): E.Effect<CliResult, Sh.ProofseamCliError> =>
  json
    ? encCache(rep).pipe(
        E.mapBoth({
          onFailure: (e) => cf("encode", String(e)),
          onSuccess: (output) => ({ output, exitCode, cache: rep }),
        })
      )
    : E.succeed({ output: renderCache(rep), exitCode, cache: rep });
const readJsonIn = E.fnUntraced(function* (
  input: string | undefined,
  allowStdin: boolean
) {
  if (!allowStdin && (input === undefined || input === "-"))
    return yield* cf("usage", "Input file path is required");
  const raw = yield* Sh.readGateInput(input);
  if (R.isFailure(raw)) return yield* cf("io", raw.failure);
  const p = Sh.decJson(raw.success);
  if (R.isFailure(p))
    return yield* cf("schema", `Invalid JSON: ${p.failure.message}`);
  return p.success;
});
const readKeyDag = E.fnUntraced(function* (
  input: string | undefined,
  allowStdin: boolean
) {
  const raw = yield* readJsonIn(input, allowStdin);
  const dec = decodeMerkleCacheKeyInput(raw);
  if (R.isFailure(dec)) return yield* cf("schema", dec.failure.message);
  const key = computeKey(dec.success);
  if (R.isFailure(key))
    return yield* cf("dag", formatMerkleDagError(key.failure));
  return key.success;
});
const readKeyFile = E.fnUntraced(function* (filePath: string) {
  const json = yield* readJsonIn(filePath, false);
  if (
    Sh.isRec(json) &&
    json["tool"] === "proofseam" &&
    json["command"] === "cache" &&
    json["action"] === "key"
  ) {
    const rep = S.decodeUnknownResult(CacheReport)(json, Sh.STRICT);
    if (R.isFailure(rep) || rep.success.key === null)
      return yield* cf(
        "schema",
        `Invalid cache key report: ${R.isFailure(rep) ? rep.failure.message : "missing key"}`
      );
    return rep.success.key;
  }
  const dec = decodeMerkleCacheKey(json);
  if (R.isFailure(dec)) return yield* cf("schema", dec.failure.message);
  return dec.success;
});
export const readHmacOption = E.suspend(
  (): E.Effect<ReceiptHmacOption, Sh.ProofseamCliError> =>
    Cfg.option(Cfg.String(RECEIPT_HMAC_KEY_ENV)).pipe(
      E.provideService(
        CP.ConfigProvider,
        CP.fromEnv({ preserveEmptyStrings: true })
      ),
      E.mapBoth({
        onFailure: () => cf("config", `Unreadable ${RECEIPT_HMAC_KEY_ENV}`),
        onSuccess: O.match({
          onNone: () => ({}),
          onSome: (hmacKey) => ({ hmacKey }),
        }),
      })
    )
);
export const executeCache = (cfg: {
  readonly action: O.Option<string>;
  readonly inputArg: O.Option<string>;
  readonly inputFlag: O.Option<string>;
  readonly key: O.Option<string>;
  readonly dag: O.Option<string>;
  readonly cacheKey: O.Option<string>;
  readonly receipt: O.Option<string>;
  readonly cacheDir: O.Option<string>;
  readonly json: boolean;
}) =>
  E.gen(function* () {
    const g = O.getOrUndefined;
    const u = (m: string) => cf("usage", `${m}\n${CACHE_USAGE}`);
    const decAct = S.decodeUnknownResult(CacheAction)(g(cfg.action));
    if (R.isFailure(decAct))
      return yield* u("cache needs a subcommand (key|put|get|verify)");
    const action = decAct.success;
    const [inFlag, inPos, keyFile, dagFile, cacheKey, recFile, dirFlag] = [
      g(cfg.inputFlag),
      g(cfg.inputArg),
      g(cfg.key),
      g(cfg.dag),
      g(cfg.cacheKey),
      g(cfg.receipt),
      g(cfg.cacheDir),
    ];
    const done = (a: CacheAction, patch: Partial<CacheReport>, code: number) =>
      finishCache(mkRep(a, patch), cfg.json, code);
    if (action === "key") {
      if (
        A.some(
          [keyFile, dagFile, cacheKey, recFile, dirFlag],
          (v) => v !== undefined
        )
      )
        return yield* u("Unexpected flag for cache key");
      if (inFlag !== undefined && inPos !== undefined)
        return yield* cf("usage", "Use either INPUT or --input, not both");
      const key = yield* readKeyDag(inFlag ?? inPos, true);
      return yield* done("key", { ok: true, key }, 0);
    }
    if (inPos !== undefined || inFlag !== undefined)
      return yield* u(`Unexpected input argument for cache ${action}`);
    const cacheDir = dirFlag ?? DEFAULT_MERKLE_CACHE_DIR;
    const hmac = yield* readHmacOption;
    if (action === "put") {
      if (cacheKey !== undefined)
        return yield* u("cache put does not accept --cache-key");
      if ((keyFile === undefined) === (dagFile === undefined))
        return yield* u("cache put needs exactly one of --key or --dag");
      if (recFile === undefined)
        return yield* u("cache put needs --receipt PATH");
      const key =
        keyFile !== undefined
          ? yield* readKeyFile(keyFile)
          : yield* readKeyDag(dagFile, false);
      const recRaw = yield* readJsonIn(recFile, false);
      const rec = decodeVerificationReceipt(recRaw);
      if (R.isFailure(rec)) return yield* cf("schema", rec.failure.message);
      const st = putCachedReceipt({
        cacheDir,
        key,
        receipt: rec.success,
        ...hmac,
      });
      if (R.isFailure(st)) return yield* mapErr(st.failure, false);
      const { entry, entryPath } = st.success;
      return yield* done(
        "put",
        { ok: true, cacheDir, entryPath, key: entry.key, entry },
        0
      );
    }
    if (recFile !== undefined)
      return yield* u(`cache ${action} does not accept --receipt`);
    if (
      A.filter([keyFile, dagFile, cacheKey], (v) => v !== undefined).length !==
      1
    )
      return yield* u("Specify exactly one of --key, --dag, or --cache-key");
    let key: C.MerkleCacheKey | null = null;
    if (keyFile !== undefined) key = yield* readKeyFile(keyFile);
    else if (dagFile !== undefined) key = yield* readKeyDag(dagFile, false);
    const lookup: LookupCachedReceiptInput =
      key !== null
        ? { cacheDir, key, ...hmac }
        : { cacheDir, cacheKey: cacheKey ?? "", ...hmac };
    const res = verifyCachedReceipt(lookup);
    if (R.isFailure(res)) return yield* mapErr(res.failure, true);
    const v = res.success;
    const hit =
      action === "get" && v.status === "tampered" ? null : v.status === "hit";
    return yield* done(
      action,
      {
        ok: v.ok,
        hit,
        status: v.status,
        cacheDir,
        entryPath: v.entryPath,
        key: v.entry?.key ?? key,
        entry: v.entry,
        reason: v.reason,
      },
      v.ok ? 0 : 2
    );
  });
