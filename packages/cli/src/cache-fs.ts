import { randomBytes } from "node:crypto";
import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import { dual } from "effect/Function";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import * as Sh from "./cli-shared.ts";

export const MERKLE_CACHE_ENTRY_SCHEMA_VERSION =
  "merkle-cache-entry/1" as const;
export const DEFAULT_MERKLE_CACHE_DIR = ".proofseam-cache/merkle";
export const RECEIPT_HMAC_KEY_ENV = "PROOFSEAM_RECEIPT_HMAC_KEY";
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
export const lstat = (p: string) => fs.lstatSync(p, { throwIfNoEntry: false });
const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });
export const tryFs = <X>(f: () => X) => R.try({ try: f, catch: (e) => e });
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

export const RawEnv = S.Struct({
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

export interface ReceiptHmacOption {
  readonly hmacKey?: string | Uint8Array;
}

export const CacheAction = S.Literals(["key", "put", "get", "verify"]);
export type CacheAction = typeof CacheAction.Type;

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

export const hexOf = (k: string) => {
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

export const ancErr = (dir: string) => {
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

type ReadRes =
  | { readonly _tag: "Ok"; readonly text: string }
  | { readonly _tag: "Missing" }
  | { readonly _tag: "Unsafe"; readonly message: string };

export const readNoFollow = (
  p: string
): R.Result<ReadRes, MerkleCacheStoreError> => {
  let fd: number | undefined;
  const raw = tryFs(() => {
    fd = fs.openSync(p, fs.constants.O_RDONLY | fs.constants.O_NOFOLLOW);
    return fs.fstatSync(fd).isFile()
      ? { _tag: "Ok" as const, text: Sh.readUtf8Strict(fd) }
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

export const cacheFsOps = {
  cf,
  sf,
  statErr,
  mapErr: (e: MerkleCacheStoreError, asUsage: boolean) => {
    if (e.code === "unsafe-path")
      return cf(asUsage ? "usage" : "io", e.message);
    return cf(e.code, e.message);
  },
  keyDiff: (a: C.MerkleCacheKey, b: C.MerkleCacheKey) => {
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
  },
  publish: (dir: string, target: string, hex: string, body: string) => {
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
      for (let o = 0; o < buf.length; )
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
  },
  readJsonIn,
  readKeyDag,
};
