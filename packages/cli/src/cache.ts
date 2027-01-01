import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as Cfg from "effect/Config";
import * as CP from "effect/ConfigProvider";
import * as E from "effect/Effect";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import {
  ancErr,
  CACHE_USAGE,
  CacheAction,
  cacheEntryPath,
  cacheFsOps,
  computeMerkleCacheEntryHash,
  decodeMerkleCacheKey,
  decodeVerificationReceipt,
  DEFAULT_MERKLE_CACHE_DIR,
  hexOf,
  lstat,
  MERKLE_CACHE_ENTRY_SCHEMA_VERSION,
  MerkleCacheInvalidReason,
  type MerkleCacheStoreError,
  RawEnv,
  readNoFollow,
  RECEIPT_HMAC_KEY_ENV,
  type ReceiptHmacOption,
  tryFs,
} from "./cache-fs.ts";
import type { CliResult } from "./cli-commands.ts";
import * as Sh from "./cli-shared.ts";

export {
  CACHE_USAGE,
  CacheAction,
  cacheEntryPath,
  computeKey,
  computeMerkleCacheEntryHash,
  decodeMerkleCacheKey,
  decodeMerkleCacheKeyInput,
  decodeVerificationReceipt,
  DEFAULT_MERKLE_CACHE_DIR,
  formatMerkleDagError,
  MERKLE_CACHE_ENTRY_SCHEMA_VERSION,
  MerkleCacheInvalidReason,
  MerkleCacheKeyInput,
  MerkleCacheStoreError,
  MerkleCacheStoreErrorCode,
} from "./cache-fs.ts";

const { cf, keyDiff, mapErr, publish, readJsonIn, readKeyDag, sf, statErr } =
  cacheFsOps;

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

const keyErr = ({ hmacKey }: ReceiptHmacOption) =>
  hmacKey === undefined || C.isUsableHmacKey(hmacKey)
    ? undefined
    : "Receipt HMAC key is blank or malformed";

const tagErr = (r: C.VerificationReceipt, { hmacKey }: ReceiptHmacOption) => {
  if (hmacKey === undefined) return undefined;
  const v = C.verifyReceiptHmac(r, hmacKey);
  return R.isFailure(v) ? `Receipt HMAC rejected: ${v.failure}` : undefined;
};

const encEntry = S.encodeSync(S.fromJsonString(MerkleReceiptCacheEntry));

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
