import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/test/exhaustive.ts";
import * as K from "../src/cache.ts";

const SECRET = "cache-hmac-secret";
const KEY_ENV = "PROOFSEAM_RECEIPT_HMAC_KEY";

const settled = <A, E>(result: Result.Result<A, E>): A =>
  Result.isFailure(result)
    ? assert.fail(`unexpected failure: ${String(result.failure)}`)
    : result.success;

const key = settled(
  K.computeKey(
    Schema.decodeSync(K.MerkleCacheKeyInput)({
      nodes: [
        {
          id: "Mod",
          kind: "module",
          contentHash: C.sha256Digest("content"),
          deps: [],
        },
      ],
      targetId: "Mod",
      pin: { toolchain: "tc", backend: "lean4", kernelVersion: "1" },
    })
  )
);

const base: C.VerificationReceipt = {
  moduleName: "Mod",
  specHash: key.closureHash,
  backend: "lean4",
  toolchain: "tc",
  tcbLoc: 10,
  deBruijnBudgetLoc: 2_200,
  theoremCount: 1,
  claims: [{ name: "Mod.t", status: "proven", evidence: "kernel" }],
  mode: "strict",
};
const signed = settled(C.signReceiptHmac(base, SECRET));
const tag = signed.hmacSha256 ?? "";
const lastFlipped = `${Str.slice(0, -1)(tag)}${Str.endsWith("0")(tag) ? "1" : "0"}`;

const RECEIPTS = {
  valid: signed,
  missing: base,
  foreignKey: settled(C.signReceiptHmac(base, `${SECRET}-x`)),
  flipped: { ...base, hmacSha256: lastFlipped },
  tampered: { ...signed, tcbLoc: 11 },
  truncated: { ...base, hmacSha256: Str.slice(0, -2)(tag) },
  extended: { ...base, hmacSha256: `${tag}zz` },
} as const satisfies Record<string, C.VerificationReceipt>;
const KINDS = [
  "valid",
  "missing",
  "foreignKey",
  "flipped",
  "tampered",
  "truncated",
  "extended",
] as const satisfies ReadonlyArray<keyof typeof RECEIPTS>;
const KEYS = {
  none: undefined,
  active: SECRET,
  empty: "",
  blank: "  ",
} as const;
const KEY_MODES = ["none", "active", "empty", "blank"] as const;

const expectedLookup = (
  kind: (typeof KINDS)[number],
  mode: (typeof KEY_MODES)[number]
) => {
  if (mode === "empty" || mode === "blank") return "refused";
  if (kind === "truncated" || kind === "extended") return "invalid-entry";
  return mode === "none" || kind === "valid" ? "hit" : "hmac-rejected";
};

const withDir = <A, E, R>(use: (dir: string) => Effect.Effect<A, E, R>) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-cache-hmac-"))
      )
    ),
    use,
    (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

const setKeyEnv = (value: string | undefined) => {
  if (value === undefined) delete process.env[KEY_ENV];
  else process.env[KEY_ENV] = value;
};
const withKeyEnv = <A, E, R>(
  value: string | undefined,
  use: Effect.Effect<A, E, R>
) =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      const previous = process.env[KEY_ENV];
      setKeyEnv(value);
      return previous;
    }),
    () => use,
    (previous) => Effect.sync(() => setKeyEnv(previous))
  );

const entryFile = (cacheDir: string) =>
  settled(K.cacheEntryPath(cacheDir, key.cacheKey));
const plant = (cacheDir: string, receipt: C.VerificationReceipt) =>
  fs.writeFileSync(
    entryFile(cacheDir),
    JSON.stringify({
      schemaVersion: K.MERKLE_CACHE_ENTRY_SCHEMA_VERSION,
      key,
      receipt,
      entryHash: K.computeMerkleCacheEntryHash(key, receipt),
    })
  );

const cli = (
  action: "put" | "get" | "verify",
  cacheDir: string,
  files?: { readonly key: string; readonly receipt?: string }
) =>
  K.executeCache({
    action: Option.some(action),
    inputArg: Option.none(),
    inputFlag: Option.none(),
    key: Option.fromUndefinedOr(files?.key),
    dag: Option.none(),
    cacheKey: files === undefined ? Option.some(key.cacheKey) : Option.none(),
    receipt: Option.fromUndefinedOr(files?.receipt),
    cacheDir: Option.some(cacheDir),
    json: false,
  }).pipe(Effect.result, Effect.provide(NodeServices.layer));

describe("Merkle receipt cache HMAC MBT", () => {
  it.effect(
    "lookups verify the receipt tag whenever a key is active",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            kind: KINDS,
            mode: KEY_MODES,
            stored: [true, false],
            by: ["key", "cacheKey"],
          },
          prop: ({ kind, mode, stored, by }) =>
            withDir((cacheDir) =>
              Effect.gen(function* () {
                if (stored) plant(cacheDir, RECEIPTS[kind]);
                const keyFile = path.join(cacheDir, "key.json");
                fs.writeFileSync(keyFile, JSON.stringify(key));
                const files = by === "key" ? { key: keyFile } : undefined;
                const hmacKey = KEYS[mode];
                const hmac = hmacKey === undefined ? {} : { hmacKey };
                const lookup: K.LookupCachedReceiptInput =
                  by === "key"
                    ? { cacheDir, key, ...hmac }
                    : { cacheDir, cacheKey: key.cacheKey, ...hmac };
                const found = K.getCachedReceipt(lookup);
                const checked = K.verifyCachedReceipt(lookup);
                const runs = yield* withKeyEnv(
                  hmacKey,
                  Effect.all(
                    [
                      cli("get", cacheDir, files),
                      cli("verify", cacheDir, files),
                    ],
                    { concurrency: 1 }
                  )
                );
                const planted = expectedLookup(kind, mode);
                const expected =
                  stored || planted === "refused" ? planted : "miss";
                if (expected === "refused") {
                  for (const code of [
                    Result.isFailure(found) ? found.failure.code : "none",
                    Result.isFailure(checked) ? checked.failure.code : "none",
                  ])
                    assert.strictEqual(code, "schema");
                  for (const r of runs) assert.isTrue(Result.isFailure(r));
                  return;
                }
                const hit = settled(found);
                const report = settled(checked);
                assert.strictEqual(report.ok, expected === "hit");
                for (const r of runs) {
                  const run = settled(r);
                  assert.strictEqual(run.exitCode, expected === "hit" ? 0 : 2);
                  assert.notInclude(run.output, SECRET);
                }
                if (hit._tag === "Hit") {
                  assert.strictEqual(expected, "hit");
                  assert.deepStrictEqual(hit.entry.receipt, RECEIPTS[kind]);
                } else if (hit._tag === "Miss")
                  assert.strictEqual(expected, "miss");
                else {
                  assert.strictEqual(hit.reason, expected);
                  assert.strictEqual(report.status, "tampered");
                  assert.isNull(report.entry);
                }
              })
            ),
        });
        assert.strictEqual(verdict.runs, 112);
      }),
    60_000
  );

  it.effect(
    "stores refuse unauthenticated receipts and never adopt an unauthenticated entry",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            kind: KINDS,
            mode: KEY_MODES,
            existing: ["absent", "valid", "missing", "foreignKey"],
            via: ["library", "cli"],
          },
          prop: ({ kind, mode, existing, via }) =>
            withDir((dir) =>
              Effect.gen(function* () {
                const cacheDir = path.join(dir, "cache");
                fs.mkdirSync(cacheDir);
                if (existing !== "absent") plant(cacheDir, RECEIPTS[existing]);
                const target = entryFile(cacheDir);
                const read = () =>
                  fs.existsSync(target)
                    ? fs.readFileSync(target, "utf8")
                    : undefined;
                const before = read();
                const receipt = RECEIPTS[kind];
                const hmacKey = KEYS[mode];
                const files = {
                  key: path.join(dir, "key.json"),
                  receipt: path.join(dir, "receipt.json"),
                };
                fs.writeFileSync(files.key, JSON.stringify(key));
                fs.writeFileSync(files.receipt, JSON.stringify(receipt));
                const failure =
                  via === "cli"
                    ? yield* withKeyEnv(
                        hmacKey,
                        cli("put", cacheDir, files)
                      ).pipe(
                        Effect.map((r) =>
                          Result.isFailure(r) ? r.failure : undefined
                        )
                      )
                    : yield* Effect.sync(() => {
                        const r = K.putCachedReceipt({
                          cacheDir,
                          key,
                          receipt,
                          ...(hmacKey === undefined ? {} : { hmacKey }),
                        });
                        return Result.isFailure(r) ? r.failure : undefined;
                      });
                const lookup = expectedLookup(kind, mode);
                const authentic =
                  existing === "absent" ||
                  expectedLookup(existing, mode) === "hit";
                const samePayload =
                  existing === "absent" || kind !== "tampered";
                const code = () => {
                  if (lookup !== "hit") return "schema";
                  return authentic && samePayload ? undefined : "conflict";
                };
                assert.strictEqual(failure?.code, code());
                assert.notInclude(failure?.message ?? "", SECRET);
                if (existing !== "absent" || failure !== undefined)
                  assert.strictEqual(read(), before);
                else
                  assert.deepStrictEqual(
                    Result.map(
                      K.getCachedReceipt({
                        cacheDir,
                        key,
                        ...(hmacKey === undefined ? {} : { hmacKey }),
                      }),
                      (r) => (r._tag === "Hit" ? r.entry.receipt : r._tag)
                    ),
                    Result.succeed(receipt)
                  );
              })
            ),
        });
        assert.strictEqual(verdict.runs, 224);
      }),
    60_000
  );
});
