import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { buildCheckSnapshot } from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/test/exhaustive.ts";
import * as K from "../src/cache.ts";

const SECRET = "watch-hmac-secret";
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
const RECEIPTS = {
  valid: signed,
  missing: base,
  foreignKey: settled(C.signReceiptHmac(base, `${SECRET}-x`)),
  tampered: { ...signed, tcbLoc: 11 },
  malformed: { ...base, hmacSha256: "hmac-sha256:00" },
} as const satisfies Record<string, C.VerificationReceipt>;
const KINDS = [
  "valid",
  "missing",
  "foreignKey",
  "tampered",
  "malformed",
] as const satisfies ReadonlyArray<keyof typeof RECEIPTS>;
const KEYS = {
  none: undefined,
  active: SECRET,
  empty: "",
  blank: " ",
} as const;
const KEY_MODES = ["none", "active", "empty", "blank"] as const;
const PLACES = [
  "entry",
  "misnamed",
  "wrong-digest",
  "linked-entry",
  "linked-dir",
  "corrupt",
  "absent",
] as const;

const showsHit = (i: {
  readonly kind: (typeof KINDS)[number];
  readonly mode: (typeof KEY_MODES)[number];
  readonly place: (typeof PLACES)[number];
}) => {
  if (i.place !== "entry" || i.kind === "malformed") return false;
  return i.mode === "none" || (i.mode === "active" && i.kind === "valid");
};

const setKeyEnv = (value: string | undefined) => {
  if (value === undefined) delete process.env[KEY_ENV];
  else process.env[KEY_ENV] = value;
};
const withDir = <A, E, R>(use: (dir: string) => Effect.Effect<A, E, R>) =>
  Effect.acquireUseRelease(
    Effect.sync(() => ({
      dir: fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-watch-hmac-"))
      ),
      previous: process.env[KEY_ENV],
    })),
    ({ dir }) => use(dir),
    ({ dir, previous }) =>
      Effect.sync(() => {
        setKeyEnv(previous);
        fs.rmSync(dir, { recursive: true, force: true });
      })
  );

const plant = (
  dir: string,
  receipt: C.VerificationReceipt,
  place: (typeof PLACES)[number]
) => {
  const real = path.join(dir, place === "linked-dir" ? "real" : "cache");
  const cacheDir = path.join(dir, "cache");
  fs.mkdirSync(real);
  if (place === "linked-dir") fs.symlinkSync(real, cacheDir);
  const hex = Str.slice("sha256:".length)(key.cacheKey);
  const text = JSON.stringify({
    schemaVersion: K.MERKLE_CACHE_ENTRY_SCHEMA_VERSION,
    key,
    receipt,
    entryHash: K.computeMerkleCacheEntryHash(key, receipt),
  });
  const entry = path.join(real, `${hex}.json`);
  if (place === "misnamed")
    fs.writeFileSync(path.join(real, `copy-${hex}.json`), text);
  else if (place === "wrong-digest")
    fs.writeFileSync(path.join(real, `${Str.repeat(64)("a")}.json`), text);
  else if (place === "linked-entry") {
    fs.writeFileSync(path.join(dir, "outside"), text);
    fs.symlinkSync(path.join(dir, "outside"), entry);
  } else if (place === "corrupt")
    fs.writeFileSync(entry, Str.slice(0, -2)(text));
  else if (place !== "absent") fs.writeFileSync(entry, text);
  return cacheDir;
};

it.effect(
  "shows a cached hit only for an entry that lookup accepts under the active key",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { kind: KINDS, mode: KEY_MODES, place: PLACES },
        prop: ({ kind, mode, place }) =>
          withDir((dir) =>
            Effect.sync(() => {
              const cacheDir = plant(dir, RECEIPTS[kind], place);
              setKeyEnv(KEYS[mode]);
              const { cache } = buildCheckSnapshot({
                cwd: dir,
                cacheDir,
                report: {
                  tool: "proofseam",
                  command: "check",
                  mode: "gate",
                  config: "proofseam.json",
                  ok: true,
                  ran: ["verifier"],
                  skipped: [],
                  tiers: [
                    {
                      tier: "verifier",
                      ok: true,
                      exitCode: 0,
                      summary: "ok",
                      report: [base],
                    },
                  ],
                },
              });
              const hit = showsHit({ kind, mode, place });
              const label = `${kind} ${mode} ${place}`;
              assert.strictEqual(cache.hits, hit ? 1 : 0, label);
              assert.strictEqual(cache.misses, hit ? 0 : 1, label);
              assert.deepStrictEqual(
                cache.entries,
                [
                  {
                    target: "Mod",
                    status: hit ? "hit" : "miss",
                    digest: hit ? key.cacheKey : base.specHash,
                  },
                ],
                label
              );
            })
          ),
      });
      assert.strictEqual(verdict.runs, 140);
    }),
  60_000
);
