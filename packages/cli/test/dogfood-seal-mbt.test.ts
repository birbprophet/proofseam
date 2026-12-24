import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import {
  judgeReadBack,
  kernelCacheKey,
  newReceiptKey,
  roundTripReceipts,
  sealDerived,
} from "../scripts/dogfood-seal.ts";
import type { CacheReport } from "../src/index.ts";

const TIMEOUT = 60_000;
const KEY_ENV = "PROOFSEAM_RECEIPT_HMAC_KEY";

const settled = <A, E>(result: Result.Result<A, E>): A =>
  Result.isFailure(result)
    ? assert.fail(`unexpected failure: ${JSON.stringify(result.failure)}`)
    : result.success;

const receiptOf = (salt: number, index: number): C.VerificationReceipt => ({
  moduleName: `proofseam.m${String(index)}`,
  specHash: C.sha256Digest(`${String(salt)} ${String(index)}`),
  backend: "lean4",
  toolchain: "lean",
  tcbLoc: 1 + (salt % 50),
  deBruijnBudgetLoc: 2_200,
  theoremCount: 1,
  claims: [{ name: "t", status: "proven", evidence: "kernel" }],
  mode: "strict",
});

const withDir = <A, E, R>(use: (dir: string) => Effect.Effect<A, E, R>) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-dogfood-seal-"))
      )
    ),
    use,
    (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

const FAULTS = {
  none: (r) => r,
  unsigned: ({ hmacSha256: _tag, ...r }) => r,
  foreign: (r) => settled(C.signReceiptHmac(r, newReceiptKey())),
  tampered: (r) => ({ ...r, theoremCount: r.theoremCount + 1 }),
  unhashed: (r) => ({ ...r, specHash: "spec" }),
} as const satisfies Record<
  string,
  (r: C.VerificationReceipt) => C.VerificationReceipt
>;
const FAULT_KEYS = [
  "none",
  "unsigned",
  "foreign",
  "tampered",
  "unhashed",
] as const satisfies ReadonlyArray<keyof typeof FAULTS>;
const REASONS: Readonly<Record<(typeof FAULT_KEYS)[number], string>> = {
  none: "",
  unsigned: "missing-hmac",
  foreign: "hmac-mismatch",
  tampered: "hmac-mismatch",
  unhashed: "closureHash",
};

it.effect(
  "returns only receipts that the cache stored and authenticated under this run's key",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x232_0003,
        runs: 40,
        gen: (t) => ({
          fault: t.pick(FAULT_KEYS) ?? "none",
          count: t.int(1, 3),
          at: t.int(0, 2),
          salt: t.int(0, 0xffff),
          outer: t.int(0, 1) === 1,
        }),
        prop: ({ fault, count, at, salt, outer }) =>
          withDir((dir) =>
            Effect.gen(function* () {
              seen.add(fault);
              const secret = newReceiptKey();
              assert.match(secret, /^[0-9a-f]{64}$/u);
              assert.notStrictEqual(secret, newReceiptKey());
              const sealed = Arr.makeBy(count, (index) =>
                settled(
                  sealDerived({
                    receipt: receiptOf(salt, index),
                    patch: { tcbLoc: 7 },
                    secret,
                  })
                )
              );
              for (const receipt of sealed) {
                assert.strictEqual(receipt.tcbLoc, 7);
                assert.deepStrictEqual(
                  settled(C.verifyReceiptHmac(receipt, secret)),
                  receipt
                );
              }
              const receipts = Arr.map(sealed, (r, i) =>
                i === at % count ? FAULTS[fault](r) : r
              );
              const previous = process.env[KEY_ENV];
              if (outer) process.env[KEY_ENV] = "outer";
              const result = yield* Effect.result(
                roundTripReceipts({ receipts, secret, dir })
              );
              const after = process.env[KEY_ENV];
              if (previous === undefined) delete process.env[KEY_ENV];
              else process.env[KEY_ENV] = previous;
              assert.strictEqual(after, outer ? "outer" : previous);
              if (fault === "none") {
                assert.deepStrictEqual(settled(result), sealed);
                return;
              }
              assert.isTrue(Result.isFailure(result), fault);
              if (Result.isSuccess(result)) return;
              assert.include(result.failure, REASONS[fault], fault);
              assert.notInclude(result.failure, secret);
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...FAULT_KEYS]);
    }).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

const READ_FAULTS = [
  "none",
  "missed",
  "entryless",
  "unsignedEntry",
  "swappedEntry",
  "foreignHit",
  "foreignMiss",
  "foreignCorrupt",
] as const;

it.effect(
  "refuses a cache that loses, swaps, or fails to authenticate a receipt",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x232_0004,
        runs: 200,
        gen: (t) => ({
          fault: t.pick(READ_FAULTS) ?? "none",
          salt: t.int(0, 0xffff),
        }),
        prop: ({ fault, salt }) =>
          Effect.sync(() => {
            seen.add(fault);
            const secret = newReceiptKey();
            const sign = (r: C.VerificationReceipt) =>
              settled(C.signReceiptHmac(r, secret));
            const receipt = sign(receiptOf(salt, 0));
            const kept = {
              unsignedEntry: receiptOf(salt, 0),
              swappedEntry: sign({ ...receiptOf(salt, 0), tcbLoc: 99 }),
            };
            const entry = {
              schemaVersion: "merkle-cache-entry/1",
              key: settled(kernelCacheKey(receipt)),
              receipt:
                fault === "unsignedEntry" || fault === "swappedEntry"
                  ? kept[fault]
                  : receipt,
              entryHash: C.sha256Digest("entry"),
            } as const;
            const report: CacheReport = {
              tool: "proofseam",
              command: "cache",
              action: "get",
              ok: true,
              hit: true,
              status: "hit",
              cacheDir: null,
              entryPath: null,
              key: null,
              entry,
              reason: null,
            };
            const refusal: CacheReport = {
              ...report,
              ok: false,
              status: "tampered",
              entry: null,
              reason:
                fault === "foreignCorrupt"
                  ? "corrupt-json: bad"
                  : "hmac-rejected: bad",
            };
            const foreign = {
              foreignHit: report,
              foreignMiss: { ...refusal, status: "miss" as const },
            };
            const result = judgeReadBack({
              stored: {
                ...report,
                ...(fault === "missed" ? { status: "miss" as const } : {}),
                ...(fault === "entryless" ? { entry: null } : {}),
              },
              foreign:
                fault === "foreignHit" || fault === "foreignMiss"
                  ? foreign[fault]
                  : refusal,
              receipt,
              secret,
            });
            assert.strictEqual(Result.isSuccess(result), fault === "none");
            if (Result.isSuccess(result))
              assert.deepStrictEqual(result.success, receipt);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...READ_FAULTS]);
    }),
  TIMEOUT
);
