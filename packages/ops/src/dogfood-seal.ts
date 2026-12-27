import { randomBytes } from "node:crypto";
import { join } from "node:path";

import { writeFileAtomic } from "@milkenjoyer/lint/fs-atomic";
import { CacheReport, runCli } from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as ConfigProvider from "effect/ConfigProvider";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

const KEY_ENV = "PROOFSEAM_RECEIPT_HMAC_KEY";
const encodeKey = Schema.encodeEffect(Schema.fromJsonString(C.MerkleCacheKey));
const encodeReceipt = Schema.encodeEffect(
  Schema.fromJsonString(C.VerificationReceipt)
);

export const newReceiptKey = (): string => randomBytes(32).toString("hex");

export const sealDerived = (input: {
  readonly receipt: C.VerificationReceipt;
  readonly patch: C.DeriveReceiptInput["patch"];
  readonly secret: string;
}): Result.Result<C.VerificationReceipt, string> =>
  Result.flatMap(C.signReceiptHmac(input.receipt, input.secret), (parent) =>
    C.deriveReceipt({ parent, patch: input.patch, secret: input.secret })
  );

export const kernelCacheKey = (
  receipt: C.VerificationReceipt
): Result.Result<C.MerkleCacheKey, string> => {
  const parts = [
    "proofseam:merkle-cache/1",
    receipt.moduleName,
    "module",
    receipt.specHash,
    receipt.toolchain,
    receipt.backend,
    receipt.toolchain,
    ...(receipt.policy === undefined
      ? []
      : [`policy=${receipt.policy.policyDigest}`]),
  ];
  return Result.mapError(
    Schema.decodeResult(C.MerkleCacheKey)({
      schemaVersion: "merkle-cache/1",
      targetId: receipt.moduleName,
      targetKind: "module",
      closureHash: receipt.specHash,
      pin: {
        toolchain: receipt.toolchain,
        backend: receipt.backend,
        kernelVersion: receipt.toolchain,
      },
      ...(receipt.policy === undefined
        ? {}
        : { policyDigest: receipt.policy.policyDigest }),
      cacheKey: C.sha256Digest(
        Arr.join(
          Arr.map(parts, (p) => `${String(p.length)}:${p},`),
          ""
        )
      ),
    }),
    (e) => `${receipt.moduleName}: ${e.message}`
  );
};

const setKey = (value: string | undefined) => {
  if (value === undefined) delete process.env[KEY_ENV];
  else process.env[KEY_ENV] = value;
};
const readKey = Effect.suspend(() =>
  Config.option(Config.String(KEY_ENV)).pipe(
    Effect.provideService(
      ConfigProvider.ConfigProvider,
      ConfigProvider.fromEnv({ preserveEmptyStrings: true })
    ),
    Effect.map(Option.getOrUndefined)
  )
);
const withKey = <A, E, R>(secret: string, use: Effect.Effect<A, E, R>) =>
  Effect.acquireUseRelease(
    Effect.tap(readKey, () => Effect.sync(() => setKey(secret))),
    () => use,
    (previous) => Effect.sync(() => setKey(previous))
  );

export const judgeReadBack = (input: {
  readonly stored: CacheReport;
  readonly foreign: CacheReport;
  readonly receipt: C.VerificationReceipt;
  readonly secret: string;
}): Result.Result<C.VerificationReceipt, string> => {
  const { stored, foreign, receipt, secret } = input;
  const refuse = (reason: string) =>
    Result.fail(`${receipt.moduleName}: ${reason}`);
  if (stored.status !== "hit" || stored.entry === null)
    return refuse(`sealed receipt was not read back: ${stored.reason ?? ""}`);
  if (
    foreign.status !== "tampered" ||
    !Str.startsWith("hmac-rejected: ")(foreign.reason ?? "")
  )
    return refuse("cache accepted a receipt under a foreign key");
  const verified = C.verifyReceiptHmac(stored.entry.receipt, secret);
  if (Result.isFailure(verified)) return refuse(verified.failure);
  return C.receiptDigest(verified.success) === C.receiptDigest(receipt)
    ? Result.succeed(verified.success)
    : refuse("sealed receipt changed in the cache");
};

export const roundTripReceipts = (input: {
  readonly receipts: ReadonlyArray<C.VerificationReceipt>;
  readonly secret: string;
  readonly dir: string;
}) =>
  Effect.forEach(
    input.receipts,
    (receipt, index) =>
      Effect.gen(function* () {
        const key = yield* Effect.fromResult(kernelCacheKey(receipt));
        const files = {
          key: join(input.dir, `${String(index)}.key.json`),
          receipt: join(input.dir, `${String(index)}.receipt.json`),
        };
        const [keyJson, receiptJson] = yield* Effect.all(
          [encodeKey(key), encodeReceipt(receipt)],
          { concurrency: 1 }
        ).pipe(Effect.mapError((e) => `${receipt.moduleName}: ${e.message}`));
        yield* Effect.all(
          [
            writeFileAtomic(files.key, keyJson),
            writeFileAtomic(files.receipt, receiptJson),
          ],
          { concurrency: 1, discard: true }
        ).pipe(Effect.mapError((e) => `${receipt.moduleName}: ${e.message}`));
        const cache = (
          secret: string,
          action: string,
          extra: ReadonlyArray<string>
        ) =>
          withKey(
            secret,
            runCli([
              "cache",
              action,
              "--key",
              files.key,
              "--cache-dir",
              join(input.dir, "cache"),
              "--json",
              ...extra,
            ])
          ).pipe(
            Effect.flatMap((r) =>
              Schema.decodeEffect(Schema.fromJsonString(CacheReport))(r.output)
            ),
            Effect.mapError((e) => `${receipt.moduleName}: ${e.message}`)
          );
        yield* cache(input.secret, "put", ["--receipt", files.receipt]);
        const stored = yield* cache(input.secret, "get", []);
        const foreign = yield* cache(newReceiptKey(), "get", []);
        return yield* Effect.fromResult(
          judgeReadBack({ stored, foreign, receipt, secret: input.secret })
        );
      }),
    { concurrency: 1 }
  );
