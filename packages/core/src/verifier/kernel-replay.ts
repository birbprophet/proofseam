import { Buffer } from "node:buffer";
import { createHmac, timingSafeEqual } from "node:crypto";

import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  KernelReplayProvenance,
  type KernelReplayMemGuard,
  type KernelReplaySandbox,
} from "./types.ts";

const HMAC_PREFIX = "hmac-sha256:";
const SEALED_REPLAYS = new WeakMap<KernelReplayProvenance, C.Sha256Digest>();

const kernelReplayPayloadDigest = (
  p: Omit<KernelReplayProvenance, "hmacSha256">
): C.Sha256Digest =>
  C.sha256Digest(
    C.canonicalJson([
      "proofseam:kernel-replay/1",
      p.schemaVersion,
      p.backend,
      p.moduleName,
      p.specHash,
      p.toolchain,
      p.sandbox,
      p.memGuard,
      p.receiptDigest,
      p.replayDigest,
    ])
  );

const sealKernelReplay = (
  p: KernelReplayProvenance
): KernelReplayProvenance => {
  const frozen = Object.freeze({ ...p });
  SEALED_REPLAYS.set(frozen, kernelReplayPayloadDigest(frozen));
  return frozen;
};

export const isSealedKernelReplay = (p: KernelReplayProvenance): boolean => {
  const expected = SEALED_REPLAYS.get(p);
  return expected !== undefined && expected === kernelReplayPayloadDigest(p);
};

export const buildSealedKernelReplay = ({
  receipt,
  sandbox,
  memGuard,
  transcriptParts,
}: {
  readonly receipt: C.VerificationReceipt;
  readonly sandbox: KernelReplaySandbox;
  readonly memGuard: KernelReplayMemGuard;
  readonly transcriptParts: ReadonlyArray<string>;
}): KernelReplayProvenance | undefined => {
  if (!Schema.is(C.Sha256Digest)(receipt.specHash)) return undefined;
  const receiptDigest = C.receiptDigest(receipt);
  const replayDigest = C.sha256Digest(
    C.canonicalJson([
      "proofseam:kernel-replay-transcript/1",
      receipt.backend,
      receipt.toolchain,
      receipt.moduleName,
      receipt.specHash,
      sandbox,
      memGuard,
      ...transcriptParts,
    ])
  );
  return sealKernelReplay({
    schemaVersion: "kernel-replay/1",
    backend: receipt.backend,
    moduleName: receipt.moduleName,
    specHash: receipt.specHash,
    toolchain: receipt.toolchain,
    sandbox,
    memGuard,
    receiptDigest,
    replayDigest,
  });
};

const usableKey = (key: Uint8Array): Uint8Array | undefined =>
  key.some((byte) => byte !== 0) ? key : undefined;

const normalizeKey = (secret: string | Uint8Array): Uint8Array | undefined => {
  if (typeof secret === "string")
    return Str.trim(secret).length > 0 && secret.isWellFormed()
      ? usableKey(Buffer.from(secret, "utf8"))
      : undefined;
  return secret instanceof Uint8Array ? usableKey(secret) : undefined;
};

const computeHmacBytes = (p: KernelReplayProvenance, key: Uint8Array): Buffer =>
  createHmac("sha256", key).update(kernelReplayPayloadDigest(p)).digest();

export type KernelReplayHmacError =
  | "invalid-provenance"
  | "empty-hmac-key"
  | "missing-hmac"
  | "hmac-mismatch";

export const signKernelReplayProvenance = ({
  provenance,
  secret,
}: {
  readonly provenance: KernelReplayProvenance;
  readonly secret: string | Uint8Array;
}): Result.Result<
  KernelReplayProvenance,
  "invalid-provenance" | "empty-hmac-key"
> => {
  const key = normalizeKey(secret);
  if (key === undefined) return Result.fail("empty-hmac-key");
  const decoded = Schema.decodeResult(KernelReplayProvenance)(provenance, {
    onExcessProperty: "error",
  });
  if (Result.isFailure(decoded)) return Result.fail("invalid-provenance");
  const p = decoded.success;
  const hmacSha256: C.HmacSha256Tag = `${HMAC_PREFIX}${computeHmacBytes(p, key).toString("hex")}`;
  return Result.succeed({ ...p, hmacSha256 });
};

export const verifyKernelReplayProvenance = ({
  provenance,
  secret,
}: {
  readonly provenance: unknown;
  readonly secret: string | Uint8Array;
}): Result.Result<KernelReplayProvenance, KernelReplayHmacError> => {
  const key = normalizeKey(secret);
  if (key === undefined) return Result.fail("empty-hmac-key");
  const decoded = Schema.decodeUnknownResult(KernelReplayProvenance)(
    provenance,
    { onExcessProperty: "error" }
  );
  if (Result.isFailure(decoded)) return Result.fail("invalid-provenance");
  const p = decoded.success;
  if (p.hmacSha256 === undefined) return Result.fail("missing-hmac");
  const actual = computeHmacBytes(p, key);
  const expected = Buffer.from(
    Str.slice(HMAC_PREFIX.length)(p.hmacSha256),
    "hex"
  );
  if (
    actual.byteLength !== expected.byteLength ||
    !timingSafeEqual(actual, expected)
  )
    return Result.fail("hmac-mismatch");
  return Result.succeed(p);
};
