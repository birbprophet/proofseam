import { Buffer } from "node:buffer";
import { createHmac, timingSafeEqual } from "node:crypto";

import { dual } from "effect/Function";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { strict } from "../text.ts";
import { receiptDigest } from "./digest.ts";
import {
  VerificationReceipt,
  HmacSha256Tag,
  HMAC_PREFIX,
} from "./verification.ts";

export type ReceiptHmacError =
  | "invalid-receipt"
  | "empty-hmac-key"
  | "missing-hmac"
  | "hmac-mismatch";
type HmacSecret = string | Uint8Array;
const usableHmacKey = (key: Uint8Array): Uint8Array | undefined =>
  key.some((byte) => byte !== 0) ? key : undefined;
const normalizeHmacKey = (secret: HmacSecret): Uint8Array | undefined => {
  if (typeof secret === "string")
    return Str.trim(secret).length > 0 && secret.isWellFormed()
      ? usableHmacKey(Buffer.from(secret, "utf8"))
      : undefined;
  return secret instanceof Uint8Array ? usableHmacKey(secret) : undefined;
};
export const isUsableHmacKey = (secret: HmacSecret): boolean =>
  normalizeHmacKey(secret) !== undefined;
const computeReceiptHmacBytes = (
  r: VerificationReceipt,
  key: Uint8Array
): Buffer => createHmac("sha256", key).update(receiptDigest(r)).digest();
type ReceiptHmacSigned = Result.Result<
  VerificationReceipt,
  "invalid-receipt" | "empty-hmac-key"
>;
type ReceiptHmacVerified = Result.Result<VerificationReceipt, ReceiptHmacError>;
export const signReceiptHmac: {
  (secret: HmacSecret): (receipt: VerificationReceipt) => ReceiptHmacSigned;
  (receipt: VerificationReceipt, secret: HmacSecret): ReceiptHmacSigned;
} = dual(
  2,
  (receipt: VerificationReceipt, secret: HmacSecret): ReceiptHmacSigned => {
    const key = normalizeHmacKey(secret);
    if (key === undefined) return Result.fail("empty-hmac-key");
    const decoded = S.decodeResult(VerificationReceipt)(receipt, strict);
    if (Result.isFailure(decoded)) return Result.fail("invalid-receipt");
    const r = decoded.success;
    const hex = computeReceiptHmacBytes(r, key).toString("hex");
    const hmacSha256: HmacSha256Tag = `${HMAC_PREFIX}${hex}`;
    return Result.succeed({ ...r, hmacSha256 });
  }
);
export const verifyReceiptHmac: {
  (secret: HmacSecret): (receipt: unknown) => ReceiptHmacVerified;
  (receipt: unknown, secret: HmacSecret): ReceiptHmacVerified;
} = dual(2, (receipt: unknown, secret: HmacSecret): ReceiptHmacVerified => {
  const key = normalizeHmacKey(secret);
  if (key === undefined) return Result.fail("empty-hmac-key");
  const decoded = S.decodeUnknownResult(VerificationReceipt)(receipt, strict);
  if (Result.isFailure(decoded)) return Result.fail("invalid-receipt");
  const r = decoded.success;
  if (r.hmacSha256 === undefined) return Result.fail("missing-hmac");
  const actual = computeReceiptHmacBytes(r, key);
  const expected = Buffer.from(
    Str.slice(HMAC_PREFIX.length)(r.hmacSha256),
    "hex"
  );
  if (
    actual.byteLength !== expected.byteLength ||
    !timingSafeEqual(actual, expected)
  )
    return Result.fail("hmac-mismatch");
  return Result.succeed(r);
});
export interface DeriveReceiptInput {
  readonly parent: VerificationReceipt;
  readonly patch: Partial<Omit<VerificationReceipt, "hmacSha256">>;
  readonly secret?: HmacSecret;
}
export const deriveReceipt = (
  input: DeriveReceiptInput
): ReceiptHmacVerified => {
  const { parent, patch, secret } = input;
  const base =
    secret === undefined
      ? Result.succeed(parent)
      : verifyReceiptHmac(parent, secret);
  if (Result.isFailure(base)) return Result.fail(base.failure);
  const { hmacSha256: _, ...unsigned } = { ...base.success, ...patch };
  if (secret !== undefined) return signReceiptHmac(unsigned, secret);
  return Result.mapError(
    S.decodeResult(VerificationReceipt)(unsigned, strict),
    () => "invalid-receipt" as const
  );
};
