import { Buffer } from "node:buffer";
import { createHmac, timingSafeEqual } from "node:crypto";

import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  KernelReplayProvenance,
  type KernelReplayMemGuard,
  type KernelReplaySandbox,
  type LeanAuditReport,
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
      p.evidenceDigest,
    ])
  );

export type LeanAuditEvidence = Omit<LeanAuditReport, "kernelReplay">;

export const auditEvidenceDigest = (a: LeanAuditEvidence): C.Sha256Digest =>
  C.sha256Digest(
    C.canonicalJson([
      "proofseam:audit-evidence/1",
      C.receiptDigest(a.receipt),
      { ...a.metrics },
      a.parameterLaunderingTheorems,
      Arr.map(a.compiledDefs, (d) => ({
        ...d,
        copyStatus: { ...d.copyStatus },
      })),
      Arr.map(a.vacuity, (v) => [
        v.name,
        v.hypothesisCount,
        v.status,
        v.witnessTheorem ?? null,
      ]),
      a.vacuousTheorems,
      a.moduleSourceHash ?? null,
      a.elaboratedDefs === undefined
        ? null
        : Arr.map(a.elaboratedDefs, (d) => ({ ...d })),
      a.elaboratedTheorems === undefined
        ? null
        : Arr.map(a.elaboratedTheorems, (t) => ({
            ...t,
            isAuxiliary: t.isAuxiliary === true,
          })),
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
  evidence,
  sandbox,
  memGuard,
  transcriptParts,
}: {
  readonly evidence: LeanAuditEvidence;
  readonly sandbox: KernelReplaySandbox;
  readonly memGuard: KernelReplayMemGuard;
  readonly transcriptParts: ReadonlyArray<string>;
}): KernelReplayProvenance | undefined => {
  const { receipt } = evidence;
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
    evidenceDigest: auditEvidenceDigest(evidence),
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

const hmacBytes = (payload: C.Sha256Digest, key: Uint8Array): Buffer =>
  createHmac("sha256", key).update(payload).digest();

const computeHmacBytes = (p: KernelReplayProvenance, key: Uint8Array): Buffer =>
  hmacBytes(kernelReplayPayloadDigest(p), key);

const matchesHmac = (actual: Buffer, tag: C.HmacSha256Tag): boolean => {
  const expected = Buffer.from(Str.slice(HMAC_PREFIX.length)(tag), "hex");
  return (
    actual.byteLength === expected.byteLength &&
    timingSafeEqual(actual, expected)
  );
};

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
  if (!matchesHmac(computeHmacBytes(p, key), p.hmacSha256))
    return Result.fail("hmac-mismatch");
  return Result.succeed(p);
};

export interface GateEvidenceScope {
  readonly moduleName: string;
  readonly specHash: C.Sha256Digest;
}

const SEALED_EVIDENCE = new WeakMap<object, C.Sha256Digest>();
const isJson = Schema.is(Schema.Json);

const gateEvidenceDigest = (
  scope: GateEvidenceScope,
  evidence: unknown
): C.Sha256Digest | undefined =>
  isJson(evidence)
    ? C.sha256Digest(
        C.canonicalJson([
          "proofseam:gate-evidence/1",
          scope.moduleName,
          scope.specHash,
          evidence,
        ])
      )
    : undefined;

export const sealGateEvidence = <A extends object>({
  scope,
  evidence,
}: {
  readonly scope: GateEvidenceScope;
  readonly evidence: A;
}): A => {
  const frozen = Object.freeze({ ...evidence });
  const digest = gateEvidenceDigest(scope, frozen);
  if (digest !== undefined) SEALED_EVIDENCE.set(frozen, digest);
  return frozen;
};

export const isSealedGateEvidence = ({
  scope,
  evidence,
}: {
  readonly scope: GateEvidenceScope;
  readonly evidence: object;
}): boolean => {
  const sealed = SEALED_EVIDENCE.get(evidence);
  return sealed !== undefined && sealed === gateEvidenceDigest(scope, evidence);
};

export const signGateEvidence = ({
  scope,
  evidence,
  secret,
}: {
  readonly scope: GateEvidenceScope;
  readonly evidence: ReadonlyArray<object>;
  readonly secret: string | Uint8Array;
}): Result.Result<C.HmacSha256Tag, "invalid-provenance" | "empty-hmac-key"> => {
  const key = normalizeKey(secret);
  if (key === undefined) return Result.fail("empty-hmac-key");
  const digest = gateEvidenceDigest(scope, evidence);
  return digest === undefined
    ? Result.fail("invalid-provenance")
    : Result.succeed(`${HMAC_PREFIX}${hmacBytes(digest, key).toString("hex")}`);
};

export const verifyGateEvidence = ({
  scope,
  evidence,
  hmacSha256,
  secret,
}: {
  readonly scope: GateEvidenceScope;
  readonly evidence: ReadonlyArray<object>;
  readonly hmacSha256: C.HmacSha256Tag | undefined;
  readonly secret: string | Uint8Array | undefined;
}): boolean => {
  if (secret === undefined || !Schema.is(C.HmacSha256Tag)(hmacSha256))
    return false;
  const key = normalizeKey(secret);
  const digest = gateEvidenceDigest(scope, evidence);
  return (
    key !== undefined &&
    digest !== undefined &&
    matchesHmac(hmacBytes(digest, key), hmacSha256)
  );
};
