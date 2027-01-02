import * as C from "@proofseam/core/contract";
import * as Clock from "effect/Clock";
import * as E from "effect/Effect";
import * as R from "effect/Result";

import { DEFAULT_ARTIFACT_CACHE_DIR } from "../seam-artifact-cache.ts";
import {
  readConfinedRawBytes,
  type SeamCommandExecutor,
} from "../seam-runner-exec.ts";

export const DEFAULT_SEAM_MANIFEST_FILE = "proofseam.seams.json";

export const SEAM_RUN_USAGE = `proofseam seam-run [--manifest PATH] [--cwd DIR] [--base-dir DIR] [--changed PATH]...
  [--cache-dir DIR] [--jobs N] [--seam-timeout-ms MS] [--total-timeout-ms MS]
  [--full] [--no-cache] [--json]
Runs incremental symbol-anchored seam checks in parallel with content-addressed CoW
.olean/WASM artifact caching, fail-fast declarative build-artifact preconditions,
and per-seam / total wall-clock caps.
--manifest defaults to ${DEFAULT_SEAM_MANIFEST_FILE}.
--cache-dir defaults to ${DEFAULT_ARTIFACT_CACHE_DIR}.
--base-dir enables exact base-vs-head symbol-closure diffing that survives file splits
without over-selecting unrelated seams.
--changed PATH scopes execution to seams affected by PATH (repeatable or comma-separated).
Fails closed (exit 2) on incomplete import graphs, unresolved/ambiguous anchors, failed
build preconditions, cache corruption or digest mismatch, or wall-clock cap timeouts.
Exit 0 when all selected seams pass or hit cache, 1 on usage/IO/config error, 2 on failure.`;

export interface RunSeamRunnerInput {
  readonly cwd: string;
  readonly manifestPath?: string | undefined;
  readonly manifest?: C.SeamRunnerManifest | undefined;
  readonly baseDir?: string | undefined;
  readonly changedFiles?: ReadonlyArray<string> | undefined;
  readonly fullRun?: boolean | undefined;
  readonly cacheDir?: string | undefined;
  readonly noCache?: boolean | undefined;
  readonly concurrency?: number | undefined;
  readonly seamTimeoutMs?: number | undefined;
  readonly totalTimeoutMs?: number | undefined;
  readonly hmacKey?: string | Uint8Array | undefined;
  readonly headFiles?: ReadonlyMap<string, string> | undefined;
  readonly baseFiles?: ReadonlyMap<string, string> | undefined;
  readonly executor?: SeamCommandExecutor | undefined;
}

export interface SeamRunState {
  readonly outcome: C.SeamExecOutcome;
  readonly artifactBundleDigest: C.Sha256Digest | null;
}

export const elapsedSinceMs = (startNs: bigint): E.Effect<number> =>
  E.map(Clock.monotonicTimeNanos, (nowNs) => {
    const delta = nowNs - startNs;
    if (delta <= 0n) return 0;
    return Number((delta + 999_999n) / 1_000_000n);
  });

export const validateProducedArtifactsNoCache = (input: {
  readonly cwd: string;
  readonly artifacts: ReadonlyArray<C.SeamArtifactSpec>;
}): R.Result<ReadonlyArray<C.CachedArtifactRecord>, string> => {
  const records: Array<C.CachedArtifactRecord> = [];
  for (const art of input.artifacts) {
    const bytesRes = readConfinedRawBytes({
      cwd: input.cwd,
      relPath: art.relPath,
    });
    if (R.isFailure(bytesRes))
      return R.fail(
        `Produced artifact invalid (${art.relPath}): ${bytesRes.failure}`
      );
    const magic = C.validateArtifactMagicBytes({
      kind: art.kind,
      bytes: bytesRes.success,
    });
    if (R.isFailure(magic))
      return R.fail(
        `Produced artifact invalid (${art.relPath}): ${magic.failure.message}`
      );
    records.push({
      relPath: art.relPath,
      kind: art.kind,
      sizeBytes: bytesRes.success.byteLength,
      sha256: C.sha256Digest(bytesRes.success),
    });
  }
  return R.succeed(records);
};
