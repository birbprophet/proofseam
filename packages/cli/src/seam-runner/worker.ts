import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as Def from "effect/Deferred";
import * as E from "effect/Effect";
import * as N from "effect/Number";
import * as R from "effect/Result";
import type * as Sem from "effect/Semaphore";

import {
  lookupAndRestoreSeamArtifacts,
  storeSeamArtifacts,
} from "../seam-artifact-cache.ts";
import {
  readConfinedRawBytes,
  type SeamCommandExecutor,
} from "../seam-runner-exec.ts";
import {
  elapsedSinceMs,
  type SeamRunState,
  validateProducedArtifactsNoCache,
} from "./support.ts";

const mkState = (
  outcome: C.SeamExecOutcome,
  artifactBundleDigest: C.Sha256Digest | null = null
): SeamRunState => ({ outcome, artifactBundleDigest });

export interface SeamWorkerContext {
  readonly cwd: string;
  readonly manifest: C.SeamRunnerManifest;
  readonly headFiles: ReadonlyMap<string, string>;
  readonly byId: ReadonlyMap<string, C.SeamDefinition>;
  readonly entryById: ReadonlyMap<string, C.SeamScopeEntry>;
  readonly preDigestsByPath: ReadonlyMap<string, C.Sha256Digest>;
  readonly defaultSeamCapMs: number;
  readonly totalWallClockCapMs: number;
  readonly startNs: bigint;
  readonly cacheDir: string;
  readonly noCache: boolean;
  readonly hmacKey: string | Uint8Array | undefined;
  readonly executor: SeamCommandExecutor;
  readonly sem: Sem.Semaphore;
  readonly deferreds: ReadonlyMap<string, Def.Deferred<SeamRunState>>;
}

export const createSeamWorker = (
  ctx: SeamWorkerContext
): ((seamId: string) => E.Effect<SeamRunState>) => {
  const {
    cwd,
    manifest,
    headFiles,
    byId,
    entryById,
    preDigestsByPath,
    defaultSeamCapMs,
    totalWallClockCapMs,
    startNs,
    cacheDir,
    noCache,
    hmacKey,
    executor,
    sem,
    deferreds,
  } = ctx;
  const runOneSeam = (seamId: string): E.Effect<SeamRunState> =>
    E.gen(function* () {
      const seam = byId.get(seamId);
      const entry = entryById.get(seamId);
      if (seam === undefined || entry === undefined) {
        return mkState({
          seamId,
          kind: "contract",
          status: "failed",
          ok: false,
          cacheStatus: "skipped",
          materializationMode: "none",
          cacheKey: null,
          elapsedMs: 0,
          wallClockCapMs: defaultSeamCapMs,
          exitCode: null,
          timedOut: false,
          message: `Internal error: unknown seam ${seamId}`,
          reasons: [],
        });
      }
      const capMs = seam.wallClockCapMs ?? defaultSeamCapMs;
      const upstreamDigests: Array<{
        readonly seamId: string;
        readonly sha256: C.Sha256Digest;
      }> = [];
      for (const depId of seam.dependsOn ?? []) {
        const depDef = deferreds.get(depId);
        if (depDef === undefined) continue;
        const depState = yield* Def.await(depDef);
        if (!depState.outcome.ok) {
          return mkState({
            seamId,
            kind: seam.kind,
            status: "failed",
            ok: false,
            cacheStatus: "skipped",
            materializationMode: "none",
            cacheKey: null,
            elapsedMs: 0,
            wallClockCapMs: capMs,
            exitCode: null,
            timedOut: false,
            message: `Upstream seam ${depId} failed (${depState.outcome.status})`,
            reasons: entry.reasons,
          });
        }
        if (depState.artifactBundleDigest !== null) {
          upstreamDigests.push({
            seamId: depId,
            sha256: depState.artifactBundleDigest,
          });
        }
      }
      const inputHashes: Array<{
        readonly path: string;
        readonly sha256: C.Sha256Digest;
      }> = [];
      const seenInputPaths = new Set<string>();
      const addInputHash = (p: string, digest: C.Sha256Digest) => {
        if (seenInputPaths.has(p)) return;
        seenInputPaths.add(p);
        inputHashes.push({ path: p, sha256: digest });
      };
      const trackedInputs = C.sortStrings([
        ...entry.transitiveFiles,
        ...(manifest.globalInvalidators ?? []),
        ...(seam.cache?.extraInputs ?? []),
      ]);
      for (const f of trackedInputs) {
        const mem = headFiles.get(f);
        if (mem !== undefined) {
          addInputHash(f, C.sha256Digest(mem));
        } else {
          const raw = readConfinedRawBytes({ cwd, relPath: f });
          if (R.isFailure(raw)) {
            return mkState({
              seamId,
              kind: seam.kind,
              status: "failed",
              ok: false,
              cacheStatus: "skipped",
              materializationMode: "none",
              cacheKey: null,
              elapsedMs: 0,
              wallClockCapMs: capMs,
              exitCode: null,
              timedOut: false,
              message: `Input unreadable for ${seamId} (${f}): ${raw.failure}`,
              reasons: entry.reasons,
            });
          }
          addInputHash(f, C.sha256Digest(raw.success));
        }
      }
      for (const [prePath, preDigest] of preDigestsByPath) {
        addInputHash(`precondition:${prePath}`, preDigest);
      }
      const computed = C.computeSeamArtifactCacheKey({
        seamId,
        kind: seam.kind,
        toolchain: seam.cache?.toolchain ?? {},
        flags: seam.cache?.flags ?? [],
        argv: seam.command ?? [],
        inputs: inputHashes,
        dependencyArtifactDigests: upstreamDigests,
        artifactPaths: A.map(seam.artifacts ?? [], (a) => a.relPath),
      });
      const seamStartNs = yield* Clock.monotonicTimeNanos;
      const remainingBefore =
        totalWallClockCapMs - (yield* elapsedSinceMs(startNs));
      if (remainingBefore <= 0) {
        return mkState({
          seamId,
          kind: seam.kind,
          status: "budget-exceeded",
          ok: false,
          cacheStatus: "skipped",
          materializationMode: "none",
          cacheKey: computed.cacheKey,
          elapsedMs: 0,
          wallClockCapMs: capMs,
          exitCode: null,
          timedOut: true,
          message: `Total incremental wall-clock budget (${String(totalWallClockCapMs)}ms) exhausted before starting ${seamId}`,
          reasons: entry.reasons,
        });
      }
      if (!noCache) {
        const lookup = lookupAndRestoreSeamArtifacts({
          cacheDir,
          cwd,
          expectedCacheKey: computed.cacheKey,
          expectedInputDigest: computed.inputDigest,
          expectedSeamId: seamId,
          expectedArtifacts: seam.artifacts ?? [],
          hmacKey,
        });
        if (R.isFailure(lookup)) {
          return mkState({
            seamId,
            kind: seam.kind,
            status: "cache-corrupted",
            ok: false,
            cacheStatus: "corrupted",
            materializationMode: "none",
            cacheKey: computed.cacheKey,
            elapsedMs: yield* elapsedSinceMs(seamStartNs),
            wallClockCapMs: capMs,
            exitCode: null,
            timedOut: false,
            message: `Cache error: ${lookup.failure.message}`,
            reasons: entry.reasons,
          });
        }
        if (lookup.success._tag === "Corrupted") {
          return mkState({
            seamId,
            kind: seam.kind,
            status: "cache-corrupted",
            ok: false,
            cacheStatus: "corrupted",
            materializationMode: "none",
            cacheKey: computed.cacheKey,
            elapsedMs: yield* elapsedSinceMs(seamStartNs),
            wallClockCapMs: capMs,
            exitCode: null,
            timedOut: false,
            message: `Cache corrupted (${lookup.success.reason}): ${lookup.success.message}`,
            reasons: entry.reasons,
          });
        }
        if (lookup.success._tag === "Hit") {
          return mkState(
            {
              seamId,
              kind: seam.kind,
              status: "cached",
              ok: true,
              cacheStatus: "hit",
              materializationMode: lookup.success.materializationMode,
              cacheKey: computed.cacheKey,
              elapsedMs: yield* elapsedSinceMs(seamStartNs),
              wallClockCapMs: capMs,
              exitCode: 0,
              timedOut: false,
              message: `Cache hit (${lookup.success.materializationMode}, ${String(lookup.success.restoredPaths.length)} artifacts)`,
              reasons: entry.reasons,
            },
            C.combineArtifactDigests(lookup.success.entry.artifacts)
          );
        }
      }
      return yield* sem.withPermits(1)(
        E.gen(function* () {
          const rem = totalWallClockCapMs - (yield* elapsedSinceMs(startNs));
          if (rem <= 0) {
            return mkState({
              seamId,
              kind: seam.kind,
              status: "budget-exceeded",
              ok: false,
              cacheStatus: noCache ? "bypassed" : "miss",
              materializationMode: "none",
              cacheKey: computed.cacheKey,
              elapsedMs: yield* elapsedSinceMs(seamStartNs),
              wallClockCapMs: capMs,
              exitCode: null,
              timedOut: true,
              message: `Total incremental wall-clock budget (${String(totalWallClockCapMs)}ms) exhausted`,
              reasons: entry.reasons,
            });
          }
          const effectiveCapMs = N.clamp(Math.min(capMs, rem), {
            minimum: 1,
            maximum: capMs,
          });
          const argv = seam.command ?? [];
          if (argv.length === 0) {
            return mkState({
              seamId,
              kind: seam.kind,
              status: "failed",
              ok: false,
              cacheStatus: noCache ? "bypassed" : "miss",
              materializationMode: "none",
              cacheKey: computed.cacheKey,
              elapsedMs: yield* elapsedSinceMs(seamStartNs),
              wallClockCapMs: capMs,
              exitCode: null,
              timedOut: false,
              message: `Seam ${seamId} has no command configured`,
              reasons: entry.reasons,
            });
          }
          const execRes = yield* executor({
            seam,
            argv,
            cwd,
            timeoutMs: effectiveCapMs,
          });
          if (execRes.timedOut) {
            return mkState({
              seamId,
              kind: seam.kind,
              status: "timed-out",
              ok: false,
              cacheStatus: noCache ? "bypassed" : "miss",
              materializationMode: "none",
              cacheKey: computed.cacheKey,
              elapsedMs: execRes.elapsedMs,
              wallClockCapMs: capMs,
              exitCode: null,
              timedOut: true,
              message:
                execRes.output === ""
                  ? `Seam ${seamId} timed out after ${String(effectiveCapMs)}ms`
                  : execRes.output,
              reasons: entry.reasons,
            });
          }
          if (execRes.exitCode !== 0) {
            return mkState({
              seamId,
              kind: seam.kind,
              status: "failed",
              ok: false,
              cacheStatus: noCache ? "bypassed" : "miss",
              materializationMode: "none",
              cacheKey: computed.cacheKey,
              elapsedMs: execRes.elapsedMs,
              wallClockCapMs: capMs,
              exitCode: execRes.exitCode,
              timedOut: false,
              message:
                execRes.output === ""
                  ? `Seam ${seamId} exited with code ${String(execRes.exitCode)}`
                  : execRes.output,
              reasons: entry.reasons,
            });
          }
          if (noCache) {
            const validNoCache = validateProducedArtifactsNoCache({
              cwd,
              artifacts: seam.artifacts ?? [],
            });
            if (R.isFailure(validNoCache)) {
              return mkState({
                seamId,
                kind: seam.kind,
                status: "failed",
                ok: false,
                cacheStatus: "bypassed",
                materializationMode: "none",
                cacheKey: computed.cacheKey,
                elapsedMs: execRes.elapsedMs,
                wallClockCapMs: capMs,
                exitCode: 0,
                timedOut: false,
                message: validNoCache.failure,
                reasons: entry.reasons,
              });
            }
            return mkState(
              {
                seamId,
                kind: seam.kind,
                status: "passed",
                ok: true,
                cacheStatus: "bypassed",
                materializationMode: "none",
                cacheKey: computed.cacheKey,
                elapsedMs: execRes.elapsedMs,
                wallClockCapMs: capMs,
                exitCode: 0,
                timedOut: false,
                message: execRes.output === "" ? "passed" : execRes.output,
                reasons: entry.reasons,
              },
              C.combineArtifactDigests(validNoCache.success)
            );
          }
          const stored = storeSeamArtifacts({
            cacheDir,
            cwd,
            cacheKey: computed.cacheKey,
            inputDigest: computed.inputDigest,
            seamId,
            kind: seam.kind,
            artifacts: seam.artifacts ?? [],
            hmacKey,
          });
          if (R.isFailure(stored)) {
            const isCorrupt = stored.failure.code === "corrupted";
            return mkState({
              seamId,
              kind: seam.kind,
              status: isCorrupt ? "cache-corrupted" : "failed",
              ok: false,
              cacheStatus: isCorrupt ? "corrupted" : "miss",
              materializationMode: "none",
              cacheKey: computed.cacheKey,
              elapsedMs: execRes.elapsedMs,
              wallClockCapMs: capMs,
              exitCode: 0,
              timedOut: false,
              message: stored.failure.message,
              reasons: entry.reasons,
            });
          }
          return mkState(
            {
              seamId,
              kind: seam.kind,
              status: "passed",
              ok: true,
              cacheStatus: "miss",
              materializationMode: "none",
              cacheKey: computed.cacheKey,
              elapsedMs: execRes.elapsedMs,
              wallClockCapMs: capMs,
              exitCode: 0,
              timedOut: false,
              message:
                execRes.output === "" ? "passed (cached)" : execRes.output,
              reasons: entry.reasons,
            },
            C.combineArtifactDigests(stored.success.entry.artifacts)
          );
        })
      );
    });
  return runOneSeam;
};
