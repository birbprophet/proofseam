import { availableParallelism } from "node:os";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as Def from "effect/Deferred";
import * as E from "effect/Effect";
import * as N from "effect/Number";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Sem from "effect/Semaphore";
import * as T from "effect/String";

import { readHmacOption } from "./cache.ts";
import type { CliResult } from "./cli-commands.ts";
import * as Sh from "./cli-shared.ts";
import {
  DEFAULT_ARTIFACT_CACHE_DIR,
  lookupAndRestoreSeamArtifacts,
  storeSeamArtifacts,
} from "./seam-artifact-cache.ts";
import {
  checkBuildPreconditions,
  type PreconditionTarget,
} from "./seam-preconditions.ts";
import {
  collectWorkspaceSourceMap,
  readConfinedRawBytes,
  runSeamCommandWithCap,
  type SeamCommandExecutor,
} from "./seam-runner-exec.ts";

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

const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });

const parsePositiveInt = (
  flag: string,
  raw: string | undefined,
  min: number,
  max: number
): R.Result<number | undefined, string> => {
  if (raw === undefined) return R.succeed(undefined);
  if (!/^[1-9]\d*$/u.test(raw))
    return R.fail(
      `Invalid ${flag}: expected integer in ${String(min)}..${String(max)}, got ${raw}`
    );
  const n = Number(raw);
  if (!Number.isSafeInteger(n) || n < min || n > max)
    return R.fail(
      `Out-of-range ${flag}: expected ${String(min)}..${String(max)}, got ${raw}`
    );
  return R.succeed(n);
};

const parseChangedFlags = (
  raw: ReadonlyArray<string>
): R.Result<ReadonlyArray<string>, string> => {
  const out: Array<string> = [];
  for (const item of raw) {
    for (const part of T.split(",")(item)) {
      const trimmed = T.trim(part);
      if (trimmed === "") return R.fail("Empty path in --changed");
      if (!C.isSeamRepoPath(trimmed))
        return R.fail(`Invalid repo-relative path in --changed: ${trimmed}`);
      out.push(trimmed);
    }
  }
  return R.succeed(C.sortStrings(out));
};

const elapsedSinceMs = (startNs: bigint): E.Effect<number> =>
  E.map(Clock.monotonicTimeNanos, (nowNs) => {
    const delta = nowNs - startNs;
    if (delta <= 0n) return 0;
    return Number((delta + 999_999n) / 1_000_000n);
  });

const countOutcomes = (
  seams: ReadonlyArray<C.SeamExecOutcome>
): C.SeamRunnerCounts => {
  let selected = 0;
  let skipped = 0;
  let passed = 0;
  let cached = 0;
  let failed = 0;
  let timedOut = 0;
  let cacheCorrupted = 0;
  let preconditionFailed = 0;
  let budgetExceeded = 0;
  for (const s of seams) {
    if (s.status === "skipped") {
      skipped += 1;
      continue;
    }
    selected += 1;
    if (s.status === "passed") passed += 1;
    else if (s.status === "cached") cached += 1;
    else if (s.status === "failed") failed += 1;
    else if (s.status === "timed-out") timedOut += 1;
    else if (s.status === "cache-corrupted") cacheCorrupted += 1;
    else if (s.status === "precondition-failed") preconditionFailed += 1;
    else budgetExceeded += 1;
  }
  return {
    total: seams.length,
    selected,
    skipped,
    passed,
    cached,
    failed,
    timedOut,
    cacheCorrupted,
    preconditionFailed,
    budgetExceeded,
  };
};

const finalizeReport = (
  body: Omit<C.SeamRunnerReport, "reportDigest">
): C.SeamRunnerReport => ({
  ...body,
  reportDigest: C.computeSeamReportDigest(body),
});

const validateProducedArtifactsNoCache = (
  cwd: string,
  artifacts: ReadonlyArray<C.SeamArtifactSpec>
): R.Result<ReadonlyArray<C.CachedArtifactRecord>, string> => {
  const records: Array<C.CachedArtifactRecord> = [];
  for (const art of artifacts) {
    const bytesRes = readConfinedRawBytes({ cwd, relPath: art.relPath });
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

interface SeamRunState {
  readonly outcome: C.SeamExecOutcome;
  readonly artifactBundleDigest: C.Sha256Digest | null;
}

const mkState = (
  outcome: C.SeamExecOutcome,
  artifactBundleDigest: C.Sha256Digest | null = null
): SeamRunState => ({ outcome, artifactBundleDigest });

const skippedOutcome = (
  seamId: string,
  seam: C.SeamDefinition | undefined,
  defaultCapMs: number,
  reasons: ReadonlyArray<C.SeamSelectionReason>
): C.SeamExecOutcome => ({
  seamId,
  kind: seam?.kind ?? "contract",
  status: "skipped",
  ok: true,
  cacheStatus: "skipped",
  materializationMode: "none",
  cacheKey: null,
  elapsedMs: 0,
  wallClockCapMs: seam?.wallClockCapMs ?? defaultCapMs,
  exitCode: null,
  timedOut: false,
  message: "unchanged seam skipped",
  reasons,
});

const resolveCacheDirPath = (cwd: string, raw: string | undefined): string => {
  if (raw === undefined) return path.join(cwd, DEFAULT_ARTIFACT_CACHE_DIR);
  return path.isAbsolute(raw) ? raw : path.resolve(cwd, raw);
};

const deriveBaseDirChangedFiles = (input: {
  readonly cwd: string;
  readonly baseDir: string;
  readonly manifest: C.SeamRunnerManifest;
  readonly headFiles: ReadonlyMap<string, string>;
  readonly baseFiles: ReadonlyMap<string, string>;
}): ReadonlyArray<string> | undefined => {
  const trackedNonSource = C.sortStrings([
    ...(input.manifest.globalInvalidators ?? []),
    ...A.flatMap(input.manifest.seams, (s) => [
      ...(s.extraFiles ?? []),
      ...(s.cache?.extraInputs ?? []),
    ]),
  ]);
  const changedNonSource: Array<string> = [];
  for (const rel of trackedNonSource) {
    if (input.headFiles.has(rel) || input.baseFiles.has(rel)) continue;
    const headBytes = readConfinedRawBytes({ cwd: input.cwd, relPath: rel });
    const baseBytes = readConfinedRawBytes({
      cwd: input.baseDir,
      relPath: rel,
    });
    if (R.isFailure(headBytes) || R.isFailure(baseBytes)) {
      changedNonSource.push(rel);
      continue;
    }
    if (
      C.sha256Digest(headBytes.success) !== C.sha256Digest(baseBytes.success)
    ) {
      changedNonSource.push(rel);
    }
  }
  if (changedNonSource.length === 0) return undefined;
  const allSource = C.sortStrings([
    ...input.baseFiles.keys(),
    ...input.headFiles.keys(),
  ]);
  const changedSource = A.filter(
    allSource,
    (f) => input.baseFiles.get(f) !== input.headFiles.get(f)
  );
  return C.sortStrings([...changedSource, ...changedNonSource]);
};

export const runSeamRunner = E.fn("Proofseam.runSeamRunner")(function* (
  input: RunSeamRunnerInput
): E.fn.Return<C.SeamRunnerReport, Sh.ProofseamCliError> {
  const startNs = yield* Clock.monotonicTimeNanos;
  const verifiedCwd = Sh.verifyUnlinkedPath({
    targetPath: path.resolve(input.cwd),
    kind: "directory",
    label: "Seam runner cwd",
  });
  if (R.isFailure(verifiedCwd)) return yield* cf("io", verifiedCwd.failure);
  const cwd = verifiedCwd.success;
  let manifest: C.SeamRunnerManifest;
  if (input.manifest !== undefined) {
    const dec = C.decodeSeamRunnerManifest(input.manifest);
    if (R.isFailure(dec)) return yield* cf("config", dec.failure);
    manifest = dec.success;
  } else {
    const rel = input.manifestPath ?? DEFAULT_SEAM_MANIFEST_FILE;
    const rawRes = readConfinedRawBytes({ cwd, relPath: rel });
    if (R.isFailure(rawRes)) return yield* cf("config", rawRes.failure);
    const textRes = Sh.decodeStrictUtf8({ bytes: rawRes.success, label: rel });
    if (R.isFailure(textRes)) return yield* cf("config", textRes.failure);
    const dec = C.decodeSeamRunnerManifestJson(textRes.success);
    if (R.isFailure(dec))
      return yield* cf(
        "config",
        `Invalid seam manifest ${rel}: ${dec.failure}`
      );
    manifest = dec.success;
  }
  const defaultSeamCapMs =
    input.seamTimeoutMs ??
    manifest.defaultWallClockCapMs ??
    C.DEFAULT_SEAM_WALL_CLOCK_CAP_MS;
  const totalWallClockCapMs =
    input.totalTimeoutMs ??
    manifest.totalWallClockCapMs ??
    C.DEFAULT_TOTAL_WALL_CLOCK_CAP_MS;
  const defaultConc = N.clamp(availableParallelism(), {
    minimum: 1,
    maximum: 4,
  });
  const concurrency = N.clamp(
    input.concurrency ?? manifest.concurrency ?? defaultConc,
    { minimum: 1, maximum: C.MAX_SEAM_CONCURRENCY }
  );
  const headFiles =
    input.headFiles ??
    (yield* E.fromResult(
      R.mapError(collectWorkspaceSourceMap(cwd), (m) => cf("io", m))
    ));
  let baseFiles = input.baseFiles;
  const resolvedBaseDir =
    input.baseDir === undefined ? undefined : path.resolve(input.baseDir);
  if (baseFiles === undefined && resolvedBaseDir !== undefined) {
    baseFiles = yield* E.fromResult(
      R.mapError(collectWorkspaceSourceMap(resolvedBaseDir), (m) => cf("io", m))
    );
  }
  const isIncremental =
    input.fullRun !== true &&
    (input.changedFiles !== undefined || baseFiles !== undefined);
  const mode = isIncremental ? ("incremental" as const) : ("full" as const);
  const effectiveChangedFiles =
    input.changedFiles ??
    (baseFiles !== undefined &&
    resolvedBaseDir !== undefined &&
    input.baseFiles === undefined
      ? deriveBaseDirChangedFiles({
          cwd,
          baseDir: resolvedBaseDir,
          manifest,
          headFiles,
          baseFiles,
        })
      : undefined);
  const scope = C.scopeChangedSeams({
    manifest,
    headFiles,
    baseFiles,
    changedFiles: effectiveChangedFiles,
    fullRun: !isIncremental,
  });
  if (!scope.ok) {
    const outcomes: ReadonlyArray<C.SeamExecOutcome> = A.map(
      manifest.seams,
      (s) => ({
        seamId: s.id,
        kind: s.kind,
        status: "failed",
        ok: false,
        cacheStatus: "skipped",
        materializationMode: "none",
        cacheKey: null,
        elapsedMs: 0,
        wallClockCapMs: s.wallClockCapMs ?? defaultSeamCapMs,
        exitCode: null,
        timedOut: false,
        message: "scoping failed closed due to incomplete graph",
        reasons: [],
      })
    );
    return finalizeReport({
      tool: "proofseam",
      command: "seam-run",
      schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
      ok: false,
      mode,
      concurrency,
      totalElapsedMs: yield* elapsedSinceMs(startNs),
      totalWallClockCapMs,
      totalBudgetExceeded: false,
      scope,
      preconditions: [],
      seams: outcomes,
      counts: countOutcomes(outcomes),
    });
  }
  const byId = new Map(A.map(manifest.seams, (s) => [s.id, s] as const));
  const entryById = new Map(
    A.map(scope.entries, (e) => [e.seamId, e] as const)
  );
  const selectedSet = new Set(scope.selectedSeams);
  const preTargets: Array<PreconditionTarget> = [
    ...A.map(manifest.preconditions ?? [], (precondition) => ({
      seamId: null,
      precondition,
    })),
    ...A.flatMap(scope.selectedSeams, (id) => {
      const seam = byId.get(id);
      return A.map(seam?.preconditions ?? [], (precondition) => ({
        seamId: id,
        precondition,
      }));
    }),
  ];
  const preCheck = checkBuildPreconditions({ cwd, targets: preTargets });
  if (!preCheck.ok) {
    const failedGlobal = A.filter(
      preCheck.results,
      (r) => !r.ok && r.seamId === null
    );
    const outcomes: ReadonlyArray<C.SeamExecOutcome> = A.map(
      scope.entries,
      (entry) => {
        const seam = byId.get(entry.seamId);
        if (!selectedSet.has(entry.seamId))
          return skippedOutcome(
            entry.seamId,
            seam,
            defaultSeamCapMs,
            entry.reasons
          );
        const ownFail = A.filter(
          preCheck.results,
          (r) => !r.ok && r.seamId === entry.seamId
        );
        const errs = ownFail.length > 0 ? ownFail : failedGlobal;
        const msg =
          errs.length > 0
            ? A.join(
                A.map(errs, (e) => e.message),
                "; "
              )
            : "aborted due to failed build precondition";
        return {
          seamId: entry.seamId,
          kind: seam?.kind ?? "contract",
          status: "precondition-failed",
          ok: false,
          cacheStatus: "skipped",
          materializationMode: "none",
          cacheKey: null,
          elapsedMs: 0,
          wallClockCapMs: seam?.wallClockCapMs ?? defaultSeamCapMs,
          exitCode: null,
          timedOut: false,
          message: msg,
          reasons: entry.reasons,
        };
      }
    );
    return finalizeReport({
      tool: "proofseam",
      command: "seam-run",
      schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
      ok: false,
      mode,
      concurrency,
      totalElapsedMs: yield* elapsedSinceMs(startNs),
      totalWallClockCapMs,
      totalBudgetExceeded: false,
      scope,
      preconditions: preCheck.results,
      seams: outcomes,
      counts: countOutcomes(outcomes),
    });
  }
  const cacheDir = resolveCacheDirPath(cwd, input.cacheDir);
  const noCache = input.noCache === true;
  const hmacOpt =
    input.hmacKey !== undefined
      ? { hmacKey: input.hmacKey }
      : yield* readHmacOption;
  const executor = input.executor ?? runSeamCommandWithCap;
  const sem = Sem.makeUnsafe(concurrency);
  const deferreds = new Map<string, Def.Deferred<SeamRunState>>();
  for (const id of scope.selectedSeams) {
    deferreds.set(id, Def.makeUnsafe<SeamRunState>());
  }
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
      for (const [prePath, preDigest] of preCheck.digestsByPath) {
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
          hmacKey: hmacOpt.hmacKey,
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
            const validNoCache = validateProducedArtifactsNoCache(
              cwd,
              seam.artifacts ?? []
            );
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
            hmacKey: hmacOpt.hmacKey,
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
  const ranStates = new Map<string, SeamRunState>();
  yield* E.forEach(
    scope.selectedSeams,
    (id) =>
      runOneSeam(id).pipe(
        E.tap((state) =>
          E.sync(() => {
            ranStates.set(id, state);
          })
        ),
        E.tap((state) => {
          const def = deferreds.get(id);
          return def === undefined ? E.void : Def.succeed(def, state);
        })
      ),
    { concurrency: Math.max(1, scope.selectedSeams.length), discard: true }
  );
  const outcomes: ReadonlyArray<C.SeamExecOutcome> = A.map(
    scope.entries,
    (entry) => {
      const ran = ranStates.get(entry.seamId);
      if (ran !== undefined) return ran.outcome;
      return skippedOutcome(
        entry.seamId,
        byId.get(entry.seamId),
        defaultSeamCapMs,
        entry.reasons
      );
    }
  );
  const totalElapsedMs = yield* elapsedSinceMs(startNs);
  const totalBudgetExceeded =
    totalElapsedMs > totalWallClockCapMs ||
    A.some(outcomes, (o) => o.status === "budget-exceeded");
  const counts = countOutcomes(outcomes);
  const ok = !totalBudgetExceeded && A.every(outcomes, (o) => o.ok);
  return finalizeReport({
    tool: "proofseam",
    command: "seam-run",
    schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
    ok,
    mode,
    concurrency,
    totalElapsedMs,
    totalWallClockCapMs,
    totalBudgetExceeded,
    scope,
    preconditions: preCheck.results,
    seams: outcomes,
    counts,
  });
});

export const encodeSeamRunnerReport = S.encodeEffect(
  S.fromJsonString(C.SeamRunnerReport)
);

export const renderSeamRunnerText = (r: C.SeamRunnerReport): string => {
  const lines: Array<string> = [
    `proofseam seam-run: ${r.ok ? "PASS" : "FAIL"} (mode: ${r.mode}, jobs: ${String(r.concurrency)}, elapsed: ${String(r.totalElapsedMs)}ms/${String(r.totalWallClockCapMs)}ms)`,
  ];
  for (const v of r.scope.violations) {
    lines.push(
      `  scope-violation [${v.code}]${v.seamId === null ? "" : ` (${v.seamId})`}: ${v.message}`
    );
  }
  for (const p of r.preconditions) {
    if (!p.ok) lines.push(`  precondition [${p.status}] ${p.id}: ${p.message}`);
  }
  for (const s of r.seams) {
    lines.push(
      `  ${s.seamId} (${s.kind}): ${s.status.toUpperCase()} [cache=${s.cacheStatus}, mat=${s.materializationMode}, ${String(s.elapsedMs)}ms/${String(s.wallClockCapMs)}ms] ${s.message}`
    );
  }
  lines.push(
    `  summary: ${String(r.counts.passed)} passed, ${String(r.counts.cached)} cached, ${String(r.counts.skipped)} skipped, ${String(r.counts.failed)} failed, ${String(r.counts.timedOut)} timed-out, ${String(r.counts.cacheCorrupted)} cache-corrupted, ${String(r.counts.preconditionFailed)} precondition-failed`
  );
  return A.join(lines, "\n");
};

export const executeSeamRun = (cfg: {
  readonly manifest: O.Option<string>;
  readonly cwd: O.Option<string>;
  readonly baseDir: O.Option<string>;
  readonly changed: ReadonlyArray<string>;
  readonly cacheDir: O.Option<string>;
  readonly jobs: O.Option<string>;
  readonly seamTimeoutMs: O.Option<string>;
  readonly totalTimeoutMs: O.Option<string>;
  readonly full: boolean;
  readonly noCache: boolean;
  readonly json: boolean;
}): E.Effect<CliResult, Sh.ProofseamCliError> =>
  E.gen(function* () {
    const g = O.getOrUndefined;
    const jobsRes = parsePositiveInt(
      "--jobs",
      g(cfg.jobs),
      1,
      C.MAX_SEAM_CONCURRENCY
    );
    if (R.isFailure(jobsRes)) return yield* cf("usage", jobsRes.failure);
    const seamTimeoutRes = parsePositiveInt(
      "--seam-timeout-ms",
      g(cfg.seamTimeoutMs),
      C.MIN_WALL_CLOCK_CAP_MS,
      C.MAX_WALL_CLOCK_CAP_MS
    );
    if (R.isFailure(seamTimeoutRes))
      return yield* cf("usage", seamTimeoutRes.failure);
    const totalTimeoutRes = parsePositiveInt(
      "--total-timeout-ms",
      g(cfg.totalTimeoutMs),
      C.MIN_WALL_CLOCK_CAP_MS,
      C.MAX_WALL_CLOCK_CAP_MS
    );
    if (R.isFailure(totalTimeoutRes))
      return yield* cf("usage", totalTimeoutRes.failure);
    const changedRes =
      cfg.changed.length === 0
        ? R.succeed(undefined)
        : parseChangedFlags(cfg.changed);
    if (R.isFailure(changedRes)) return yield* cf("usage", changedRes.failure);
    const report = yield* runSeamRunner({
      cwd: g(cfg.cwd) ?? ".",
      manifestPath: g(cfg.manifest),
      baseDir: g(cfg.baseDir),
      changedFiles: changedRes.success,
      fullRun: cfg.full,
      cacheDir: g(cfg.cacheDir),
      noCache: cfg.noCache,
      concurrency: jobsRes.success,
      seamTimeoutMs: seamTimeoutRes.success,
      totalTimeoutMs: totalTimeoutRes.success,
    });
    const output = cfg.json
      ? yield* encodeSeamRunnerReport(report).pipe(
          E.mapError((e) => cf("encode", String(e)))
        )
      : renderSeamRunnerText(report);
    return {
      output,
      exitCode: report.ok ? 0 : 2,
      seamRun: report,
    } satisfies CliResult;
  });
