import { availableParallelism } from "node:os";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as Def from "effect/Deferred";
import * as E from "effect/Effect";
import * as N from "effect/Number";
import * as R from "effect/Result";
import * as Sem from "effect/Semaphore";

import { readHmacOption } from "../cache.ts";
import * as Sh from "../cli-shared.ts";
import { DEFAULT_ARTIFACT_CACHE_DIR } from "../seam-artifact-cache.ts";
import {
  checkBuildPreconditions,
  type PreconditionTarget,
} from "../seam-preconditions.ts";
import {
  collectWorkspaceSourceMap,
  readConfinedRawBytes,
  runSeamCommandWithCap,
} from "../seam-runner-exec.ts";
import {
  DEFAULT_SEAM_MANIFEST_FILE,
  elapsedSinceMs,
  type RunSeamRunnerInput,
  type SeamRunState,
} from "./support.ts";
import { createSeamWorker } from "./worker.ts";

const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });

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
  const runOneSeam = createSeamWorker({
    cwd,
    manifest,
    headFiles,
    byId,
    entryById,
    preDigestsByPath: preCheck.digestsByPath,
    defaultSeamCapMs,
    totalWallClockCapMs,
    startNs,
    cacheDir,
    noCache,
    hmacKey: hmacOpt.hmacKey,
    executor,
    sem,
    deferreds,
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
