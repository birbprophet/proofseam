import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import { NonBlankWellFormedString as NB } from "../seam-value.ts";
import { isConfinedPath } from "../source-glob.ts";
import { parseStrictJson } from "../strict-json.ts";
import {
  isUnique,
  Nat,
  Pos,
  Sha256Digest as H,
  sha256Digest,
  strict,
  WellFormedString as NE,
} from "../text.ts";

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

export const SEAM_RUNNER_SCHEMA_VERSION = "seam-runner/1" as const;
export const ARTIFACT_CACHE_SCHEMA_VERSION = "seam-artifact-cache/1" as const;
export const DEFAULT_SEAM_WALL_CLOCK_CAP_MS = 30_000;
export const DEFAULT_TOTAL_WALL_CLOCK_CAP_MS = 60_000;
export const MIN_WALL_CLOCK_CAP_MS = 1;
export const MAX_WALL_CLOCK_CAP_MS = 3_600_000;
export const MAX_SEAM_CONCURRENCY = 64;
export const MAX_SEAM_SOURCE_BYTES = 2_097_152;
export const MAX_SEAM_REEXPORT_HOPS = 64;

const hasControlChars = (s: string): boolean => /\p{Cc}/u.test(s);
export const isSeamRepoPath = (p: string): boolean =>
  isConfinedPath(p) &&
  !hasControlChars(p) &&
  !Str.includes("\\")(p) &&
  !Arr.some(
    Str.split("/")(p),
    (seg) => seg === "" || seg === "." || seg === ".."
  );

export const SeamRepoPath = NE.check(
  S.makeFilter((p: string) => isSeamRepoPath(p) || "path escapes repo root"),
  S.makeFilter(
    (p: string) => !Str.startsWith("-")(p) || "path must not start with '-'"
  )
);
export type SeamRepoPath = typeof SeamRepoPath.Type;

export const SeamId = NB.check(
  S.makeFilter(
    (s: string) =>
      (/^[A-Za-z0-9][A-Za-z0-9._:-]{0,127}$/u.test(s) && !hasControlChars(s)) ||
      "invalid seam identifier"
  )
);
export type SeamId = typeof SeamId.Type;

export const SeamSymbolName = NB.check(
  S.makeFilter(
    (s: string) =>
      (/^[A-Za-z_$][A-Za-z0-9_$.':-]{0,255}$/u.test(s) &&
        !hasControlChars(s)) ||
      "invalid symbol name"
  )
);
export type SeamSymbolName = typeof SeamSymbolName.Type;

export const SeamAnchorLanguage = Lit(["ts", "lean", "rust"]);
export type SeamAnchorLanguage = typeof SeamAnchorLanguage.Type;

export const SeamKind = Lit([
  "lean-olean",
  "wasm",
  "native",
  "trace",
  "contract",
]);
export type SeamKind = typeof SeamKind.Type;

export const BuildArtifactKind = Lit(["wasm", "native", "olean", "file"]);
export type BuildArtifactKind = typeof BuildArtifactKind.Type;

export const WallClockCapMs = S.Int.check(
  S.isBetween({
    minimum: MIN_WALL_CLOCK_CAP_MS,
    maximum: MAX_WALL_CLOCK_CAP_MS,
  })
);
export type WallClockCapMs = typeof WallClockCapMs.Type;

export const SeamConcurrency = S.Int.check(
  S.isBetween({ minimum: 1, maximum: MAX_SEAM_CONCURRENCY })
);
export type SeamConcurrency = typeof SeamConcurrency.Type;

export const SeamSymbolAnchor = St({
  file: SeamRepoPath,
  symbol: SeamSymbolName,
  language: Opt(SeamAnchorLanguage),
});
export type SeamSymbolAnchor = typeof SeamSymbolAnchor.Type;

export const BuildPrecondition = St({
  id: SeamId,
  path: SeamRepoPath,
  kind: BuildArtifactKind,
  sha256: Opt(H),
  minBytes: Opt(Pos),
  requireExecutable: Opt(S.Boolean),
  hint: Opt(NB),
});
export type BuildPrecondition = typeof BuildPrecondition.Type;

export const SeamArtifactSpec = St({
  relPath: SeamRepoPath,
  kind: BuildArtifactKind,
});
export type SeamArtifactSpec = typeof SeamArtifactSpec.Type;

export const SeamCacheConfig = St({
  toolchain: S.Record(NB, NB),
  flags: Opt(A(NE)),
  extraInputs: Opt(A(SeamRepoPath)),
});
export type SeamCacheConfig = typeof SeamCacheConfig.Type;

export const SeamDefinition = St({
  id: SeamId,
  kind: SeamKind,
  anchors: S.NonEmptyArray(SeamSymbolAnchor).check(
    S.makeFilter(
      (xs) =>
        isUnique(Arr.map(xs, (a) => `${a.file}#${a.symbol}`)) ||
        "duplicate symbol anchor in seam"
    )
  ),
  extraFiles: Opt(
    A(SeamRepoPath).check(
      S.makeFilter((xs) => isUnique(xs) || "duplicate extraFiles entry")
    )
  ),
  dependsOn: Opt(
    A(SeamId).check(
      S.makeFilter((xs) => isUnique(xs) || "duplicate dependsOn entry")
    )
  ),
  preconditions: Opt(
    A(BuildPrecondition).check(
      S.makeFilter(
        (xs) =>
          isUnique(Arr.map(xs, (p) => p.id)) || "duplicate precondition id"
      )
    )
  ),
  command: Opt(S.NonEmptyArray(NB)),
  artifacts: Opt(
    A(SeamArtifactSpec).check(
      S.makeFilter(
        (xs) =>
          isUnique(Arr.map(xs, (a) => a.relPath)) ||
          "duplicate artifact relPath in seam"
      )
    )
  ),
  cache: Opt(SeamCacheConfig),
  wallClockCapMs: Opt(WallClockCapMs),
}).check(
  S.makeFilter(
    (seam) =>
      !(seam.dependsOn ?? []).includes(seam.id) ||
      `seam ${seam.id} cannot depend on itself`
  )
);
export type SeamDefinition = typeof SeamDefinition.Type;

export const SeamRunnerManifest = St({
  schemaVersion: L(SEAM_RUNNER_SCHEMA_VERSION),
  defaultWallClockCapMs: Opt(WallClockCapMs),
  totalWallClockCapMs: Opt(WallClockCapMs),
  concurrency: Opt(SeamConcurrency),
  globalInvalidators: Opt(
    A(SeamRepoPath).check(
      S.makeFilter((xs) => isUnique(xs) || "duplicate globalInvalidators entry")
    )
  ),
  preconditions: Opt(
    A(BuildPrecondition).check(
      S.makeFilter(
        (xs) =>
          isUnique(Arr.map(xs, (p) => p.id)) ||
          "duplicate global precondition id"
      )
    )
  ),
  seams: S.NonEmptyArray(SeamDefinition).check(
    S.makeFilter(
      (seams) =>
        isUnique(Arr.map(seams, (s) => s.id)) || "duplicate seam id in manifest"
    ),
    S.makeFilter((seams) => {
      const seen = new Set<string>();
      for (const seam of seams) {
        for (const art of seam.artifacts ?? []) {
          if (seen.has(art.relPath))
            return `overlapping artifact output path: ${art.relPath}`;
          seen.add(art.relPath);
        }
      }
      return undefined;
    })
  ),
});
export type SeamRunnerManifest = typeof SeamRunnerManifest.Type;

export const SeamScopeViolationCode = Lit([
  "incomplete-import-graph",
  "unresolved-import",
  "dynamic-import",
  "unparseable-source",
  "unresolved-symbol-anchor",
  "ambiguous-symbol-anchor",
  "reexport-cycle",
  "missing-source-file",
  "seam-dep-cycle",
  "missing-seam-dep",
  "duplicate-seam-id",
  "overlapping-artifact-output",
]);
export type SeamScopeViolationCode = typeof SeamScopeViolationCode.Type;

export const SeamScopeViolation = St({
  code: SeamScopeViolationCode,
  seamId: S.NullOr(S.String),
  file: S.NullOr(S.String),
  symbol: S.NullOr(S.String),
  message: NB,
});
export type SeamScopeViolation = typeof SeamScopeViolation.Type;

export const SeamSelectionReasonKind = Lit([
  "changed-symbol",
  "moved-symbol",
  "changed-import",
  "changed-extra-file",
  "global-invalidator",
  "upstream-seam",
  "full-run",
]);
export type SeamSelectionReasonKind = typeof SeamSelectionReasonKind.Type;

export const SeamSelectionReason = St({
  kind: SeamSelectionReasonKind,
  detail: NB,
  file: Opt(S.String),
  symbol: Opt(S.String),
});
export type SeamSelectionReason = typeof SeamSelectionReason.Type;

export const ResolvedSeamAnchor = St({
  declaredFile: SeamRepoPath,
  resolvedFile: SeamRepoPath,
  symbol: SeamSymbolName,
  moved: S.Boolean,
  symbolDigest: H,
});
export type ResolvedSeamAnchor = typeof ResolvedSeamAnchor.Type;

export const SeamScopeEntry = St({
  seamId: SeamId,
  selected: S.Boolean,
  resolvedAnchors: A(ResolvedSeamAnchor),
  transitiveFiles: A(SeamRepoPath),
  reasons: A(SeamSelectionReason),
});
export type SeamScopeEntry = typeof SeamScopeEntry.Type;

export const SeamScopeReport = St({
  schemaVersion: L(SEAM_RUNNER_SCHEMA_VERSION),
  ok: S.Boolean,
  fullRun: S.Boolean,
  changedFiles: A(S.String),
  selectedSeams: A(SeamId),
  skippedSeams: A(SeamId),
  entries: A(SeamScopeEntry),
  violations: A(SeamScopeViolation),
  scopeDigest: H,
}).check(
  S.makeFilter(
    (r) =>
      r.ok === (r.violations.length === 0) ||
      "scope ok must equal zero violations"
  )
);
export type SeamScopeReport = typeof SeamScopeReport.Type;

export const CachedArtifactRecord = St({
  relPath: SeamRepoPath,
  kind: BuildArtifactKind,
  sizeBytes: Pos,
  sha256: H,
});
export type CachedArtifactRecord = typeof CachedArtifactRecord.Type;

export const ArtifactCacheEntry = St({
  schemaVersion: L(ARTIFACT_CACHE_SCHEMA_VERSION),
  seamId: SeamId,
  kind: SeamKind,
  cacheKey: H,
  inputDigest: H,
  artifacts: A(CachedArtifactRecord),
  manifestDigest: H,
  hmacSha256: Opt(H),
});
export type ArtifactCacheEntry = typeof ArtifactCacheEntry.Type;

export const ArtifactCacheInvalidReason = Lit([
  "corrupt-json",
  "invalid-entry",
  "key-mismatch",
  "input-digest-mismatch",
  "seam-id-mismatch",
  "manifest-digest-mismatch",
  "hmac-rejected",
  "missing-blob",
  "blob-size-mismatch",
  "blob-digest-mismatch",
  "invalid-artifact-header",
  "artifact-list-mismatch",
  "unsafe-path",
]);
export type ArtifactCacheInvalidReason = typeof ArtifactCacheInvalidReason.Type;

export const PreconditionCheckStatus = Lit([
  "ok",
  "missing",
  "not-regular-file",
  "symlink",
  "path-escape",
  "too-small",
  "not-executable",
  "invalid-wasm-header",
  "invalid-olean-header",
  "invalid-native-header",
  "digest-mismatch",
  "io-error",
]);
export type PreconditionCheckStatus = typeof PreconditionCheckStatus.Type;

export const PreconditionResult = St({
  id: SeamId,
  seamId: S.NullOr(SeamId),
  path: S.String,
  kind: BuildArtifactKind,
  ok: S.Boolean,
  status: PreconditionCheckStatus,
  actualBytes: S.NullOr(Nat),
  actualSha256: S.NullOr(H),
  message: NB,
  hint: Opt(NB),
}).check(
  S.makeFilter(
    (r) => r.ok === (r.status === "ok") || "precondition ok iff status is ok"
  )
);
export type PreconditionResult = typeof PreconditionResult.Type;

export const SeamExecStatus = Lit([
  "passed",
  "cached",
  "skipped",
  "failed",
  "timed-out",
  "precondition-failed",
  "cache-corrupted",
  "budget-exceeded",
]);
export type SeamExecStatus = typeof SeamExecStatus.Type;

export const SeamCacheStatus = Lit([
  "hit",
  "miss",
  "bypassed",
  "corrupted",
  "skipped",
]);
export type SeamCacheStatus = typeof SeamCacheStatus.Type;

export const MaterializationMode = Lit(["cow", "copy", "none"]);
export type MaterializationMode = typeof MaterializationMode.Type;

export const SeamExecOutcome = St({
  seamId: SeamId,
  kind: SeamKind,
  status: SeamExecStatus,
  ok: S.Boolean,
  cacheStatus: SeamCacheStatus,
  materializationMode: MaterializationMode,
  cacheKey: S.NullOr(H),
  elapsedMs: Nat,
  wallClockCapMs: WallClockCapMs,
  exitCode: S.NullOr(S.Int),
  timedOut: S.Boolean,
  message: S.String,
  reasons: A(SeamSelectionReason),
});
export type SeamExecOutcome = typeof SeamExecOutcome.Type;

export const SeamRunnerCounts = St({
  total: Nat,
  selected: Nat,
  skipped: Nat,
  passed: Nat,
  cached: Nat,
  failed: Nat,
  timedOut: Nat,
  cacheCorrupted: Nat,
  preconditionFailed: Nat,
  budgetExceeded: Nat,
});
export type SeamRunnerCounts = typeof SeamRunnerCounts.Type;

export const SeamRunnerReport = St({
  tool: L("proofseam"),
  command: L("seam-run"),
  schemaVersion: L(SEAM_RUNNER_SCHEMA_VERSION),
  ok: S.Boolean,
  mode: Lit(["incremental", "full"]),
  concurrency: SeamConcurrency,
  totalElapsedMs: Nat,
  totalWallClockCapMs: WallClockCapMs,
  totalBudgetExceeded: S.Boolean,
  scope: SeamScopeReport,
  preconditions: A(PreconditionResult),
  seams: A(SeamExecOutcome),
  counts: SeamRunnerCounts,
  reportDigest: H,
});
export type SeamRunnerReport = typeof SeamRunnerReport.Type;

export const sortStrings = (xs: Iterable<string>): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe([...xs]), Order.String);

export const decodeSeamRunnerManifest = (
  raw: unknown
): Result.Result<SeamRunnerManifest, string> =>
  Result.mapError(
    S.decodeUnknownResult(SeamRunnerManifest)(raw, strict),
    (e) => e.message
  );

export const decodeSeamRunnerManifestJson = (
  raw: string
): Result.Result<SeamRunnerManifest, string> =>
  Result.flatMap(
    Result.mapError(parseStrictJson(raw), (e) => e.message),
    decodeSeamRunnerManifest
  );

export const computeSeamReportDigest = (
  body: Omit<SeamRunnerReport, "reportDigest">
): H => sha256Digest(canonicalJson(["proofseam:seam-runner-report/1", body]));

export const normalizeRecordEntries = (
  record: Readonly<Record<string, string>>
): ReadonlyArray<readonly [string, string]> =>
  Arr.map(sortStrings(Rec.keys(record)), (k) => [k, record[k] ?? ""] as const);
