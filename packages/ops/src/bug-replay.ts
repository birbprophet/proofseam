import { realpathSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { parseStrictJson } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { bugReplayArgsFormatOps } from "./bug-replay/args-format.ts";
import { bugReplayCliOps } from "./bug-replay/cli.ts";
import { bugReplayHelperOps } from "./bug-replay/helpers.ts";
import { bugReplayIoOps } from "./bug-replay/io.ts";
import {
  BugReplayEntryCoreFields,
  type BugReplayExecutionReport,
  type BugReplayRunCommand,
  bugReplaySchemaOps,
  type BugSplitFilter,
  BugSplitSchema,
  DEFAULT_EVAL_FRACTION,
  type HoldoutReplayReport,
  type HoldoutVerifyReport,
  MAX_HOLDOUT_MANIFEST_BYTES,
  type TargetVerificationReport,
} from "./bug-replay/schemas.ts";
import {
  EquivalenceFields,
  equivalenceSummary,
  type MutateRunnerDeps,
  type MutationManifest,
  type MutationReplayReport,
  reviewedEquivalentId,
  validEquivalence,
} from "./kcheck-bench.ts";

export {
  type BugProvenance,
  BugProvenanceSchema,
  type BugReplayCommand,
  BugReplayCommandSchema,
  type BugReplayExecutionReport,
  type BugReplayExportCommand,
  BugReplayExportCommandSchema,
  type BugReplayRunCommand,
  BugReplayRunCommandSchema,
  type BugReplaySummaryCommand,
  BugReplaySummaryCommandSchema,
  type BugReplayVerifyCommand,
  BugReplayVerifyCommandSchema,
  type BugSplit,
  type BugSplitFilter,
  BugSplitFilterSchema,
  BugSplitSchema,
  type BugSubsystem,
  BugSubsystemSchema,
  DEFAULT_BUG_REPLAY_MANIFEST_PATH,
  DEFAULT_EVAL_FRACTION,
  DEFAULT_EVAL_SEED,
  type EscalationLadder,
  EscalationLadderSchema,
  type EscalationSummary,
  MAX_HOLDOUT_MANIFEST_BYTES,
  type TargetVerificationReport,
  type TargetVerificationRow,
} from "./bug-replay/schemas.ts";

const digestsEqualConstantTime = bugReplayIoOps.digestsEqualConstantTime;
const isPathInsideRoot = bugReplayIoOps.isPathInsideRoot;
const mutationSignature = bugReplayIoOps.mutationSignature;
export const evalDigestForId = bugReplayIoOps.evalDigestForId;
export const assignEvalSplits = bugReplayIoOps.assignEvalSplits;
export const filterEntriesBySplit = bugReplayIoOps.filterEntriesBySplit;
export const computeEscalationSummary = bugReplayIoOps.computeEscalationSummary;
export const parseBugReplayArgs = bugReplayArgsFormatOps.parseBugReplayArgs;
export const formatEscalationSummary =
  bugReplayArgsFormatOps.formatEscalationSummary;
export const formatTargetVerification =
  bugReplayArgsFormatOps.formatTargetVerification;

const recordedEquivalentIds = new Set([reviewedEquivalentId]);
const recordedEquivalentCount = 1;

const recordedOutcomes = bugReplaySchemaOps.recordedOutcomes;

export const matchesReplayIds = <V>({
  rows,
  expected,
}: {
  readonly rows: ReadonlyArray<{ readonly id: string }>;
  readonly expected: ReadonlyMap<string, V>;
}): boolean => {
  const ids = new Set(Arr.map(rows, (row) => row.id));
  return (
    ids.size === rows.length &&
    ids.size === expected.size &&
    Arr.every(rows, (row) => expected.has(row.id))
  );
};

const DEFAULT_REPO_ROOT = resolve(
  dirname(fileURLToPath(import.meta.url)),
  "../../.."
);

export const HoldoutEntrySchema = S.Struct(BugReplayEntryCoreFields);
export type HoldoutEntry = typeof HoldoutEntrySchema.Type;

export const BugReplayEntrySchema = S.Struct({
  ...BugReplayEntryCoreFields,
  ...EquivalenceFields,
  split: BugSplitSchema,
});
export type BugReplayEntry = typeof BugReplayEntrySchema.Type;

export const HoldoutManifestSchema = S.Struct({
  version: S.Literal(1),
  mutations: S.NonEmptyArray(HoldoutEntrySchema),
});
export type HoldoutManifest = typeof HoldoutManifestSchema.Type;

export const BugReplayManifestSchema = S.Struct({
  version: S.Literal(1),
  evalSeed: S.NonEmptyString,
  evalFraction: S.Literal(DEFAULT_EVAL_FRACTION),
  mutations: S.NonEmptyArray(BugReplayEntrySchema),
});
export type BugReplayManifest = typeof BugReplayManifestSchema.Type;

interface LoadedHoldoutManifest {
  readonly manifest: HoldoutManifest;
  readonly manifestSha256: string;
}

const decodeBugReplayManifest = S.decodeUnknownResult(
  BugReplayManifestSchema,
  bugReplaySchemaOps.STRICT_DECODE
);
const decodeHoldoutManifest = S.decodeUnknownResult(
  HoldoutManifestSchema,
  bugReplaySchemaOps.STRICT_DECODE
);

export const parseBugReplayManifest = (
  rawJson: string
): Result.Result<BugReplayManifest, string> =>
  Result.gen(function* () {
    const parsed = yield* Result.mapError(
      parseStrictJson(rawJson),
      ({ message }) => `invalid bug-replay manifest JSON: ${message}`
    );
    const manifest = yield* Result.mapError(
      decodeBugReplayManifest(parsed),
      ({ message }) => `invalid bug-replay manifest schema: ${message}`
    );
    const ids = yield* bugReplayIoOps.validateEntryCore(manifest.mutations, {
      redact: false,
    });
    const { equivalent, equivalents } = equivalenceSummary(manifest.mutations);
    if (equivalent > 0 || Arr.some(ids, (id) => recordedOutcomes.has(id))) {
      if (
        equivalent !== recordedEquivalentCount ||
        recordedEquivalentIds.size !== recordedEquivalentCount ||
        !Arr.every(
          equivalents,
          (e) =>
            recordedEquivalentIds.has(e.id) &&
            recordedOutcomes.get(e.id) === "survived"
        )
      )
        return yield* Result.fail("equivalent mutation IDs differ from record");
    }
    if (!Arr.every(manifest.mutations, validEquivalence))
      return yield* Result.fail("invalid equivalence evidence");
    yield* bugReplayHelperOps.checkManifestSplits({
      mutations: manifest.mutations,
      ids,
      evalSeed: manifest.evalSeed,
      evalFraction: manifest.evalFraction,
    });
    return manifest;
  });

const parseHoldoutManifestBytes = (input: {
  readonly exactBytes: Uint8Array;
  readonly expectedSha256?: string;
}): Result.Result<LoadedHoldoutManifest, string> =>
  Result.gen(function* () {
    const { exactBytes, expectedSha256 } = input;
    if (exactBytes.byteLength === 0) {
      return yield* Result.fail("holdout manifest is empty");
    }
    if (exactBytes.byteLength > MAX_HOLDOUT_MANIFEST_BYTES) {
      return yield* Result.fail("holdout manifest exceeds maximum size");
    }
    if (expectedSha256 !== undefined) {
      yield* bugReplayIoOps.parseSha256Pin(expectedSha256);
    }
    const manifestSha256 = bugReplayIoOps.sha256Bytes(exactBytes);
    if (
      expectedSha256 !== undefined &&
      !digestsEqualConstantTime(manifestSha256, expectedSha256)
    ) {
      return yield* Result.fail("holdout manifest SHA-256 mismatch");
    }
    const manifest = yield* bugReplayHelperOps.decodeHoldoutBytesToManifest({
      exactBytes,
      decodeHoldoutManifest,
    });
    return { manifest, manifestSha256 };
  });

const readHoldoutManifestOnce = (input: {
  readonly manifestPath: string;
  readonly sourceRoot: string;
  readonly repoRoot?: string;
  readonly expectedSha256?: string;
}): Result.Result<LoadedHoldoutManifest, string> =>
  Result.gen(function* () {
    const { candidateAbs, resolvedCandidate, repoRootReal, sourceRootReal } =
      yield* bugReplayHelperOps.resolveHoldoutPaths({
        manifestPath: input.manifestPath,
        sourceRoot: input.sourceRoot,
        repoRoot: input.repoRoot ?? DEFAULT_REPO_ROOT,
        ...(input.expectedSha256 === undefined
          ? {}
          : { expectedSha256: input.expectedSha256 }),
      });
    if (
      isPathInsideRoot(resolvedCandidate, repoRootReal) ||
      isPathInsideRoot(resolvedCandidate, sourceRootReal)
    ) {
      return yield* Result.fail(
        "holdout manifest path must be outside the repository"
      );
    }
    const exactBytes = yield* bugReplayIoOps.readHoldoutRegularBytes({
      candidateAbs,
      resolvedCandidate,
    });
    return yield* parseHoldoutManifestBytes({
      exactBytes,
      ...(input.expectedSha256 === undefined
        ? {}
        : { expectedSha256: input.expectedSha256 }),
    });
  });

const assertHoldoutDisjointFromPublic = (input: {
  readonly holdout: HoldoutManifest;
  readonly publicManifest: BugReplayManifest;
}): Result.Result<void, string> => {
  const publicIds = new Set<string>();
  const publicMutations = new Set<string>();
  for (const entry of input.publicManifest.mutations) {
    publicIds.add(entry.id);
    publicMutations.add(mutationSignature(entry));
  }
  for (const entry of input.holdout.mutations) {
    if (publicIds.has(entry.id)) {
      return Result.fail("holdout manifest overlaps public corpus entry id");
    }
    if (publicMutations.has(mutationSignature(entry))) {
      return Result.fail("holdout manifest overlaps public corpus mutation");
    }
  }
  return Result.succeed(undefined);
};

const projectEntriesToKcheckBenchManifest = (input: {
  readonly entries: ReadonlyArray<HoldoutEntry>;
  readonly emptyMessage: string;
}): Result.Result<MutationManifest, string> => {
  const first = input.entries[0];
  if (first === undefined) {
    return Result.fail(input.emptyMessage);
  }
  const project = ({
    id,
    file,
    find,
    replace,
    expectedOutcome,
    ladder,
    oracle,
    label,
    reason,
    review,
  }: HoldoutEntry &
    Partial<Pick<BugReplayEntry, "label" | "reason" | "review">>) => ({
    ...(label === undefined ? {} : { label, reason, review }),
    id,
    file,
    find,
    replace,
    expectedOutcome,
    ladder,
    oracle,
  });
  return Result.succeed({
    version: 2,
    mutations: [
      project(first),
      ...Arr.map(Arr.drop(input.entries, 1), project),
    ],
  });
};

export const toKcheckBenchManifest = (input: {
  readonly manifest: BugReplayManifest;
  readonly split: BugSplitFilter;
}): Result.Result<MutationManifest, string> =>
  projectEntriesToKcheckBenchManifest({
    entries: filterEntriesBySplit(input),
    emptyMessage: `split ${input.split} selected 0 mutation entries`,
  });

export const verifyBugReplayTargets = (input: {
  readonly manifest: BugReplayManifest;
  readonly sourceRoot: string;
  readonly split: BugSplitFilter;
}): Result.Result<TargetVerificationReport, string> =>
  bugReplayIoOps.verifyEntriesTargets({
    entries: filterEntriesBySplit(input),
    sourceRoot: input.sourceRoot,
  });

const verifyHoldoutTargets = (input: {
  readonly publicManifest: BugReplayManifest;
  readonly holdoutManifestPath: string;
  readonly sourceRoot: string;
  readonly repoRoot?: string;
  readonly expectedSha256?: string;
  readonly holdoutDetails?: boolean;
}): Result.Result<HoldoutVerifyReport, string> =>
  Result.gen(function* () {
    const loaded = yield* readHoldoutManifestOnce({
      manifestPath: input.holdoutManifestPath,
      sourceRoot: input.sourceRoot,
      ...(input.repoRoot === undefined ? {} : { repoRoot: input.repoRoot }),
      ...(input.expectedSha256 === undefined
        ? {}
        : { expectedSha256: input.expectedSha256 }),
    });
    yield* assertHoldoutDisjointFromPublic({
      holdout: loaded.manifest,
      publicManifest: input.publicManifest,
    });
    const showDetails = input.holdoutDetails ?? false;
    const rawReport = yield* Result.mapError(
      bugReplayIoOps.verifyEntriesTargets({
        entries: Arr.map(loaded.manifest.mutations, (entry) => ({
          ...entry,
          split: "private" as const,
        })),
        sourceRoot: input.sourceRoot,
      }),
      (err) =>
        showDetails
          ? err
          : "holdout verification failed (pass --holdout-details to inspect)"
    );
    return {
      kind: "holdout",
      manifestSha256: loaded.manifestSha256,
      total: rawReport.total,
      passed: rawReport.passed,
      failed: rawReport.failed,
      ok: rawReport.ok,
      ...(showDetails ? { rows: rawReport.rows } : {}),
    };
  });

export const matchesScoredOutcomes = ({
  replay,
  changedOutcomes,
  compareRecorded,
}: {
  readonly replay: Pick<MutationReplayReport, "killed" | "total">;
  readonly changedOutcomes: ReadonlyArray<string>;
  readonly compareRecorded: boolean;
}): boolean =>
  replay.killed <= replay.total &&
  (compareRecorded
    ? changedOutcomes.length === 0
    : replay.killed === replay.total);

export const publicReplayVerdict = ({
  prepared,
  replay,
  options,
}: {
  readonly prepared: { readonly projected: MutationManifest };
  readonly replay: MutationReplayReport;
  readonly options: Pick<BugReplayRunCommand, "compareRecorded">;
}): Pick<BugReplayExecutionReport, "changedOutcomes" | "ok"> => {
  const changedOutcomes = Arr.map(
    Arr.filter(replay.results, (row) => {
      const recorded = recordedOutcomes.get(row.id);
      return recorded !== undefined && recorded !== row.actualOutcome;
    }),
    (row) => row.id
  );
  return {
    changedOutcomes,
    ok:
      replay.sourceUnchanged &&
      replay.timedOut === 0 &&
      replay.total === prepared.projected.mutations.length &&
      matchesReplayIds({
        rows: replay.results,
        expected: options.compareRecorded
          ? recordedOutcomes
          : new Map(
              Arr.map(
                prepared.projected.mutations,
                (e) => [e.id, e.expectedOutcome] as const
              )
            ),
      }) &&
      Arr.every(
        replay.results,
        (row) =>
          !recordedEquivalentIds.has(row.id) || row.actualOutcome === "survived"
      ) &&
      matchesScoredOutcomes({
        replay: {
          killed: replay.killed,
          total: replay.total - replay.equivalent,
        },
        changedOutcomes,
        compareRecorded: options.compareRecorded === true,
      }),
  };
};

export const matchesRecordedProjection = (
  projected: MutationManifest
): boolean =>
  matchesReplayIds({ rows: projected.mutations, expected: recordedOutcomes });

export const runBugReplay = (input: {
  readonly options: BugReplayRunCommand;
  readonly deps?: MutateRunnerDeps & {
    readonly project?: typeof toKcheckBenchManifest;
  };
}): Effect.Effect<BugReplayExecutionReport, string> =>
  Effect.gen(function* () {
    const { options } = input;
    const prepared = yield* Effect.fromResult(
      Result.gen(function* () {
        yield* bugReplayHelperOps.validateRunPaths(options);
        const raw = yield* bugReplayIoOps.readUtf8File(options.manifestPath);
        const manifest = yield* parseBugReplayManifest(raw);
        if (options.compareRecorded && options.split !== "all")
          return yield* Result.fail("--compare-recorded requires --split all");
        const projected = yield* (input.deps?.project ?? toKcheckBenchManifest)(
          {
            manifest,
            split: options.split,
          }
        );
        const summary = computeEscalationSummary(manifest);
        if (
          options.compareRecorded &&
          !matchesReplayIds({
            rows: manifest.mutations,
            expected: recordedOutcomes,
          })
        )
          return yield* Result.fail(
            "missing recorded outcome or unexpected mutation ID"
          );
        if (options.compareRecorded && !matchesRecordedProjection(projected))
          return yield* Result.fail(
            "projected mutation IDs differ from recorded IDs"
          );
        yield* bugReplayHelperOps.validatePublicReplayEquivalence({
          manifest,
          projected,
          split: options.split,
        });
        return {
          projected,
          summary,
          entriesById: bugReplayHelperOps.indexEntriesById(manifest.mutations),
        };
      })
    );
    const { replay, byLadder } = yield* bugReplayHelperOps.runProjected({
      options,
      projected: prepared.projected,
      entriesById: prepared.entriesById,
      ...(input.deps === undefined ? {} : { deps: input.deps }),
      redactErrors: false,
    });
    return {
      ...publicReplayVerdict({ prepared, replay, options }),
      split: options.split,
      summary: prepared.summary,
      replay,
      byLadder,
    };
  });

const runHoldoutReplay = (input: {
  readonly options: BugReplayRunCommand;
  readonly repoRoot?: string;
  readonly deps?: MutateRunnerDeps;
}): Effect.Effect<HoldoutReplayReport, string> =>
  Effect.gen(function* () {
    const { options } = input;
    const holdoutManifestPath = options.holdoutManifestPath;
    if (holdoutManifestPath === undefined) {
      return yield* Effect.fail("missing --holdout-manifest path");
    }
    const showDetails = options.holdoutDetails ?? false;
    const prepared = yield* Effect.fromResult(
      Result.gen(function* () {
        yield* bugReplayHelperOps.validateRunPaths(options);
        const rawPublic = yield* bugReplayIoOps.readUtf8File(
          options.manifestPath
        );
        const publicManifest = yield* parseBugReplayManifest(rawPublic);
        const loaded = yield* readHoldoutManifestOnce({
          manifestPath: holdoutManifestPath,
          sourceRoot: options.sourceRoot,
          ...(input.repoRoot === undefined ? {} : { repoRoot: input.repoRoot }),
          ...(options.holdoutSha256 === undefined
            ? {}
            : { expectedSha256: options.holdoutSha256 }),
        });
        yield* assertHoldoutDisjointFromPublic({
          holdout: loaded.manifest,
          publicManifest,
        });
        const projected = yield* projectEntriesToKcheckBenchManifest({
          entries: loaded.manifest.mutations,
          emptyMessage: "holdout manifest is empty",
        });
        return {
          projected,
          entriesById: bugReplayHelperOps.indexEntriesById(
            loaded.manifest.mutations
          ),
          manifestSha256: loaded.manifestSha256,
        };
      })
    );
    const { replay, byLadder } = yield* bugReplayHelperOps.runProjected({
      options,
      projected: prepared.projected,
      entriesById: prepared.entriesById,
      ...(input.deps === undefined ? {} : { deps: input.deps }),
      redactErrors: !showDetails,
    });
    return {
      ...bugReplayHelperOps.buildHoldoutReplayBase({
        manifestSha256: prepared.manifestSha256,
        replay,
        byLadder,
      }),
      ...(showDetails ? { results: replay.results } : {}),
    };
  });

export const runBugReplayCli = (input: {
  readonly argv: ReadonlyArray<string>;
  readonly repoRoot?: string;
  readonly deps?: MutateRunnerDeps;
}): Effect.Effect<{
  readonly exitCode: number;
  readonly stdout: string;
  readonly stderr: string;
}> =>
  bugReplayCliOps.runBugReplayCliWith({
    argv: input.argv,
    ...(input.repoRoot === undefined ? {} : { repoRoot: input.repoRoot }),
    ...(input.deps === undefined ? {} : { deps: input.deps }),
    parseBugReplayManifest,
    toKcheckBenchManifest,
    verifyBugReplayTargets,
    verifyHoldoutTargets,
    runBugReplay,
    runHoldoutReplay,
  });

const isMain = (): boolean => {
  const argv1 = process.argv[1];
  if (argv1 === undefined || argv1 === "") return false;
  try {
    return (
      realpathSync(resolve(argv1)) ===
      realpathSync(fileURLToPath(import.meta.url))
    );
  } catch {
    return false;
  }
};

if (isMain()) {
  const outcome = await Effect.runPromise(
    runBugReplayCli({ argv: process.argv.slice(2) })
  );
  if (outcome.stdout !== "") process.stdout.write(outcome.stdout);
  if (outcome.stderr !== "") process.stderr.write(outcome.stderr);
  process.exitCode = outcome.exitCode;
}
