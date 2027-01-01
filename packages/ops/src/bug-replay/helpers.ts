import { realpathSync } from "node:fs";
import { basename, dirname, join, resolve } from "node:path";

import { parseStrictJson } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";

import {
  equivalenceSummary,
  type MutationManifest,
  type MutateRunnerDeps,
  type MutationEntry,
  type MutationReplayReport,
  rejectPathTraversal,
  validEquivalence,
} from "../kcheck-bench.ts";
import { bugReplayIoOps } from "./io.ts";
import type {
  BugReplayEntryLike,
  BugReplayRunCommand,
  BugSplitFilter,
  HoldoutEntryLike,
  HoldoutReplayReport,
  HoldoutVerifyReport,
  LadderTotals,
  TargetVerificationReport,
} from "./schemas.ts";

const validateRunPaths = (
  options: BugReplayRunCommand
): Result.Result<void, string> =>
  Result.gen(function* () {
    yield* rejectPathTraversal(options.manifestPath);
    yield* rejectPathTraversal(options.sourceRoot);
    yield* Result.mapError(
      rejectPathTraversal(options.checkCmd),
      () => "invalid --check-cmd path"
    );
  });

const indexEntriesById = <T extends { readonly id: string }>(
  entries: ReadonlyArray<T>
): ReadonlyMap<string, T> => {
  const byId = new Map<string, T>();
  for (const entry of entries) {
    byId.set(entry.id, entry);
  }
  return byId;
};

const checkManifestSplits = (input: {
  readonly mutations: ReadonlyArray<BugReplayEntryLike>;
  readonly ids: ReadonlyArray<string>;
  readonly evalSeed: string;
  readonly evalFraction: number;
}): Result.Result<void, string> =>
  Result.gen(function* () {
    const expectedSplits = yield* bugReplayIoOps.assignEvalSplits({
      ids: input.ids,
      seed: input.evalSeed,
      evalFraction: input.evalFraction,
    });
    for (const entry of input.mutations) {
      const assigned = expectedSplits.get(entry.id);
      if (assigned !== entry.split) {
        return yield* Result.fail(
          `split integrity mismatch for ${entry.id}: manifest=${entry.split} expected=${assigned ?? "<none>"}`
        );
      }
    }
  });

const decodeHoldoutBytesToManifest = <
  TManifest extends { readonly mutations: ReadonlyArray<HoldoutEntryLike> },
>(input: {
  readonly exactBytes: Uint8Array;
  readonly decodeHoldoutManifest: (
    value: unknown
  ) => Result.Result<TManifest, unknown>;
}): Result.Result<TManifest, string> =>
  Result.gen(function* () {
    const rawJson = yield* Result.mapError(
      bugReplayIoOps.decodeUtf8Strict(input.exactBytes),
      () => "holdout manifest is not valid UTF-8"
    );
    const parsed = yield* Result.mapError(
      parseStrictJson(rawJson),
      () => "holdout manifest is not valid strict JSON"
    );
    const manifest = yield* Result.mapError(
      input.decodeHoldoutManifest(parsed),
      () => "holdout manifest failed schema validation"
    );
    yield* bugReplayIoOps.validateEntryCore(manifest.mutations, {
      redact: true,
    });
    return manifest;
  });

const validatePublicReplayEquivalence = (input: {
  readonly manifest: { readonly mutations: ReadonlyArray<BugReplayEntryLike> };
  readonly projected: MutationManifest;
  readonly split: BugSplitFilter;
}): Result.Result<void, string> => {
  const required = equivalenceSummary(
    bugReplayIoOps.filterEntriesBySplit({
      manifest: input.manifest,
      split: input.split,
    })
  );
  if (
    !Arr.every(input.projected.mutations, validEquivalence) ||
    equivalenceSummary(input.projected.mutations).equivalent !==
      required.equivalent
  ) {
    return Result.fail("projected equivalence differs from record");
  }
  return Result.succeed(undefined);
};

const buildHoldoutReplayBase = (input: {
  readonly manifestSha256: string;
  readonly replay: MutationReplayReport;
  readonly byLadder: ReadonlyArray<LadderTotals>;
}): Omit<HoldoutReplayReport, "results"> => ({
  kind: "holdout",
  manifestSha256: input.manifestSha256,
  sourceUnchanged: input.replay.sourceUnchanged,
  total: input.replay.total,
  killed: input.replay.killed,
  survived: input.replay.survived,
  timedOut: input.replay.timedOut,
  mismatchedExpected: input.replay.mismatchedExpected,
  byLadder: input.byLadder,
  ok: input.replay.ok,
});

const resolveHoldoutPaths = (input: {
  readonly manifestPath: string;
  readonly sourceRoot: string;
  readonly repoRoot: string;
  readonly expectedSha256?: string;
}): Result.Result<
  {
    readonly candidateAbs: string;
    readonly resolvedCandidate: string;
    readonly repoRootReal: string;
    readonly sourceRootReal: string;
  },
  string
> =>
  Result.gen(function* () {
    if (Result.isFailure(rejectPathTraversal(input.manifestPath))) {
      return yield* Result.fail("holdout manifest path is invalid");
    }
    if (Result.isFailure(rejectPathTraversal(input.sourceRoot))) {
      return yield* Result.fail("source root path is invalid");
    }
    if (input.expectedSha256 !== undefined) {
      yield* bugReplayIoOps.parseSha256Pin(input.expectedSha256);
    }
    const repoRootReal = yield* bugReplayIoOps.resolveExistingDirReal(
      input.repoRoot,
      "repository root directory"
    );
    const sourceRootReal = yield* bugReplayIoOps.resolveExistingDirReal(
      input.sourceRoot,
      "source root directory"
    );
    const candidateAbs = resolve(input.manifestPath);
    const parentReal = yield* Result.try({
      try: () => realpathSync(dirname(candidateAbs)),
      catch: () => "holdout manifest is missing or unreadable",
    });
    return {
      candidateAbs,
      resolvedCandidate: join(parentReal, basename(candidateAbs)),
      repoRootReal,
      sourceRootReal,
    };
  });

const projectEntryToMutation = (
  entry: HoldoutEntryLike | BugReplayEntryLike
): MutationEntry => ({
  id: entry.id,
  file: entry.file,
  find: entry.find,
  replace: entry.replace,
  expectedOutcome: entry.expectedOutcome,
  ladder: entry.ladder,
  oracle: entry.oracle,
  ...("label" in entry && entry.label !== undefined
    ? { label: entry.label }
    : {}),
  ...("reason" in entry && entry.reason !== undefined
    ? { reason: entry.reason }
    : {}),
  ...("review" in entry && entry.review !== undefined
    ? { review: entry.review }
    : {}),
});

const buildHoldoutVerifyBase = (input: {
  readonly manifestSha256: string;
  readonly rawReport: TargetVerificationReport;
}): Omit<HoldoutVerifyReport, "rows"> => ({
  kind: "holdout",
  manifestSha256: input.manifestSha256,
  total: input.rawReport.total,
  matched: input.rawReport.matched,
  missingFiles: input.rawReport.missingFiles,
  mismatched: input.rawReport.mismatched,
  ok: input.rawReport.ok,
});

const runProjected = (input: {
  readonly options: BugReplayRunCommand;
  readonly projected: MutationManifest;
  readonly entriesById: ReadonlyMap<string, HoldoutEntryLike>;
  readonly deps?: MutateRunnerDeps;
  readonly redactErrors: boolean;
}) =>
  bugReplayIoOps.replayProjectedEntries({
    projected: input.projected,
    entriesById: input.entriesById,
    sourceRoot: input.options.sourceRoot,
    checkCmd: input.options.checkCmd,
    checkArgs: input.options.checkArgs,
    timeoutMs: input.options.timeoutMs,
    ...(input.deps === undefined ? {} : { deps: input.deps }),
    redactErrors: input.redactErrors,
  });

export const bugReplayHelperOps = {
  buildHoldoutVerifyBase,
  projectEntryToMutation,
  resolveHoldoutPaths,
  runProjected,
  buildHoldoutReplayBase,
  checkManifestSplits,
  decodeHoldoutBytesToManifest,
  indexEntriesById,
  validatePublicReplayEquivalence,
  validateRunPaths,
};
