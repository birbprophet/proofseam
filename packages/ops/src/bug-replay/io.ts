import { createHash, timingSafeEqual } from "node:crypto";
import {
  closeSync,
  constants,
  fstatSync,
  lstatSync,
  openSync,
  readFileSync,
  readSync,
  realpathSync,
  statSync,
} from "node:fs";
import { sep } from "node:path";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  applyExactSingleMatch,
  equivalenceSummary,
  type MutateRunnerDeps,
  type MutationManifest,
  type MutationReplayReport,
  type MutationResult,
  rejectPathTraversal,
  resolvePathWithinRoot,
  restoreExactSingleMatch,
  reviewedEquivalentId,
  runMutationReplay,
  validateSafeRelativePath,
} from "../kcheck-bench.ts";
import {
  type BugReplayEntryLike,
  bugReplaySchemaOps,
  type BugSplit,
  type BugSplitFilter,
  DEFAULT_EVAL_FRACTION,
  type EscalationSummary,
  type HoldoutEntryLike,
  type LadderTotals,
  MAX_HOLDOUT_MANIFEST_BYTES,
  type TargetVerificationReport,
  type TargetVerificationRow,
} from "./schemas.ts";

const sha256Hex = (input: string): string =>
  createHash("sha256").update(input, "utf8").digest("hex");

const sha256Bytes = (bytes: Uint8Array): string =>
  createHash("sha256").update(bytes).digest("hex");

const digestsEqualConstantTime = (
  actualHex: string,
  expectedHex: string
): boolean => {
  const actualBuf = Buffer.from(actualHex, "hex");
  const expectedBuf = Buffer.from(expectedHex, "hex");
  if (actualBuf.byteLength !== expectedBuf.byteLength) return false;
  return timingSafeEqual(actualBuf, expectedBuf);
};

const readUtf8File = (filePath: string): Result.Result<string, string> =>
  Result.flatMap(
    Result.try({
      try: () => readFileSync(filePath),
      catch: () => `failed to read file ${filePath}`,
    }),
    decodeUtf8Strict
  );

const decodeUtf8Strict = (bytes: Uint8Array): Result.Result<string, string> =>
  Result.try({
    try: () =>
      new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes),
    catch: () => "file content is not valid UTF-8",
  });

const isPathInsideRoot = (candidateAbs: string, rootReal: string): boolean => {
  const rootPrefix = Str.endsWith(sep)(rootReal)
    ? rootReal
    : `${rootReal}${sep}`;
  return candidateAbs === rootReal || Str.startsWith(rootPrefix)(candidateAbs);
};

const readFlagValue = (
  args: ReadonlyArray<string>,
  index: number,
  flag: string
): Result.Result<string, string> => {
  const value = args[index + 1];
  if (value === undefined || value === "") {
    return Result.fail(`missing value for flag ${flag}`);
  }
  return Result.succeed(value);
};

const parseStrictIntFlag = (
  flag: string,
  raw: string
): Result.Result<number, string> => {
  if (!bugReplaySchemaOps.UNSIGNED_INT_RE.test(raw)) {
    return Result.fail(`flag ${flag} requires a positive integer: ${raw}`);
  }
  const num = Number(raw);
  if (!Number.isSafeInteger(num) || num < 1) {
    return Result.fail(`flag ${flag} must be a positive safe integer: ${raw}`);
  }
  return Result.succeed(num);
};

const parseSplitFlag = (raw: string): Result.Result<BugSplitFilter, string> => {
  if (raw === "dev" || raw === "eval" || raw === "all") {
    return Result.succeed(raw);
  }
  return Result.fail(
    `invalid --split value: ${raw} (expected dev, eval, or all)`
  );
};

const parseSha256Pin = (raw: string): Result.Result<string, string> => {
  if (!bugReplaySchemaOps.SHA256_HEX_RE.test(raw)) {
    return Result.fail(
      "invalid --holdout-sha256 digest: expected 64 lowercase hex characters"
    );
  }
  return Result.succeed(raw);
};

const evalDigestForId = (input: {
  readonly seed: string;
  readonly id: string;
}): string => sha256Hex(`${input.seed}:${input.id}`);

const assignEvalSplits = (input: {
  readonly ids: ReadonlyArray<string>;
  readonly seed: string;
  readonly evalFraction?: number;
}): Result.Result<ReadonlyMap<string, BugSplit>, string> => {
  const { ids, seed } = input;
  const fraction = input.evalFraction ?? DEFAULT_EVAL_FRACTION;
  if (seed === "") {
    return Result.fail("eval seed must be non-empty");
  }
  if (!Number.isFinite(fraction) || fraction <= 0 || fraction >= 1) {
    return Result.fail("eval fraction must be strictly between 0 and 1");
  }
  if (ids.length < 5) {
    return Result.fail(
      `at least 5 mutation entries are required for an 80/20 split (got ${String(ids.length)})`
    );
  }
  const seen = new Set<string>();
  for (const id of ids) {
    if (seen.has(id)) {
      return Result.fail(`duplicate mutation id in split assignment: ${id}`);
    }
    seen.add(id);
  }
  const exactEval = ids.length * fraction;
  const evalCount = Math.round(exactEval);
  if (Math.abs(exactEval - evalCount) > 1e-9) {
    return Result.fail(
      `corpus size ${String(ids.length)} does not partition cleanly at fraction ${String(fraction)}`
    );
  }
  const ranked = Arr.sort(
    Arr.map(ids, (id) => ({
      id,
      digest: evalDigestForId({ seed, id }),
    })),
    Order.Struct({
      digest: Str.Order,
      id: Str.Order,
    })
  );
  const out = new Map<string, BugSplit>();
  for (let i = 0; i < ranked.length; i += 1) {
    const row = ranked[i];
    if (row === undefined) continue;
    out.set(row.id, i < evalCount ? "eval" : "dev");
  }
  return Result.succeed(out);
};

const mutationSignature = (
  entry: Pick<HoldoutEntryLike, "file" | "find" | "replace">
): string =>
  bugReplaySchemaOps.encodeJsonCompact([entry.file, entry.find, entry.replace]);

const validateEntryCore = (
  entries: ReadonlyArray<HoldoutEntryLike>,
  options: { readonly redact: boolean }
): Result.Result<Array<string>, string> =>
  Result.gen(function* () {
    const seenIds = new Set<string>();
    const ids: Array<string> = [];
    for (const entry of entries) {
      if (seenIds.has(entry.id)) {
        return yield* Result.fail(
          options.redact
            ? "holdout manifest contains duplicate mutation id"
            : `duplicate mutation id: ${entry.id}`
        );
      }
      seenIds.add(entry.id);
      ids.push(entry.id);
      const pathRes = validateSafeRelativePath(entry.file);
      if (Result.isFailure(pathRes)) {
        return yield* Result.fail(
          options.redact
            ? "holdout manifest contains unsafe target file path"
            : pathRes.failure
        );
      }
      if (entry.find === entry.replace) {
        return yield* Result.fail(
          options.redact
            ? "holdout manifest contains no-op mutation"
            : `no-op mutation ${entry.id}: find and replace are identical`
        );
      }
      if (entry.knownBadSoundness && entry.expectedOutcome !== "killed") {
        return yield* Result.fail(
          options.redact
            ? "holdout manifest contains known-bad soundness fixture not expected to be killed"
            : `known-bad soundness fixture ${entry.id} must have expectedOutcome=killed`
        );
      }
      if (Str.trim(entry.oracle) === "") {
        return yield* Result.fail(
          options.redact
            ? "holdout manifest contains blank oracle"
            : `mutation ${entry.id} must specify a non-blank oracle`
        );
      }
    }
    return ids;
  });

const readErrnoCode = (err: unknown): string => {
  if (typeof err === "object" && err !== null && "code" in err) {
    const code = (err as { readonly code?: unknown }).code;
    if (typeof code === "string") return code;
  }
  return "";
};

const resolveExistingDirReal = (
  dirPath: string,
  label: string
): Result.Result<string, string> =>
  Result.gen(function* () {
    const real = yield* Result.try({
      try: () => {
        const st = statSync(dirPath);
        if (!st.isDirectory()) return "";
        return realpathSync(dirPath);
      },
      catch: () => `${label} does not exist`,
    });
    if (real === "") {
      return yield* Result.fail(`${label} does not exist`);
    }
    return real;
  });

const readHoldoutRegularBytes = (input: {
  readonly candidateAbs: string;
  readonly resolvedCandidate: string;
}): Result.Result<Uint8Array, string> =>
  Result.gen(function* () {
    const lst = yield* Result.try({
      try: () => lstatSync(input.resolvedCandidate),
      catch: () => "holdout manifest is missing or unreadable",
    });
    if (lst.isSymbolicLink()) {
      return yield* Result.fail("holdout manifest must not be a symlink");
    }
    if (!lst.isFile()) {
      return yield* Result.fail("holdout manifest is not a regular file");
    }
    if (lst.size > MAX_HOLDOUT_MANIFEST_BYTES) {
      return yield* Result.fail("holdout manifest exceeds maximum size");
    }
    const fd = yield* Result.try({
      try: () =>
        openSync(
          input.candidateAbs,
          constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK
        ),
      catch: (err) =>
        readErrnoCode(err) === "ELOOP"
          ? "holdout manifest must not be a symlink"
          : "holdout manifest is missing or unreadable",
    });
    const exactBytesRes: Result.Result<Uint8Array, string> = (() => {
      try {
        const fst = fstatSync(fd);
        if (!fst.isFile()) {
          return Result.fail("holdout manifest is not a regular file");
        }
        if (
          fst.nlink !== 1 ||
          lst.nlink !== 1 ||
          realpathSync(input.candidateAbs) !== input.resolvedCandidate ||
          realpathSync(`/proc/self/fd/${String(fd)}`) !==
            input.resolvedCandidate ||
          fst.ino !== lst.ino ||
          fst.dev !== lst.dev
        ) {
          return Result.fail("holdout manifest changed during read");
        }
        if (fst.size > MAX_HOLDOUT_MANIFEST_BYTES) {
          return Result.fail("holdout manifest exceeds maximum size");
        }
        const buf = Buffer.allocUnsafe(MAX_HOLDOUT_MANIFEST_BYTES + 1);
        let offset = 0;
        while (offset < buf.byteLength) {
          const n = readSync(fd, buf, offset, buf.byteLength - offset, null);
          if (n === 0) break;
          offset += n;
        }
        if (offset > MAX_HOLDOUT_MANIFEST_BYTES) {
          return Result.fail("holdout manifest exceeds maximum size");
        }
        return Result.succeed(new Uint8Array(buf.subarray(0, offset)));
      } catch {
        return Result.fail("holdout manifest is missing or unreadable");
      } finally {
        closeSync(fd);
      }
    })();
    return yield* exactBytesRes;
  });

interface BugReplayManifestLike {
  readonly mutations: ReadonlyArray<BugReplayEntryLike>;
}

const filterEntriesBySplit = (input: {
  readonly manifest: BugReplayManifestLike;
  readonly split: BugSplitFilter;
}): ReadonlyArray<BugReplayEntryLike> =>
  input.split === "all"
    ? input.manifest.mutations
    : Arr.filter(
        input.manifest.mutations,
        (entry) => entry.split === input.split
      );

const computeEscalationSummary = (
  manifest: BugReplayManifestLike
): EscalationSummary => {
  let devCount = 0;
  let evalCount = 0;
  let knownBadSoundnessCount = 0;
  let wontCompile = 0;
  let wontLint = 0;
  let wontHold = 0;
  let pr590Named = 0;
  let pr590Reconstructed = 0;
  let commitFix = 0;
  let soundnessFixture = 0;
  let kcheck = 0;
  let witness = 0;
  let verifier = 0;
  let contract = 0;
  let ops = 0;
  let core = 0;

  for (const entry of manifest.mutations) {
    if (entry.split === "dev") devCount += 1;
    else {
      evalCount += 1;
    }
    if (entry.knownBadSoundness) knownBadSoundnessCount += 1;
    if (entry.ladder === "WontCompile") wontCompile += 1;
    else if (entry.ladder === "WontLint") wontLint += 1;
    else wontHold += 1;

    if (entry.provenance === "pr-590-named") pr590Named += 1;
    else if (entry.provenance === "pr-590-reconstructed")
      pr590Reconstructed += 1;
    else if (entry.provenance === "commit-fix") commitFix += 1;
    else soundnessFixture += 1;

    if (entry.subsystem === "kcheck") kcheck += 1;
    else if (entry.subsystem === "witness") witness += 1;
    else if (entry.subsystem === "verifier") verifier += 1;
    else if (entry.subsystem === "contract") contract += 1;
    else if (entry.subsystem === "ops") ops += 1;
    else core += 1;
  }

  const total = manifest.mutations.length;
  return {
    ...equivalenceSummary(manifest.mutations),
    total,
    devCount,
    evalCount,
    evalRatio: Option.getOrElse(Num.divide(evalCount, total), () => 0),
    knownBadSoundnessCount,
    byLadder: {
      WontCompile: wontCompile,
      WontLint: wontLint,
      WontHold: wontHold,
    },
    byProvenance: {
      "pr-590-named": pr590Named,
      "pr-590-reconstructed": pr590Reconstructed,
      "commit-fix": commitFix,
      "soundness-fixture": soundnessFixture,
    },
    bySubsystem: {
      kcheck,
      witness,
      verifier,
      contract,
      ops,
      core,
    },
  };
};

const verifyEntriesTargets = (input: {
  readonly entries: ReadonlyArray<
    HoldoutEntryLike & { readonly split: BugSplit | "private" }
  >;
  readonly sourceRoot: string;
}): Result.Result<TargetVerificationReport, string> =>
  Result.gen(function* () {
    yield* rejectPathTraversal(input.sourceRoot);
    const sourceReal = yield* resolveExistingDirReal(
      input.sourceRoot,
      `source root directory`
    );
    const rows: Array<TargetVerificationRow> = [];
    let passed = 0;
    let failed = 0;

    for (const entry of input.entries) {
      const targetPathRes = resolvePathWithinRoot({
        rootDir: sourceReal,
        relPath: entry.file,
      });
      if (Result.isFailure(targetPathRes)) {
        failed += 1;
        rows.push({
          id: entry.id,
          file: entry.file,
          split: entry.split,
          ladder: entry.ladder,
          matchedOnce: false,
          restoredExact: false,
          ok: false,
        });
        continue;
      }
      const sourceRes = readUtf8File(targetPathRes.success);
      if (Result.isFailure(sourceRes)) {
        failed += 1;
        rows.push({
          id: entry.id,
          file: entry.file,
          split: entry.split,
          ladder: entry.ladder,
          matchedOnce: false,
          restoredExact: false,
          ok: false,
        });
        continue;
      }
      const applied = applyExactSingleMatch({
        source: sourceRes.success,
        find: entry.find,
        replace: entry.replace,
      });
      if (Result.isFailure(applied)) {
        failed += 1;
        rows.push({
          id: entry.id,
          file: entry.file,
          split: entry.split,
          ladder: entry.ladder,
          matchedOnce: false,
          restoredExact: false,
          ok: false,
        });
        continue;
      }
      const restored = restoreExactSingleMatch({
        mutated: applied.success,
        find: entry.find,
        replace: entry.replace,
        original: sourceRes.success,
      });
      const restoredExact =
        Result.isSuccess(restored) && restored.success === sourceRes.success;
      const ok = restoredExact;
      if (ok) passed += 1;
      else failed += 1;
      rows.push({
        id: entry.id,
        file: entry.file,
        split: entry.split,
        ladder: entry.ladder,
        matchedOnce: true,
        restoredExact,
        ok,
      });
    }

    return {
      total: rows.length,
      passed,
      failed,
      ok: failed === 0 && rows.length > 0,
      rows,
    };
  });

const recordedEquivalentIds = new Set([reviewedEquivalentId]);

const computeLadderTotals = (input: {
  readonly results: ReadonlyArray<MutationResult>;
  readonly entriesById: ReadonlyMap<string, HoldoutEntryLike>;
}): LadderTotals => {
  let compileTotal = 0;
  let compileKilled = 0;
  let lintTotal = 0;
  let lintKilled = 0;
  let holdTotal = 0;
  let holdKilled = 0;
  for (const row of input.results) {
    const entry = input.entriesById.get(row.id);
    if (entry === undefined || recordedEquivalentIds.has(row.id)) continue;
    const killed = row.actualOutcome === "killed" ? 1 : 0;
    if (entry.ladder === "WontCompile") {
      compileTotal += 1;
      compileKilled += killed;
    } else if (entry.ladder === "WontLint") {
      lintTotal += 1;
      lintKilled += killed;
    } else {
      holdTotal += 1;
      holdKilled += killed;
    }
  }
  return {
    WontCompile: { total: compileTotal, killed: compileKilled },
    WontLint: { total: lintTotal, killed: lintKilled },
    WontHold: { total: holdTotal, killed: holdKilled },
  };
};

const replayProjectedEntries = (input: {
  readonly projected: MutationManifest;
  readonly entriesById: ReadonlyMap<string, HoldoutEntryLike>;
  readonly sourceRoot: string;
  readonly checkCmd: string;
  readonly checkArgs: ReadonlyArray<string>;
  readonly timeoutMs: number;
  readonly deps?: MutateRunnerDeps;
  readonly redactErrors: boolean;
}): Effect.Effect<
  {
    readonly replay: MutationReplayReport;
    readonly byLadder: LadderTotals;
  },
  string
> =>
  Effect.gen(function* () {
    const replay = yield* Effect.mapError(
      runMutationReplay({
        projected: input.projected,
        options: {
          mode: "mutate",
          sourceRoot: input.sourceRoot,
          checkCmd: input.checkCmd,
          checkArgs: input.checkArgs,
          timeoutMs: input.timeoutMs,
          json: true,
        },
        ...(input.deps === undefined ? {} : { deps: input.deps }),
      }),
      (err) =>
        input.redactErrors
          ? "holdout replay failed (pass --holdout-details to inspect)"
          : err
    );
    const byLadder = computeLadderTotals({
      results: replay.results,
      entriesById: input.entriesById,
    });
    return { replay, byLadder };
  });

export const bugReplayIoOps = {
  assignEvalSplits,
  computeEscalationSummary,
  computeLadderTotals,
  decodeUtf8Strict,
  digestsEqualConstantTime,
  evalDigestForId,
  filterEntriesBySplit,
  isPathInsideRoot,
  mutationSignature,
  parseSha256Pin,
  parseSplitFlag,
  parseStrictIntFlag,
  readFlagValue,
  readHoldoutRegularBytes,
  readUtf8File,
  replayProjectedEntries,
  resolveExistingDirReal,
  sha256Bytes,
  validateEntryCore,
  verifyEntriesTargets,
};
