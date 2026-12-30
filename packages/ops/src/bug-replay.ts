import { createHash } from "node:crypto";
import {
  mkdtempSync,
  readFileSync,
  realpathSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { parseStrictJson } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  DEFAULT_TIMEOUT_MS,
  ExpectedOutcomeSchema,
  type MutateRunnerDeps,
  type MutationManifest,
  type MutationReplayReport,
  applyExactSingleMatch,
  formatMutationReport,
  rejectPathTraversal,
  resolvePathWithinRoot,
  restoreExactSingleMatch,
  runMutationReplay,
  validateSafeRelativePath,
} from "./kcheck-bench.ts";

export const DEFAULT_HOLDOUT_FRACTION = 0.2;
export const DEFAULT_HOLDOUT_SEED = "proofseam-591-v1";
export const DEFAULT_BUG_REPLAY_MANIFEST_PATH =
  "packages/ops/src/bug-replay.manifest.json";

const STRICT_DECODE = { onExcessProperty: "error" } as const;
const UNSIGNED_INT_RE = /^[0-9]+$/u;
const MUTATION_ID_RE = /^[A-Za-z0-9._-]+$/u;
const SOURCE_REF_RE = /^[A-Za-z0-9._:#/-]+$/u;

const PositiveInt = S.Int.check(S.isGreaterThanOrEqualTo(1));

export const BugProvenanceSchema = S.Literals([
  "pr-590-named",
  "pr-590-reconstructed",
  "commit-fix",
  "soundness-fixture",
]);
export type BugProvenance = typeof BugProvenanceSchema.Type;

export const BugSubsystemSchema = S.Literals([
  "kcheck",
  "witness",
  "verifier",
  "contract",
  "ops",
  "core",
]);
export type BugSubsystem = typeof BugSubsystemSchema.Type;

export const BugSplitSchema = S.Literals(["dev", "sealed-holdout"]);
export type BugSplit = typeof BugSplitSchema.Type;

export const BugSplitFilterSchema = S.Literals([
  "dev",
  "sealed-holdout",
  "all",
]);
export type BugSplitFilter = typeof BugSplitFilterSchema.Type;

export const EscalationLadderSchema = S.Literals([
  "WontCompile",
  "WontLint",
  "WontHold",
]);
export type EscalationLadder = typeof EscalationLadderSchema.Type;

export const BugReplayEntrySchema = S.Struct({
  id: S.NonEmptyString.check(S.isPattern(MUTATION_ID_RE)),
  sourceRef: S.NonEmptyString.check(S.isPattern(SOURCE_REF_RE)),
  provenance: BugProvenanceSchema,
  subsystem: BugSubsystemSchema,
  split: BugSplitSchema,
  ladder: EscalationLadderSchema,
  oracle: S.NonEmptyString,
  knownBadSoundness: S.Boolean,
  file: S.NonEmptyString,
  find: S.NonEmptyString,
  replace: S.String,
  expectedOutcome: ExpectedOutcomeSchema,
});
export type BugReplayEntry = typeof BugReplayEntrySchema.Type;

export const BugReplayManifestSchema = S.Struct({
  version: S.Literal(1),
  holdoutSeed: S.NonEmptyString,
  holdoutFraction: S.Literal(DEFAULT_HOLDOUT_FRACTION),
  mutations: S.NonEmptyArray(BugReplayEntrySchema),
});
export type BugReplayManifest = typeof BugReplayManifestSchema.Type;

export const BugReplaySummaryCommandSchema = S.Struct({
  mode: S.Literal("summary"),
  manifestPath: S.NonEmptyString,
  json: S.Boolean,
});
export type BugReplaySummaryCommand = typeof BugReplaySummaryCommandSchema.Type;

export const BugReplayVerifyCommandSchema = S.Struct({
  mode: S.Literal("verify"),
  manifestPath: S.NonEmptyString,
  sourceRoot: S.NonEmptyString,
  split: BugSplitFilterSchema,
  json: S.Boolean,
});
export type BugReplayVerifyCommand = typeof BugReplayVerifyCommandSchema.Type;

export const BugReplayExportCommandSchema = S.Struct({
  mode: S.Literal("export-manifest"),
  manifestPath: S.NonEmptyString,
  split: BugSplitFilterSchema,
  outPath: S.optionalKey(S.NonEmptyString),
});
export type BugReplayExportCommand = typeof BugReplayExportCommandSchema.Type;

export const BugReplayRunCommandSchema = S.Struct({
  mode: S.Literal("replay"),
  manifestPath: S.NonEmptyString,
  sourceRoot: S.NonEmptyString,
  split: BugSplitFilterSchema,
  checkCmd: S.NonEmptyString,
  checkArgs: S.Array(S.String),
  timeoutMs: PositiveInt,
  json: S.Boolean,
});
export type BugReplayRunCommand = typeof BugReplayRunCommandSchema.Type;

export const BugReplayCommandSchema = S.Union([
  BugReplaySummaryCommandSchema,
  BugReplayVerifyCommandSchema,
  BugReplayExportCommandSchema,
  BugReplayRunCommandSchema,
]);
export type BugReplayCommand = typeof BugReplayCommandSchema.Type;

export interface EscalationSummary {
  readonly total: number;
  readonly devCount: number;
  readonly holdoutCount: number;
  readonly holdoutRatio: number;
  readonly knownBadSoundnessCount: number;
  readonly byLadder: {
    readonly WontCompile: number;
    readonly WontLint: number;
    readonly WontHold: number;
  };
  readonly byProvenance: {
    readonly "pr-590-named": number;
    readonly "pr-590-reconstructed": number;
    readonly "commit-fix": number;
    readonly "soundness-fixture": number;
  };
  readonly bySubsystem: {
    readonly kcheck: number;
    readonly witness: number;
    readonly verifier: number;
    readonly contract: number;
    readonly ops: number;
    readonly core: number;
  };
  readonly holdoutIds: ReadonlyArray<string>;
}

export interface TargetVerificationRow {
  readonly id: string;
  readonly file: string;
  readonly split: BugSplit;
  readonly ladder: EscalationLadder;
  readonly matchedOnce: boolean;
  readonly restoredExact: boolean;
  readonly ok: boolean;
}

export interface TargetVerificationReport {
  readonly total: number;
  readonly passed: number;
  readonly failed: number;
  readonly ok: boolean;
  readonly rows: ReadonlyArray<TargetVerificationRow>;
}

export interface BugReplayExecutionReport {
  readonly split: BugSplitFilter;
  readonly summary: EscalationSummary;
  readonly replay: MutationReplayReport;
  readonly byLadder: {
    readonly WontCompile: { readonly total: number; readonly killed: number };
    readonly WontLint: { readonly total: number; readonly killed: number };
    readonly WontHold: { readonly total: number; readonly killed: number };
  };
  readonly ok: boolean;
}

const decodeBugReplayManifest = S.decodeUnknownResult(
  BugReplayManifestSchema,
  STRICT_DECODE
);
const decodeBugReplayCommand = S.decodeUnknownResult(
  BugReplayCommandSchema,
  STRICT_DECODE
);
const encodeJsonPretty = S.encodeSync(
  S.fromJsonString(S.Unknown, { space: 2 })
);

const sha256Hex = (input: string): string =>
  createHash("sha256").update(input, "utf8").digest("hex");

const readUtf8File = (filePath: string): Result.Result<string, string> =>
  Result.try({
    try: () => readFileSync(filePath, "utf8"),
    catch: (err) =>
      `failed to read file ${filePath}: ${err instanceof Error ? err.message : String(err)}`,
  });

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
  if (!UNSIGNED_INT_RE.test(raw)) {
    return Result.fail(`flag ${flag} requires a positive integer: ${raw}`);
  }
  const num = Number(raw);
  if (!Number.isSafeInteger(num) || num < 1) {
    return Result.fail(`flag ${flag} must be a positive safe integer: ${raw}`);
  }
  return Result.succeed(num);
};

const parseSplitFlag = (raw: string): Result.Result<BugSplitFilter, string> => {
  if (raw === "dev" || raw === "sealed-holdout" || raw === "all") {
    return Result.succeed(raw);
  }
  return Result.fail(
    `invalid --split value: ${raw} (expected dev, sealed-holdout, or all)`
  );
};

export const holdoutDigestForId = (input: {
  readonly seed: string;
  readonly id: string;
}): string => sha256Hex(`${input.seed}:${input.id}`);

export const assignHoldoutSplits = (input: {
  readonly ids: ReadonlyArray<string>;
  readonly seed: string;
  readonly holdoutFraction?: number;
}): Result.Result<ReadonlyMap<string, BugSplit>, string> => {
  const { ids, seed } = input;
  const fraction = input.holdoutFraction ?? DEFAULT_HOLDOUT_FRACTION;
  if (seed === "") {
    return Result.fail("holdout seed must be non-empty");
  }
  if (!Number.isFinite(fraction) || fraction <= 0 || fraction >= 1) {
    return Result.fail("holdout fraction must be strictly between 0 and 1");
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
  const exactHoldout = ids.length * fraction;
  const holdoutCount = Math.round(exactHoldout);
  if (Math.abs(exactHoldout - holdoutCount) > 1e-9) {
    return Result.fail(
      `corpus size ${String(ids.length)} does not partition cleanly at fraction ${String(fraction)}`
    );
  }
  const ranked = Arr.sort(
    Arr.map(ids, (id) => ({
      id,
      digest: holdoutDigestForId({ seed, id }),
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
    out.set(row.id, i < holdoutCount ? "sealed-holdout" : "dev");
  }
  return Result.succeed(out);
};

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
    const seenIds = new Set<string>();
    const ids: Array<string> = [];
    for (const entry of manifest.mutations) {
      if (seenIds.has(entry.id)) {
        return yield* Result.fail(`duplicate mutation id: ${entry.id}`);
      }
      seenIds.add(entry.id);
      ids.push(entry.id);
      yield* validateSafeRelativePath(entry.file);
      if (entry.find === entry.replace) {
        return yield* Result.fail(
          `no-op mutation ${entry.id}: find and replace are identical`
        );
      }
      if (entry.knownBadSoundness && entry.expectedOutcome !== "killed") {
        return yield* Result.fail(
          `known-bad soundness fixture ${entry.id} must have expectedOutcome=killed`
        );
      }
      if (Str.trim(entry.oracle) === "") {
        return yield* Result.fail(
          `mutation ${entry.id} must specify a non-blank oracle`
        );
      }
    }
    const expectedSplits = yield* assignHoldoutSplits({
      ids,
      seed: manifest.holdoutSeed,
      holdoutFraction: manifest.holdoutFraction,
    });
    for (const entry of manifest.mutations) {
      const assigned = expectedSplits.get(entry.id);
      if (assigned !== entry.split) {
        return yield* Result.fail(
          `split integrity mismatch for ${entry.id}: manifest=${entry.split} expected=${assigned ?? "<none>"}`
        );
      }
    }
    return manifest;
  });

export const filterEntriesBySplit = (input: {
  readonly manifest: BugReplayManifest;
  readonly split: BugSplitFilter;
}): ReadonlyArray<BugReplayEntry> =>
  input.split === "all"
    ? input.manifest.mutations
    : Arr.filter(
        input.manifest.mutations,
        (entry) => entry.split === input.split
      );

export const toKcheckBenchManifest = (input: {
  readonly manifest: BugReplayManifest;
  readonly split: BugSplitFilter;
}): Result.Result<MutationManifest, string> => {
  const filtered = filterEntriesBySplit(input);
  const first = filtered[0];
  if (first === undefined) {
    return Result.fail(`split ${input.split} selected 0 mutation entries`);
  }
  const rest = Arr.map(Arr.drop(filtered, 1), (entry) => ({
    id: entry.id,
    file: entry.file,
    find: entry.find,
    replace: entry.replace,
    expectedOutcome: entry.expectedOutcome,
  }));
  return Result.succeed({
    version: 1,
    mutations: [
      {
        id: first.id,
        file: first.file,
        find: first.find,
        replace: first.replace,
        expectedOutcome: first.expectedOutcome,
      },
      ...rest,
    ],
  });
};

export const computeEscalationSummary = (
  manifest: BugReplayManifest
): EscalationSummary => {
  let devCount = 0;
  let holdoutCount = 0;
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
  const holdoutIds: Array<string> = [];

  for (const entry of manifest.mutations) {
    if (entry.split === "dev") devCount += 1;
    else {
      holdoutCount += 1;
      holdoutIds.push(entry.id);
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
    total,
    devCount,
    holdoutCount,
    holdoutRatio: Option.getOrElse(Num.divide(holdoutCount, total), () => 0),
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
    holdoutIds: Arr.sort(holdoutIds, Str.Order),
  };
};

export const verifyBugReplayTargets = (input: {
  readonly manifest: BugReplayManifest;
  readonly sourceRoot: string;
  readonly split: BugSplitFilter;
}): Result.Result<TargetVerificationReport, string> =>
  Result.gen(function* () {
    yield* rejectPathTraversal(input.sourceRoot);
    const sourceReal = yield* Result.try({
      try: () => {
        const st = statSync(input.sourceRoot);
        if (!st.isDirectory()) return "";
        return realpathSync(input.sourceRoot);
      },
      catch: () => `source root directory does not exist: ${input.sourceRoot}`,
    });
    if (sourceReal === "") {
      return yield* Result.fail(
        `source root directory does not exist: ${input.sourceRoot}`
      );
    }
    const entries = filterEntriesBySplit({
      manifest: input.manifest,
      split: input.split,
    });
    const rows: Array<TargetVerificationRow> = [];
    let passed = 0;
    let failed = 0;

    for (const entry of entries) {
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

export const runBugReplay = (input: {
  readonly options: BugReplayRunCommand;
  readonly deps?: MutateRunnerDeps;
}): Effect.Effect<BugReplayExecutionReport, string> =>
  Effect.gen(function* () {
    const { options } = input;
    const prepared = yield* Effect.fromResult(
      Result.gen(function* () {
        yield* rejectPathTraversal(options.manifestPath);
        yield* rejectPathTraversal(options.sourceRoot);
        yield* rejectPathTraversal(options.checkCmd);
        const raw = yield* readUtf8File(options.manifestPath);
        const manifest = yield* parseBugReplayManifest(raw);
        const projected = yield* toKcheckBenchManifest({
          manifest,
          split: options.split,
        });
        const summary = computeEscalationSummary(manifest);
        const entriesById = new Map<string, BugReplayEntry>();
        for (const entry of manifest.mutations) {
          entriesById.set(entry.id, entry);
        }
        return { manifest, projected, summary, entriesById };
      })
    );

    const replay = yield* Effect.acquireUseRelease(
      Effect.fromResult(
        Result.try({
          try: () => {
            const dir = mkdtempSync(join(tmpdir(), "proofseam-bug-replay-"));
            const projectedPath = join(dir, "manifest.json");
            writeFileSync(
              projectedPath,
              `${encodeJsonPretty(prepared.projected)}\n`,
              "utf8"
            );
            return { dir, projectedPath };
          },
          catch: (err) =>
            `failed to stage projected mutation manifest: ${err instanceof Error ? err.message : String(err)}`,
        })
      ),
      ({ projectedPath }) =>
        runMutationReplay({
          options: {
            mode: "mutate",
            manifestPath: projectedPath,
            sourceRoot: options.sourceRoot,
            checkCmd: options.checkCmd,
            checkArgs: options.checkArgs,
            timeoutMs: options.timeoutMs,
            json: true,
          },
          ...(input.deps === undefined ? {} : { deps: input.deps }),
        }),
      ({ dir }) =>
        Effect.sync(() => {
          rmSync(dir, { recursive: true, force: true });
        })
    );

    let compileTotal = 0;
    let compileKilled = 0;
    let lintTotal = 0;
    let lintKilled = 0;
    let holdTotal = 0;
    let holdKilled = 0;
    for (const row of replay.results) {
      const entry = prepared.entriesById.get(row.id);
      if (entry === undefined) continue;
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
      split: options.split,
      summary: prepared.summary,
      replay,
      byLadder: {
        WontCompile: { total: compileTotal, killed: compileKilled },
        WontLint: { total: lintTotal, killed: lintKilled },
        WontHold: { total: holdTotal, killed: holdKilled },
      },
      ok: replay.ok,
    };
  });

export const parseBugReplayArgs = (
  argv: ReadonlyArray<string>
): Result.Result<BugReplayCommand, string> =>
  Result.gen(function* () {
    const mode = argv[0];
    const args = Arr.drop(argv, 1);
    if (
      mode !== "summary" &&
      mode !== "verify" &&
      mode !== "export-manifest" &&
      mode !== "replay"
    ) {
      return yield* Result.fail(
        `unknown or missing subcommand: ${mode ?? "<none>"} (expected summary, verify, export-manifest, or replay)`
      );
    }

    let manifestPath: string | undefined;
    let sourceRoot: string | undefined;
    let split: BugSplitFilter | undefined;
    let outPath: string | undefined;
    let checkCmd: string | undefined;
    const checkArgs: Array<string> = [];
    let timeoutMs: number | undefined;
    let json = false;

    for (let i = 0; i < args.length; i += 1) {
      const arg = args[i] ?? "";
      if (arg === "--manifest") {
        if (manifestPath !== undefined)
          return yield* Result.fail("duplicate --manifest flag");
        manifestPath = yield* rejectPathTraversal(
          yield* readFlagValue(args, i, arg)
        );
        i += 1;
        continue;
      }
      if (arg === "--source-root") {
        if (sourceRoot !== undefined)
          return yield* Result.fail("duplicate --source-root flag");
        sourceRoot = yield* rejectPathTraversal(
          yield* readFlagValue(args, i, arg)
        );
        i += 1;
        continue;
      }
      if (arg === "--split") {
        if (split !== undefined)
          return yield* Result.fail("duplicate --split flag");
        split = yield* parseSplitFlag(yield* readFlagValue(args, i, arg));
        i += 1;
        continue;
      }
      if (arg === "--out") {
        if (outPath !== undefined)
          return yield* Result.fail("duplicate --out flag");
        outPath = yield* rejectPathTraversal(
          yield* readFlagValue(args, i, arg)
        );
        i += 1;
        continue;
      }
      if (arg === "--check-cmd") {
        if (checkCmd !== undefined)
          return yield* Result.fail("duplicate --check-cmd flag");
        checkCmd = yield* rejectPathTraversal(
          yield* readFlagValue(args, i, arg)
        );
        i += 1;
        continue;
      }
      if (arg === "--check-arg") {
        checkArgs.push(yield* readFlagValue(args, i, arg));
        i += 1;
        continue;
      }
      if (arg === "--timeout-ms") {
        if (timeoutMs !== undefined)
          return yield* Result.fail("duplicate --timeout-ms flag");
        timeoutMs = yield* parseStrictIntFlag(
          arg,
          yield* readFlagValue(args, i, arg)
        );
        i += 1;
        continue;
      }
      if (arg === "--json") {
        json = true;
        continue;
      }
      return yield* Result.fail(`unknown ${mode} flag: ${arg}`);
    }

    const resolvedManifest = manifestPath ?? DEFAULT_BUG_REPLAY_MANIFEST_PATH;
    if (mode === "summary") {
      return yield* Result.mapError(
        decodeBugReplayCommand({ mode, manifestPath: resolvedManifest, json }),
        (err) => err.message
      );
    }
    if (mode === "verify") {
      return yield* Result.mapError(
        decodeBugReplayCommand({
          mode,
          manifestPath: resolvedManifest,
          sourceRoot: sourceRoot ?? ".",
          split: split ?? "all",
          json,
        }),
        (err) => err.message
      );
    }
    if (mode === "export-manifest") {
      return yield* Result.mapError(
        decodeBugReplayCommand({
          mode,
          manifestPath: resolvedManifest,
          split: split ?? "dev",
          ...(outPath === undefined ? {} : { outPath }),
        }),
        (err) => err.message
      );
    }
    return yield* Result.mapError(
      decodeBugReplayCommand({
        mode,
        manifestPath: resolvedManifest,
        sourceRoot: sourceRoot ?? ".",
        split: split ?? "dev",
        checkCmd,
        checkArgs,
        timeoutMs: timeoutMs ?? DEFAULT_TIMEOUT_MS,
        json,
      }),
      (err) => err.message
    );
  });

export const formatEscalationSummary = (summary: EscalationSummary): string =>
  `${Arr.join(
    [
      `total=${String(summary.total)} dev=${String(summary.devCount)} sealed_holdout=${String(summary.holdoutCount)} ratio=${summary.holdoutRatio.toFixed(2)} known_bad_soundness=${String(summary.knownBadSoundnessCount)}`,
      `ladder: WontCompile=${String(summary.byLadder.WontCompile)} WontLint=${String(summary.byLadder.WontLint)} WontHold=${String(summary.byLadder.WontHold)}`,
      `provenance: pr-590-named=${String(summary.byProvenance["pr-590-named"])} pr-590-reconstructed=${String(summary.byProvenance["pr-590-reconstructed"])} commit-fix=${String(summary.byProvenance["commit-fix"])} soundness-fixture=${String(summary.byProvenance["soundness-fixture"])}`,
      `subsystems: kcheck=${String(summary.bySubsystem.kcheck)} witness=${String(summary.bySubsystem.witness)} verifier=${String(summary.bySubsystem.verifier)} contract=${String(summary.bySubsystem.contract)} ops=${String(summary.bySubsystem.ops)} core=${String(summary.bySubsystem.core)}`,
      `sealed_holdout_ids: ${Arr.join(summary.holdoutIds, ",")}`,
    ],
    "\n"
  )}\n`;

export const formatTargetVerification = (
  report: TargetVerificationReport
): string => {
  const lines: Array<string> = [
    `total=${String(report.total)} passed=${String(report.passed)} failed=${String(report.failed)} ok=${String(report.ok)}`,
  ];
  for (const row of report.rows) {
    lines.push(
      `${row.id}\t${row.split}\t${row.ladder}\t${row.file}\tmatch=${String(row.matchedOnce)}\trestored=${String(row.restoredExact)}\tok=${String(row.ok)}`
    );
  }
  return `${Arr.join(lines, "\n")}\n`;
};

export const runBugReplayCli = (input: {
  readonly argv: ReadonlyArray<string>;
  readonly deps?: MutateRunnerDeps;
}): Effect.Effect<{
  readonly exitCode: number;
  readonly stdout: string;
  readonly stderr: string;
}> =>
  Effect.gen(function* () {
    const parsed = parseBugReplayArgs(input.argv);
    if (Result.isFailure(parsed)) {
      return {
        exitCode: 2,
        stdout: "",
        stderr: `error: ${parsed.failure}\n`,
      };
    }
    const command = parsed.success;
    if (command.mode === "summary") {
      const outcome = Result.gen(function* () {
        yield* rejectPathTraversal(command.manifestPath);
        const raw = yield* readUtf8File(command.manifestPath);
        const manifest = yield* parseBugReplayManifest(raw);
        return computeEscalationSummary(manifest);
      });
      if (Result.isFailure(outcome)) {
        return {
          exitCode: 1,
          stdout: "",
          stderr: `error: ${outcome.failure}\n`,
        };
      }
      const stdout = command.json
        ? `${encodeJsonPretty(outcome.success)}\n`
        : formatEscalationSummary(outcome.success);
      return { exitCode: 0, stdout, stderr: "" };
    }
    if (command.mode === "verify") {
      const outcome = Result.gen(function* () {
        yield* rejectPathTraversal(command.manifestPath);
        const raw = yield* readUtf8File(command.manifestPath);
        const manifest = yield* parseBugReplayManifest(raw);
        return yield* verifyBugReplayTargets({
          manifest,
          sourceRoot: command.sourceRoot,
          split: command.split,
        });
      });
      if (Result.isFailure(outcome)) {
        return {
          exitCode: 1,
          stdout: "",
          stderr: `error: ${outcome.failure}\n`,
        };
      }
      const stdout = command.json
        ? `${encodeJsonPretty(outcome.success)}\n`
        : formatTargetVerification(outcome.success);
      return { exitCode: outcome.success.ok ? 0 : 1, stdout, stderr: "" };
    }
    if (command.mode === "export-manifest") {
      const outcome = Result.gen(function* () {
        yield* rejectPathTraversal(command.manifestPath);
        const raw = yield* readUtf8File(command.manifestPath);
        const manifest = yield* parseBugReplayManifest(raw);
        const projected = yield* toKcheckBenchManifest({
          manifest,
          split: command.split,
        });
        const body = `${encodeJsonPretty(projected)}\n`;
        const outPath = command.outPath;
        if (outPath !== undefined) {
          yield* Result.try({
            try: () => writeFileSync(outPath, body, "utf8"),
            catch: (err) =>
              `failed to write exported manifest ${outPath}: ${err instanceof Error ? err.message : String(err)}`,
          });
          return "";
        }
        return body;
      });
      if (Result.isFailure(outcome)) {
        return {
          exitCode: 1,
          stdout: "",
          stderr: `error: ${outcome.failure}\n`,
        };
      }
      return { exitCode: 0, stdout: outcome.success, stderr: "" };
    }
    const replayOutcome = yield* Effect.result(
      runBugReplay({
        options: command,
        ...(input.deps === undefined ? {} : { deps: input.deps }),
      })
    );
    if (Result.isFailure(replayOutcome)) {
      return {
        exitCode: 1,
        stdout: "",
        stderr: `error: ${replayOutcome.failure}\n`,
      };
    }
    const stdout = command.json
      ? `${encodeJsonPretty(replayOutcome.success)}\n`
      : `${formatEscalationSummary(replayOutcome.success.summary)}${formatMutationReport(replayOutcome.success.replay)}`;
    return {
      exitCode: replayOutcome.success.ok ? 0 : 1,
      stdout,
      stderr: "",
    };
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
  const outcome = Effect.runSync(
    runBugReplayCli({ argv: process.argv.slice(2) })
  );
  if (outcome.stdout !== "") process.stdout.write(outcome.stdout);
  if (outcome.stderr !== "") process.stderr.write(outcome.stderr);
  process.exitCode = outcome.exitCode;
}
