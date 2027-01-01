import { createHash, timingSafeEqual } from "node:crypto";
import {
  closeSync,
  constants,
  fstatSync,
  ftruncateSync,
  lstatSync,
  openSync,
  readFileSync,
  readSync,
  realpathSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { basename, dirname, join, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";

import { parseStrictJson } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  DEFAULT_TIMEOUT_MS,
  EquivalenceFields,
  type EquivalenceSummary,
  equivalenceSummary,
  formatEquivalence,
  validEquivalence,
  reviewedEquivalentId,
  ExpectedOutcomeSchema,
  type MutateRunnerDeps,
  type MutationManifest,
  type MutationReplayReport,
  type MutationResult,
  applyExactSingleMatch,
  formatMutationReport,
  rejectPathTraversal,
  resolvePathWithinRoot,
  restoreExactSingleMatch,
  runMutationReplay,
  validateSafeRelativePath,
} from "./kcheck-bench.ts";

const recordedEquivalentIds = new Set([reviewedEquivalentId]);
const recordedEquivalentCount = 1;

const recordedOutcomes: ReadonlyMap<string, typeof ExpectedOutcomeSchema.Type> =
  new Map(
    Rec.toEntries({
      "pr590-skipped-type-check": "killed",
      "pr590-wrong-param-index": "killed",
      "pr590-mixed-universe-levels": "killed",
      "pr590-early-exit-unbounded": "killed",
      "pr590-skip-direct-walk-charge": "killed",
      "pr590-direct-span-overflow": "killed",
      "pr590-spine-shrink-oom": "killed",
      "pr590-fit-bvar-ignore-none": "survived",
      "pr590-fit-ignore-const-name": "killed",
      "pr590-fit-skip-current-scope": "killed",
      "pr590-reach-skip-uses-far": "killed",
      "pr590-enter-binder-drop-domain-level": "killed",
      "pr590-check-pi-box-new": "killed",
      "pr590-expect-tel-skip-rooted": "killed",
      "pr590-step-cached-skip-strict-fail": "killed",
      "pr590-held-niche-contract-break": "killed",
      "witness-618-accept-unread-field": "killed",
      "witness-618-missing-evaluator-skip": "killed",
      "witness-602-unhandled-syntax-ignored": "killed",
      "contract-607-skip-nondet-check": "killed",
      "contract-strict-json-dup-key": "killed",
      "verifier-forbidden-decls-skip-missing": "killed",
      "ops-621-allow-dup-constructor": "killed",
      "core-ceil-div-zero-bypass": "killed",
      "core-bps-scale-compile-break": "killed",
    } as const)
  );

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

export const DEFAULT_EVAL_FRACTION = 0.2;
export const DEFAULT_EVAL_SEED = "proofseam-591-v1";
export const DEFAULT_BUG_REPLAY_MANIFEST_PATH =
  "packages/ops/src/bug-replay.manifest.json";
export const MAX_HOLDOUT_MANIFEST_BYTES = 1024 * 1024;
const DEFAULT_REPO_ROOT = resolve(
  dirname(fileURLToPath(import.meta.url)),
  "../../.."
);

const STRICT_DECODE = { onExcessProperty: "error" } as const;
const UNSIGNED_INT_RE = /^[0-9]+$/u;
const MUTATION_ID_RE = /^[A-Za-z0-9._-]+$/u;
const SOURCE_REF_RE = /^[A-Za-z0-9._:#/-]+$/u;
const SHA256_HEX_RE = /^[0-9a-f]{64}$/u;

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

export const BugSplitSchema = S.Literals(["dev", "eval"]);
export type BugSplit = typeof BugSplitSchema.Type;

export const BugSplitFilterSchema = S.Literals(["dev", "eval", "all"]);
export type BugSplitFilter = typeof BugSplitFilterSchema.Type;

export const EscalationLadderSchema = S.Literals([
  "WontCompile",
  "WontLint",
  "WontHold",
]);
export type EscalationLadder = typeof EscalationLadderSchema.Type;

const BugReplayEntryCoreFields = {
  id: S.NonEmptyString.check(S.isPattern(MUTATION_ID_RE)),
  sourceRef: S.NonEmptyString.check(S.isPattern(SOURCE_REF_RE)),
  provenance: BugProvenanceSchema,
  subsystem: BugSubsystemSchema,
  ladder: EscalationLadderSchema,
  oracle: S.NonEmptyString,
  knownBadSoundness: S.Boolean,
  file: S.NonEmptyString,
  find: S.NonEmptyString,
  replace: S.String,
  expectedOutcome: ExpectedOutcomeSchema,
};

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
  holdoutManifestPath: S.optionalKey(S.NonEmptyString),
  holdoutSha256: S.optionalKey(
    S.NonEmptyString.check(S.isPattern(SHA256_HEX_RE))
  ),
  holdoutDetails: S.optionalKey(S.Boolean),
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
  holdoutManifestPath: S.optionalKey(S.NonEmptyString),
  holdoutSha256: S.optionalKey(
    S.NonEmptyString.check(S.isPattern(SHA256_HEX_RE))
  ),
  holdoutDetails: S.optionalKey(S.Boolean),
  compareRecorded: S.optionalKey(S.Boolean),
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

export interface EscalationSummary extends EquivalenceSummary {
  readonly total: number;
  readonly devCount: number;
  readonly evalCount: number;
  readonly evalRatio: number;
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
}

interface LadderTotals {
  readonly WontCompile: { readonly total: number; readonly killed: number };
  readonly WontLint: { readonly total: number; readonly killed: number };
  readonly WontHold: { readonly total: number; readonly killed: number };
}

export interface TargetVerificationRow {
  readonly id: string;
  readonly file: string;
  readonly split: BugSplit | "private";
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

interface HoldoutVerifyReport {
  readonly kind: "holdout";
  readonly manifestSha256: string;
  readonly total: number;
  readonly passed: number;
  readonly failed: number;
  readonly ok: boolean;
  readonly rows?: ReadonlyArray<TargetVerificationRow>;
}

interface HoldoutReplayReport {
  readonly sourceUnchanged: boolean;
  readonly kind: "holdout";
  readonly manifestSha256: string;
  readonly total: number;
  readonly killed: number;
  readonly survived: number;
  readonly timedOut: number;
  readonly mismatchedExpected: number;
  readonly byLadder: LadderTotals;
  readonly ok: boolean;
  readonly results?: ReadonlyArray<MutationResult>;
}

export interface BugReplayExecutionReport {
  readonly split: BugSplitFilter;
  readonly summary: EscalationSummary;
  readonly changedOutcomes: ReadonlyArray<string>;
  readonly replay: MutationReplayReport;
  readonly byLadder: LadderTotals;
  readonly ok: boolean;
}

interface LoadedHoldoutManifest {
  readonly manifest: HoldoutManifest;
  readonly manifestSha256: string;
}

const decodeBugReplayManifest = S.decodeUnknownResult(
  BugReplayManifestSchema,
  STRICT_DECODE
);
const decodeHoldoutManifest = S.decodeUnknownResult(
  HoldoutManifestSchema,
  STRICT_DECODE
);
const decodeBugReplayCommand = S.decodeUnknownResult(
  BugReplayCommandSchema,
  STRICT_DECODE
);
const encodeJsonPretty = S.encodeSync(
  S.fromJsonString(S.Unknown, { space: 2 })
);
const encodeJsonCompact = S.encodeSync(S.fromJsonString(S.Unknown));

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
  if (raw === "dev" || raw === "eval" || raw === "all") {
    return Result.succeed(raw);
  }
  return Result.fail(
    `invalid --split value: ${raw} (expected dev, eval, or all)`
  );
};

const parseSha256Pin = (raw: string): Result.Result<string, string> => {
  if (!SHA256_HEX_RE.test(raw)) {
    return Result.fail(
      "invalid --holdout-sha256 digest: expected 64 lowercase hex characters"
    );
  }
  return Result.succeed(raw);
};

export const evalDigestForId = (input: {
  readonly seed: string;
  readonly id: string;
}): string => sha256Hex(`${input.seed}:${input.id}`);

export const assignEvalSplits = (input: {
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
  entry: Pick<HoldoutEntry, "file" | "find" | "replace">
): string => encodeJsonCompact([entry.file, entry.find, entry.replace]);

const validateEntryCore = (
  entries: ReadonlyArray<HoldoutEntry>,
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
    const ids = yield* validateEntryCore(manifest.mutations, { redact: false });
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
    const expectedSplits = yield* assignEvalSplits({
      ids,
      seed: manifest.evalSeed,
      evalFraction: manifest.evalFraction,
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
      yield* parseSha256Pin(expectedSha256);
    }
    const manifestSha256 = sha256Bytes(exactBytes);
    if (
      expectedSha256 !== undefined &&
      !digestsEqualConstantTime(manifestSha256, expectedSha256)
    ) {
      return yield* Result.fail("holdout manifest SHA-256 mismatch");
    }
    const rawJson = yield* Result.mapError(
      decodeUtf8Strict(exactBytes),
      () => "holdout manifest is not valid UTF-8"
    );
    const parsed = yield* Result.mapError(
      parseStrictJson(rawJson),
      () => "holdout manifest is not valid strict JSON"
    );
    const manifest = yield* Result.mapError(
      decodeHoldoutManifest(parsed),
      () => "holdout manifest failed schema validation"
    );
    yield* validateEntryCore(manifest.mutations, { redact: true });
    return { manifest, manifestSha256 };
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

const readHoldoutManifestOnce = (input: {
  readonly manifestPath: string;
  readonly sourceRoot: string;
  readonly repoRoot?: string;
  readonly expectedSha256?: string;
}): Result.Result<LoadedHoldoutManifest, string> =>
  Result.gen(function* () {
    if (Result.isFailure(rejectPathTraversal(input.manifestPath))) {
      return yield* Result.fail("holdout manifest path is invalid");
    }
    if (Result.isFailure(rejectPathTraversal(input.sourceRoot))) {
      return yield* Result.fail("source root path is invalid");
    }
    if (input.expectedSha256 !== undefined) {
      yield* parseSha256Pin(input.expectedSha256);
    }
    const repoRootReal = yield* resolveExistingDirReal(
      input.repoRoot ?? DEFAULT_REPO_ROOT,
      "repository root directory"
    );
    const sourceRootReal = yield* resolveExistingDirReal(
      input.sourceRoot,
      "source root directory"
    );
    const candidateAbs = resolve(input.manifestPath);
    const parentReal = yield* Result.try({
      try: () => realpathSync(dirname(candidateAbs)),
      catch: () => "holdout manifest is missing or unreadable",
    });
    const resolvedCandidate = join(parentReal, basename(candidateAbs));
    if (
      isPathInsideRoot(resolvedCandidate, repoRootReal) ||
      isPathInsideRoot(resolvedCandidate, sourceRootReal)
    ) {
      return yield* Result.fail(
        "holdout manifest path must be outside the repository"
      );
    }
    const lst = yield* Result.try({
      try: () => lstatSync(resolvedCandidate),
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
          candidateAbs,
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
          realpathSync(candidateAbs) !== resolvedCandidate ||
          realpathSync(`/proc/self/fd/${String(fd)}`) !== resolvedCandidate ||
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
    const exactBytes = yield* exactBytesRes;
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

export const computeEscalationSummary = (
  manifest: BugReplayManifest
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
    HoldoutEntry & { readonly split: BugSplit | "private" }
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

export const verifyBugReplayTargets = (input: {
  readonly manifest: BugReplayManifest;
  readonly sourceRoot: string;
  readonly split: BugSplitFilter;
}): Result.Result<TargetVerificationReport, string> =>
  verifyEntriesTargets({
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
      verifyEntriesTargets({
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

const computeLadderTotals = (input: {
  readonly results: ReadonlyArray<MutationResult>;
  readonly entriesById: ReadonlyMap<string, HoldoutEntry>;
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
  readonly entriesById: ReadonlyMap<string, HoldoutEntry>;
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
        yield* rejectPathTraversal(options.manifestPath);
        yield* rejectPathTraversal(options.sourceRoot);
        yield* Result.mapError(
          rejectPathTraversal(options.checkCmd),
          () => "invalid --check-cmd path"
        );
        const raw = yield* readUtf8File(options.manifestPath);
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
        const required = equivalenceSummary(
          filterEntriesBySplit({ manifest, split: options.split })
        );
        if (
          !Arr.every(projected.mutations, validEquivalence) ||
          equivalenceSummary(projected.mutations).equivalent !==
            required.equivalent
        )
          return yield* Result.fail(
            "projected equivalence differs from record"
          );
        const entriesById = new Map<string, BugReplayEntry>();
        for (const entry of manifest.mutations) {
          entriesById.set(entry.id, entry);
        }
        return { projected, summary, entriesById };
      })
    );
    const { replay, byLadder } = yield* replayProjectedEntries({
      projected: prepared.projected,
      entriesById: prepared.entriesById,
      sourceRoot: options.sourceRoot,
      checkCmd: options.checkCmd,
      checkArgs: options.checkArgs,
      timeoutMs: options.timeoutMs,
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
        yield* rejectPathTraversal(options.manifestPath);
        yield* rejectPathTraversal(options.sourceRoot);
        yield* Result.mapError(
          rejectPathTraversal(options.checkCmd),
          () => "invalid --check-cmd path"
        );
        const rawPublic = yield* readUtf8File(options.manifestPath);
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
        const entriesById = new Map<string, HoldoutEntry>();
        for (const entry of loaded.manifest.mutations) {
          entriesById.set(entry.id, entry);
        }
        return {
          projected,
          entriesById,
          manifestSha256: loaded.manifestSha256,
        };
      })
    );
    const { replay, byLadder } = yield* replayProjectedEntries({
      projected: prepared.projected,
      entriesById: prepared.entriesById,
      sourceRoot: options.sourceRoot,
      checkCmd: options.checkCmd,
      checkArgs: options.checkArgs,
      timeoutMs: options.timeoutMs,
      ...(input.deps === undefined ? {} : { deps: input.deps }),
      redactErrors: !showDetails,
    });
    return {
      kind: "holdout",
      manifestSha256: prepared.manifestSha256,
      sourceUnchanged: replay.sourceUnchanged,
      total: replay.total,
      killed: replay.killed,
      survived: replay.survived,
      timedOut: replay.timedOut,
      mismatchedExpected: replay.mismatchedExpected,
      byLadder,
      ok: replay.ok,
      ...(showDetails ? { results: replay.results } : {}),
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
        `unknown or missing subcommand (expected summary, verify, export-manifest, or replay)`
      );
    }

    let manifestPath: string | undefined;
    let sourceRoot: string | undefined;
    let split: BugSplitFilter | undefined;
    let holdoutManifestPath: string | undefined;
    let holdoutSha256: string | undefined;
    let holdoutDetails = false;
    let outPath: string | undefined;
    let checkCmd: string | undefined;
    const checkArgs: Array<string> = [];
    let timeoutMs: number | undefined;
    let compareRecorded = false;
    let json = false;

    const allowHoldout = mode === "verify" || mode === "replay";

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
      if (allowHoldout && arg === "--holdout-manifest") {
        if (holdoutManifestPath !== undefined)
          return yield* Result.fail("duplicate --holdout-manifest flag");
        const val = yield* readFlagValue(args, i, arg);
        if (Result.isFailure(rejectPathTraversal(val))) {
          return yield* Result.fail("invalid --holdout-manifest path");
        }
        holdoutManifestPath = val;
        i += 1;
        continue;
      }
      if (allowHoldout && arg === "--holdout-sha256") {
        if (holdoutSha256 !== undefined)
          return yield* Result.fail("duplicate --holdout-sha256 flag");
        holdoutSha256 = yield* parseSha256Pin(
          yield* readFlagValue(args, i, arg)
        );
        i += 1;
        continue;
      }
      if (allowHoldout && arg === "--holdout-details") {
        holdoutDetails = true;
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
        checkCmd = yield* Result.mapError(
          rejectPathTraversal(yield* readFlagValue(args, i, arg)),
          () => "invalid --check-cmd path"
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
      if (
        mode === "replay" &&
        arg === "--compare-recorded" &&
        !compareRecorded
      ) {
        compareRecorded = true;
        continue;
      }
      if (arg === "--json") {
        json = true;
        continue;
      }
      return yield* Result.fail(`unknown ${mode} flag`);
    }

    if (holdoutSha256 !== undefined && holdoutManifestPath === undefined) {
      return yield* Result.fail("--holdout-sha256 requires --holdout-manifest");
    }
    if (holdoutDetails && holdoutManifestPath === undefined) {
      return yield* Result.fail(
        "--holdout-details requires --holdout-manifest"
      );
    }
    if (holdoutManifestPath !== undefined && split !== undefined) {
      return yield* Result.fail(
        "--split cannot be combined with --holdout-manifest"
      );
    }

    if (
      compareRecorded &&
      (holdoutManifestPath !== undefined || split !== "all")
    )
      return yield* Result.fail("--compare-recorded requires --split all");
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
          ...(holdoutManifestPath === undefined ? {} : { holdoutManifestPath }),
          ...(holdoutSha256 === undefined ? {} : { holdoutSha256 }),
          ...(holdoutDetails ? { holdoutDetails: true } : {}),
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
        ...(holdoutManifestPath === undefined ? {} : { holdoutManifestPath }),
        ...(holdoutSha256 === undefined ? {} : { holdoutSha256 }),
        ...(holdoutDetails ? { holdoutDetails: true } : {}),
        ...(compareRecorded ? { compareRecorded } : {}),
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
      `total=${String(summary.total)} dev=${String(summary.devCount)} eval=${String(summary.evalCount)} ratio=${summary.evalRatio.toFixed(2)} known_bad_soundness=${String(summary.knownBadSoundnessCount)}`,
      formatEquivalence(summary),
      `ladder: WontCompile=${String(summary.byLadder.WontCompile)} WontLint=${String(summary.byLadder.WontLint)} WontHold=${String(summary.byLadder.WontHold)}`,
      `provenance: pr-590-named=${String(summary.byProvenance["pr-590-named"])} pr-590-reconstructed=${String(summary.byProvenance["pr-590-reconstructed"])} commit-fix=${String(summary.byProvenance["commit-fix"])} soundness-fixture=${String(summary.byProvenance["soundness-fixture"])}`,
      `subsystems: kcheck=${String(summary.bySubsystem.kcheck)} witness=${String(summary.bySubsystem.witness)} verifier=${String(summary.bySubsystem.verifier)} contract=${String(summary.bySubsystem.contract)} ops=${String(summary.bySubsystem.ops)} core=${String(summary.bySubsystem.core)}`,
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

const formatHoldoutVerification = (report: HoldoutVerifyReport): string => {
  const lines: Array<string> = [
    `kind=holdout sha256=${report.manifestSha256} total=${String(report.total)} passed=${String(report.passed)} failed=${String(report.failed)} ok=${String(report.ok)}`,
  ];
  if (report.rows !== undefined) {
    for (const row of report.rows) {
      lines.push(
        `${row.id}\t${row.split}\t${row.ladder}\t${row.file}\tmatch=${String(row.matchedOnce)}\trestored=${String(row.restoredExact)}\tok=${String(row.ok)}`
      );
    }
  }
  return `${Arr.join(lines, "\n")}\n`;
};

const formatHoldoutReplay = (report: HoldoutReplayReport): string => {
  const lines: Array<string> = [
    `kind=holdout sha256=${report.manifestSha256} total=${String(report.total)} killed=${String(report.killed)} survived=${String(report.survived)} source_unchanged=${String(report.sourceUnchanged)} timed_out=${String(report.timedOut)} mismatched=${String(report.mismatchedExpected)} ok=${String(report.ok)}`,
    `ladder: WontCompile=${String(report.byLadder.WontCompile.killed)}/${String(report.byLadder.WontCompile.total)} WontLint=${String(report.byLadder.WontLint.killed)}/${String(report.byLadder.WontLint.total)} WontHold=${String(report.byLadder.WontHold.killed)}/${String(report.byLadder.WontHold.total)}`,
  ];
  if (report.results !== undefined) {
    for (const row of report.results) {
      lines.push(
        `${row.id}\t${row.file}\texpected=${row.expectedOutcome}\tactual=${row.actualOutcome}\trestored=${String(row.restoredExact)}\tok=${String(row.matchesExpected)}`
      );
    }
  }
  return `${Arr.join(lines, "\n")}\n`;
};

const usage = `Usage: bun run packages/ops/src/bug-replay.ts <command> [options]
  --help
  summary [--json]
  export-manifest [--split dev|eval|all] [--out FILE]
  verify [--source-root DIR] [--json]
  replay --check-cmd CMD [--check-arg ARG]... [--timeout-ms MS] [--source-root DIR] [--json]

Use --manifest FILE to select a public regression corpus. Neither dev nor eval
measures overfitting. For verify and replay, choose --split dev|eval|all or
--holdout-manifest FILE [--holdout-sha256 HEX] [--holdout-details].
The optional pin is the file's SHA-256 in 64 lowercase hex digits.

Create and keep a real holdout outside the repository and source root.
Default output never names holdout entries. --holdout-details reveals them.
Keep the file and logs private.
The trusted check runs unsandboxed with the operator's own rights.
Run the same checks in each copy. Exit 0 with fd 3 empty on success.
Only for a recognized failure, write JSON.stringify([ladder,oracle]) plus
one newline to fd 3 and exit 1. Use another exit for infrastructure errors.
Ordinary public replay requires every selected bug to be caught.
Export produces a version 2 mutation manifest with stage and oracle.
Regenerate old exports before using kcheck-bench mutate.
Use --split all --compare-recorded to check the independent public ID and outcome record
for changes in either direction. Reviewed equivalent-mutant entries still run.
They count separately. A catch invalidates the equivalence and fails replay.
The unmodified baseline must pass. stdout and stderr are ignored.
Private JSON: {"version":1,"mutations":[...]} with at least one entry.
Entry fields: id, sourceRef, provenance, subsystem, ladder, oracle,
knownBadSoundness, file, find, replace, expectedOutcome.
`;

export const runBugReplayCli = (input: {
  readonly argv: ReadonlyArray<string>;
  readonly repoRoot?: string;
  readonly deps?: MutateRunnerDeps;
}): Effect.Effect<{
  readonly exitCode: number;
  readonly stdout: string;
  readonly stderr: string;
}> =>
  Effect.gen(function* () {
    if (input.argv.length === 1 && input.argv[0] === "--help") {
      return { exitCode: 0, stdout: usage, stderr: "" };
    }
    const parsed = parseBugReplayArgs(input.argv);
    if (Result.isFailure(parsed)) {
      return {
        exitCode: 2,
        stdout: "",
        stderr: `error: invalid arguments\n\n${usage}`,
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
      if (command.holdoutManifestPath !== undefined) {
        const holdoutManifestPath = command.holdoutManifestPath;
        const outcome = Result.gen(function* () {
          yield* rejectPathTraversal(command.manifestPath);
          const rawPublic = yield* readUtf8File(command.manifestPath);
          const publicManifest = yield* parseBugReplayManifest(rawPublic);
          return yield* verifyHoldoutTargets({
            publicManifest,
            holdoutManifestPath,
            sourceRoot: command.sourceRoot,
            ...(input.repoRoot === undefined
              ? {}
              : { repoRoot: input.repoRoot }),
            ...(command.holdoutSha256 === undefined
              ? {}
              : { expectedSha256: command.holdoutSha256 }),
            ...(command.holdoutDetails === undefined
              ? {}
              : { holdoutDetails: command.holdoutDetails }),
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
          : formatHoldoutVerification(outcome.success);
        return { exitCode: outcome.success.ok ? 0 : 1, stdout, stderr: "" };
      }
      const outcome = Result.gen(function* () {
        yield* rejectPathTraversal(command.manifestPath);
        const raw = yield* readUtf8File(command.manifestPath);
        const manifest = yield* parseBugReplayManifest(raw);
        const verified = yield* verifyBugReplayTargets({
          manifest,
          sourceRoot: command.sourceRoot,
          split: command.split,
        });
        return {
          ...verified,
          ...equivalenceSummary(
            filterEntriesBySplit({ manifest, split: command.split })
          ),
        };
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
        : formatTargetVerification(outcome.success) +
          formatEquivalence(outcome.success) +
          "\n";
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
            try: () => {
              const fd = openSync(
                outPath,
                constants.O_WRONLY |
                  constants.O_CREAT |
                  constants.O_NONBLOCK |
                  constants.O_NOFOLLOW
              );
              try {
                if (!fstatSync(fd).isFile())
                  throw new Error("output must be a regular file");
                ftruncateSync(fd, 0);
                writeFileSync(fd, body, "utf8");
              } finally {
                closeSync(fd);
              }
            },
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
    if (command.holdoutManifestPath !== undefined) {
      const holdoutOutcome = yield* Effect.result(
        runHoldoutReplay({
          options: command,
          ...(input.repoRoot === undefined ? {} : { repoRoot: input.repoRoot }),
          ...(input.deps === undefined ? {} : { deps: input.deps }),
        })
      );
      if (Result.isFailure(holdoutOutcome)) {
        return {
          exitCode: 1,
          stdout: "",
          stderr: `error: ${holdoutOutcome.failure}\n`,
        };
      }
      const stdout = command.json
        ? `${encodeJsonPretty(holdoutOutcome.success)}\n`
        : formatHoldoutReplay(holdoutOutcome.success);
      return {
        exitCode: holdoutOutcome.success.ok ? 0 : 1,
        stdout,
        stderr: "",
      };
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
      : `${formatEscalationSummary(replayOutcome.success.summary)}${formatMutationReport(replayOutcome.success.replay)}changed_outcomes=${Arr.join(replayOutcome.success.changedOutcomes, ",")} ok=${String(replayOutcome.success.ok)}\n`;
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
  const outcome = await Effect.runPromise(
    runBugReplayCli({ argv: process.argv.slice(2) })
  );
  if (outcome.stdout !== "") process.stdout.write(outcome.stdout);
  if (outcome.stderr !== "") process.stderr.write(outcome.stderr);
  process.exitCode = outcome.exitCode;
}
