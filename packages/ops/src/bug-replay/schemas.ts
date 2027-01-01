import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import {
  type EquivalenceSummary,
  ExpectedOutcomeSchema,
  type MutationReplayReport,
  type MutationResult,
} from "../kcheck-bench.ts";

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

export const DEFAULT_EVAL_FRACTION = 0.2;
export const DEFAULT_EVAL_SEED = "proofseam-591-v1";
export const DEFAULT_BUG_REPLAY_MANIFEST_PATH =
  "packages/ops/src/bug-replay.manifest.json";
export const MAX_HOLDOUT_MANIFEST_BYTES = 1024 * 1024;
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

export const BugReplayEntryCoreFields = {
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

export interface HoldoutEntryLike {
  readonly id: string;
  readonly sourceRef: string;
  readonly provenance: BugProvenance;
  readonly subsystem: BugSubsystem;
  readonly ladder: EscalationLadder;
  readonly oracle: string;
  readonly knownBadSoundness: boolean;
  readonly file: string;
  readonly find: string;
  readonly replace: string;
  readonly expectedOutcome: typeof ExpectedOutcomeSchema.Type;
}

export interface BugReplayEntryLike extends HoldoutEntryLike {
  readonly label?: "equivalent-mutant";
  readonly reason?: string;
  readonly review?: string;
  readonly split: BugSplit;
}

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

export interface LadderTotals {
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

export interface HoldoutVerifyReport {
  readonly kind: "holdout";
  readonly manifestSha256: string;
  readonly total: number;
  readonly passed: number;
  readonly failed: number;
  readonly ok: boolean;
  readonly rows?: ReadonlyArray<TargetVerificationRow>;
}

export interface HoldoutReplayReport {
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

const decodeBugReplayCommand = S.decodeUnknownResult(
  BugReplayCommandSchema,
  STRICT_DECODE
);
const encodeJsonPretty = S.encodeSync(
  S.fromJsonString(S.Unknown, { space: 2 })
);
const encodeJsonCompact = S.encodeSync(S.fromJsonString(S.Unknown));

export const bugReplaySchemaOps = {
  MUTATION_ID_RE,
  SHA256_HEX_RE,
  SOURCE_REF_RE,
  STRICT_DECODE,
  UNSIGNED_INT_RE,
  decodeBugReplayCommand,
  encodeJsonCompact,
  encodeJsonPretty,
  recordedOutcomes,
};
