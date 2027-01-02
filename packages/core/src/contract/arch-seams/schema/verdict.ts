import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "../../receipt.ts";
import { NonBlankWellFormedString as NB } from "../../seam-value.ts";
import { digestOf, Sha256Digest as H } from "../../text.ts";
import { type ArchSeamsManifest, ForbiddenCapability } from "./declarations.ts";
import {
  ARCH_SEAMS_SCHEMA_VERSION,
  ArchGitCommitSha,
  ArchRepoPath,
  ArchSeamName,
  MAX_ARCH_SEAM_SOURCE_CHARS,
  MAX_ARCH_SEAM_SOURCES,
  MAX_ARCH_SEAM_TOML_CHARS,
  StrictNat,
  WellFormedNoNul,
} from "./primitives.ts";

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

export const ArchSeamKind = Lit([
  "spec-code-twin",
  "cross-lang-schema",
  "capability-isolation",
  "resource-registry",
  "workflow-ffi",
]);
export type ArchSeamKind = typeof ArchSeamKind.Type;

export const ArchSeamInlineSource = St({
  path: ArchRepoPath,
  content: WellFormedNoNul.check(
    S.makeFilter(
      (s: string) =>
        s.length <= MAX_ARCH_SEAM_SOURCE_CHARS ||
        `source content exceeds ${String(MAX_ARCH_SEAM_SOURCE_CHARS)} characters`
    )
  ),
});
export type ArchSeamInlineSource = typeof ArchSeamInlineSource.Type;

export interface ArchSeamSource {
  readonly path: string;
  readonly content: string | null;
}

export const ObservedAssetFile = St({
  path: ArchRepoPath,
  sha256: H,
  byteLength: StrictNat,
});
export type ObservedAssetFile = typeof ObservedAssetFile.Type;

export const TwinReceiptObservation = St({
  path: ArchRepoPath,
  test: NB,
  status: Lit(["passed", "failed", "skipped", "missing", "ambiguous"]),
  matches: StrictNat,
});
export type TwinReceiptObservation = typeof TwinReceiptObservation.Type;

export const CapabilityRuntimeProbeResult = St({
  seamName: ArchSeamName,
  entry: ArchRepoPath,
  ok: S.Boolean,
  blockedCapabilities: A(ForbiddenCapability),
  error: Opt(NB),
});
export type CapabilityRuntimeProbeResult =
  typeof CapabilityRuntimeProbeResult.Type;

export const SpockTraceObservation = St({
  seamName: ArchSeamName,
  ok: S.Boolean,
  message: Opt(NB),
});
export type SpockTraceObservation = typeof SpockTraceObservation.Type;

export const ArchSeamsEnvelopeInput = St({
  schemaVersion: L(ARCH_SEAMS_SCHEMA_VERSION),
  toml: WellFormedNoNul.check(
    S.makeFilter(
      (s: string) =>
        s.length <= MAX_ARCH_SEAM_TOML_CHARS || "toml exceeds maximum length"
    )
  ),
  sources: Opt(
    A(ArchSeamInlineSource).check(
      S.makeFilter(
        (xs) =>
          xs.length <= MAX_ARCH_SEAM_SOURCES || "sources exceeds maximum count"
      )
    )
  ),
  observedCommits: Opt(S.Record(ArchRepoPath, ArchGitCommitSha)),
  twinReceipts: Opt(A(TwinReceiptObservation)),
  spockTraces: Opt(A(SpockTraceObservation)),
  runtimeProbes: Opt(A(CapabilityRuntimeProbeResult)),
  observedAssets: Opt(A(ObservedAssetFile)),
});
export type ArchSeamsEnvelopeInput = typeof ArchSeamsEnvelopeInput.Type;

export const ArchSeamViolationCode = Lit([
  "invalid-toml",
  "invalid-input",
  "empty-manifest",
  "duplicate-seam-name",
  "duplicate-source-path",
  "missing-source",
  "oversized-source",
  "invalid-spock-spec",
  "missing-spock-model",
  "missing-spock-contract",
  "trivial-spock-contract",
  "unparseable-spock-contract",
  "sync-digest-mismatch",
  "sync-commit-mismatch",
  "missing-code-symbol",
  "missing-twin-test",
  "ambiguous-twin-test",
  "skipped-twin-test",
  "twin-receipt-failed",
  "invalid-trace",
  "trace-unknown-action",
  "trace-missing-state-field",
  "trace-contract-violation",
  "spock-trace-refused",
  "cross-lang-duplicate-binding",
  "cross-lang-extraction-error",
  "cross-lang-value-mismatch",
  "cross-lang-type-mismatch",
  "cross-lang-schema-field-mismatch",
  "capability-parse-error",
  "forbidden-capability-import",
  "forbidden-capability-global",
  "dynamic-capability-import",
  "runtime-probe-missing",
  "runtime-probe-failed",
  "duplicate-resource",
  "unguarded-resource-read",
  "unguarded-resource-write",
  "missing-resource-erasure",
  "uncovered-resource-erasure",
  "invalid-outcome-union",
  "outcome-union-drift",
  "unhandled-outcome-variant",
  "stale-outcome-variant",
  "invalid-workflow-yaml",
  "workflow-trigger-missing",
  "workflow-path-filter-gap",
  "workflow-path-ignored",
  "invalid-ffi-manifest",
  "ffi-missing-symbol",
  "ffi-arity-mismatch",
  "ffi-type-mismatch",
  "invalid-asset-manifest",
  "asset-missing",
  "asset-digest-mismatch",
  "asset-size-mismatch",
]);
export type ArchSeamViolationCode = typeof ArchSeamViolationCode.Type;

export const ArchSeamFinding = St({
  code: ArchSeamViolationCode,
  seamKind: Opt(ArchSeamKind),
  seamName: NB,
  target: Opt(NB),
  message: NB,
});
export type ArchSeamFinding = typeof ArchSeamFinding.Type;

export const ArchSeamOutcome = St({
  seamKind: ArchSeamKind,
  seamName: ArchSeamName,
  ok: S.Boolean,
  violationCount: StrictNat,
});
export type ArchSeamOutcome = typeof ArchSeamOutcome.Type;

export const ArchSeamsTotals = St({
  seams: StrictNat,
  passedSeams: StrictNat,
  failedSeams: StrictNat,
  checkedSources: StrictNat,
});
export type ArchSeamsTotals = typeof ArchSeamsTotals.Type;

export const ArchSeamsVerdict = St({
  schemaVersion: L(ARCH_SEAMS_SCHEMA_VERSION),
  accepted: S.Boolean,
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  seams: A(ArchSeamOutcome),
  checkedSources: A(NB),
  totals: ArchSeamsTotals,
  violations: A(ArchSeamFinding),
  verdictDigest: H,
}).check(
  S.makeFilter(
    (v) =>
      v.accepted === (v.violations.length === 0 && v.totals.seams > 0) ||
      "accepted iff zero violations and at least one seam evaluated"
  )
);
export type ArchSeamsVerdict = typeof ArchSeamsVerdict.Type;

export const computeArchSeamsVerdictDigest = (input: {
  readonly accepted: boolean;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly seams: ReadonlyArray<ArchSeamOutcome>;
  readonly checkedSources: ReadonlyArray<string>;
  readonly totals: ArchSeamsTotals;
  readonly violations: ReadonlyArray<ArchSeamFinding>;
}): H =>
  digestOf("arch-seams-verdict/1", [
    input.accepted,
    input.inputDigest,
    input.sourcesDigest,
    input.seams,
    input.checkedSources,
    input.totals,
    input.violations,
  ]);

export const computeArchSeamsSourcesDigest = (
  sources: ReadonlyArray<ArchSeamSource>
): H =>
  digestOf(
    "arch-seams-sources/1",
    Arr.map(
      Arr.sort(
        sources,
        Order.mapInput(Order.String, (s: ArchSeamSource) => s.path)
      ),
      (s) => [s.path, s.content]
    )
  );

export const refuseArchSeams = (input: {
  readonly message: string;
  readonly code?: ArchSeamViolationCode;
  readonly seamName?: string;
}): ArchSeamsVerdict => {
  const code = input.code ?? "invalid-input";
  const seamName = input.seamName ?? "<manifest>";
  const safeMsg =
    input.message.isWellFormed() && Str.trim(input.message) !== ""
      ? Str.replaceAll("\0", "")(input.message)
      : "Invalid arch-seams input";
  const violations: ReadonlyArray<ArchSeamFinding> = [
    { code, seamName, message: safeMsg },
  ];
  const totals: ArchSeamsTotals = {
    seams: 0,
    passedSeams: 0,
    failedSeams: 0,
    checkedSources: 0,
  };
  return {
    schemaVersion: ARCH_SEAMS_SCHEMA_VERSION,
    accepted: false,
    inputDigest: null,
    sourcesDigest: null,
    seams: [],
    checkedSources: [],
    totals,
    violations,
    verdictDigest: computeArchSeamsVerdictDigest({
      accepted: false,
      inputDigest: null,
      sourcesDigest: null,
      seams: [],
      checkedSources: [],
      totals,
      violations,
    }),
  };
};

export const canonicalArchManifestDigest = (manifest: ArchSeamsManifest): H =>
  digestOf("arch-seams-manifest/1", [canonicalJson(manifest)]);
