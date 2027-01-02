import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import { NonBlankWellFormedString as NB } from "../seam-value.ts";
import { isConfinedPath } from "../source-glob.ts";
import { digestOf, Sha256Digest as H, Nat } from "../text.ts";

export const ARCH_SEAMS_SCHEMA_VERSION = "arch-seams/1" as const;
export const FFI_MANIFEST_SCHEMA_VERSION = "ffi-manifest/1" as const;
export const ASSET_MANIFEST_SCHEMA_VERSION = "asset-manifest/1" as const;

export const ARCH_SEAM_TOML_SECTIONS = [
  "spec-code-twin",
  "cross-lang-schema",
  "capability-isolation",
  "resource-registry",
  "workflow-ffi",
] as const;

export const MAX_ARCH_SEAM_ENTRIES = 64;
export const MAX_ARCH_SEAM_SOURCES = 256;
export const MAX_ARCH_SEAM_SOURCE_CHARS = 262_144;
export const MAX_ARCH_SEAM_NAME_LENGTH = 128;
export const MAX_ARCH_SEAM_PATH_LENGTH = 512;
export const MAX_ARCH_SEAM_ITEMS = 128;
export const MAX_ARCH_SEAM_TRACE_STEPS = 4096;
export const MAX_ARCH_SEAM_TOML_CHARS = 262_144;
export const MAX_ARCH_SEAM_FORBIDDEN_SCAN_NODES = 100_000;

export const FORBIDDEN_ARCH_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

export const LEGACY_JSON_SETTINGS: ReadonlySet<string> = new Set([
  "version",
  "mode",
  "witness",
  "realize",
  "verifier",
  "gates",
  "contractLocks",
  "traceChecks",
  "coverage",
]);

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

export const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

const WellFormedNoNul = S.String.check(
  S.makeFilter(
    (s: string) =>
      (s.isWellFormed() && !Str.includes("\0")(s)) ||
      "text must be well-formed UTF-16 without NUL"
  )
);

export const ArchSeamName = NB.check(
  S.makeFilter(
    (s: string) =>
      (s.length <= MAX_ARCH_SEAM_NAME_LENGTH &&
        /^[a-zA-Z][a-zA-Z0-9_-]*$/u.test(s) &&
        !FORBIDDEN_ARCH_KEYS.has(s)) ||
      "seam name must start with a letter and contain only [a-zA-Z0-9_-]"
  )
);
export type ArchSeamName = typeof ArchSeamName.Type;

export const ArchIdent = NB.check(
  S.makeFilter(
    (s: string) =>
      (Str.trim(s) === s &&
        s.length <= MAX_ARCH_SEAM_NAME_LENGTH &&
        !FORBIDDEN_ARCH_KEYS.has(s)) ||
      "identifier must be trimmed, non-reserved, and within length limit"
  )
);
export type ArchIdent = typeof ArchIdent.Type;

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
export const ArchRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (p.length <= MAX_ARCH_SEAM_PATH_LENGTH &&
        isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type ArchRepoPath = typeof ArchRepoPath.Type;

export const ArchGlobPattern = NB.check(
  S.makeFilter(
    (p: string) =>
      (p.length <= MAX_ARCH_SEAM_PATH_LENGTH &&
        !Str.startsWith("/")(p) &&
        !Str.includes("\\")(p) &&
        !Str.includes("\0")(p) &&
        !Arr.contains(Str.split("/")(p), "..") &&
        !Arr.some(Str.split("/")(p), (seg) => seg === "" || seg === ".")) ||
      "glob pattern must be repo-confined without empty or traversal segments"
  )
);
export type ArchGlobPattern = typeof ArchGlobPattern.Type;

export const ArchGitCommitSha = NB.check(
  S.makeFilter(
    (s: string) =>
      /^[0-9a-f]{40}$/u.test(s) ||
      "commit SHA must be 40 lowercase hex characters"
  )
);
export type ArchGitCommitSha = typeof ArchGitCommitSha.Type;

export const SpockContractClauseKind = Lit([
  "requires",
  "ensures",
  "guarantees",
]);
export type SpockContractClauseKind = typeof SpockContractClauseKind.Type;

export const SpecCodeTwinSeamDecl = St({
  name: ArchSeamName,
  spec: ArchRepoPath,
  model: ArchIdent,
  code: ArchRepoPath,
  symbols: S.NonEmptyArray(ArchIdent).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_ARCH_SEAM_ITEMS || "symbols exceeds maximum count"
    )
  ),
  synced_sha256: Opt(H),
  synced_commit: Opt(ArchGitCommitSha),
  twin_test_path: ArchRepoPath,
  twin_test_name: NB.check(
    S.makeFilter(
      (s: string) =>
        s.length <= MAX_ARCH_SEAM_PATH_LENGTH || "twin_test_name too long"
    )
  ),
  trace: ArchRepoPath,
  require_contracts: Opt(S.NonEmptyArray(SpockContractClauseKind)),
}).check(
  S.makeFilter(
    (d) =>
      d.synced_sha256 !== undefined ||
      d.synced_commit !== undefined ||
      "spec-code-twin requires synced_sha256 or synced_commit"
  )
);
export type SpecCodeTwinSeamDecl = typeof SpecCodeTwinSeamDecl.Type;

export const CrossLangKind = Lit(["constant", "enum", "wire-schema"]);
export type CrossLangKind = typeof CrossLangKind.Type;

export const CrossLangBindingLang = Lit(["rust", "ts", "json", "yaml"]);
export type CrossLangBindingLang = typeof CrossLangBindingLang.Type;

export const CrossLangBindingDecl = St({
  lang: CrossLangBindingLang,
  path: ArchRepoPath,
  symbol: Opt(ArchIdent),
  selector: Opt(NB),
}).check(
  S.makeFilter((b) => {
    const needsSelector = b.lang === "json" || b.lang === "yaml";
    if (needsSelector) {
      return (
        (b.selector !== undefined && b.symbol === undefined) ||
        `${b.lang} binding requires selector and forbids symbol`
      );
    }
    return (
      (b.symbol !== undefined && b.selector === undefined) ||
      `${b.lang} binding requires symbol and forbids selector`
    );
  })
);
export type CrossLangBindingDecl = typeof CrossLangBindingDecl.Type;

export const CrossLangSchemaSeamDecl = St({
  name: ArchSeamName,
  kind: CrossLangKind,
  ordered: Opt(S.Boolean),
  wire_enum: Opt(S.Boolean),
  bindings: S.NonEmptyArray(CrossLangBindingDecl).check(
    S.makeFilter(
      (xs) =>
        Num.between(xs.length, { minimum: 2, maximum: MAX_ARCH_SEAM_ITEMS }) ||
        "cross-lang-schema requires at least 2 bindings"
    )
  ),
});
export type CrossLangSchemaSeamDecl = typeof CrossLangSchemaSeamDecl.Type;

export const ForbiddenCapability = Lit([
  "dom",
  "webgl",
  "network",
  "filesystem",
  "child_process",
  "process",
  "random",
  "timer",
]);
export type ForbiddenCapability = typeof ForbiddenCapability.Type;

export const CapabilityIsolationSeamDecl = St({
  name: ArchSeamName,
  entry: ArchRepoPath,
  modules: Opt(
    A(ArchRepoPath).check(
      S.makeFilter(
        (xs) =>
          xs.length <= MAX_ARCH_SEAM_ITEMS || "modules exceeds maximum count"
      )
    )
  ),
  forbid: S.NonEmptyArray(ForbiddenCapability).check(
    S.makeFilter(
      (xs) => xs.length <= MAX_ARCH_SEAM_ITEMS || "forbid exceeds maximum count"
    )
  ),
  allow_imports: Opt(
    A(NB).check(
      S.makeFilter(
        (xs) =>
          xs.length <= MAX_ARCH_SEAM_ITEMS ||
          "allow_imports exceeds maximum count"
      )
    )
  ),
  require_runtime_probe: Opt(S.Boolean),
});
export type CapabilityIsolationSeamDecl =
  typeof CapabilityIsolationSeamDecl.Type;

export const ResourceKind = Lit(["store", "table", "bucket"]);
export type ResourceKind = typeof ResourceKind.Type;

export const ScopedResourceDecl = St({
  id: ArchSeamName,
  kind: ResourceKind,
  resource_name: ArchIdent,
  read_files: S.NonEmptyArray(ArchRepoPath).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_ARCH_SEAM_ITEMS || "read_files exceeds maximum count"
    )
  ),
  write_files: S.NonEmptyArray(ArchRepoPath).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_ARCH_SEAM_ITEMS || "write_files exceeds maximum count"
    )
  ),
  erasure_files: A(ArchRepoPath).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_ARCH_SEAM_ITEMS ||
        "erasure_files exceeds maximum count"
    )
  ),
  guard_symbols: Opt(
    S.NonEmptyArray(ArchIdent).check(
      S.makeFilter(
        (xs) =>
          xs.length <= MAX_ARCH_SEAM_ITEMS ||
          "guard_symbols exceeds maximum count"
      )
    )
  ),
});
export type ScopedResourceDecl = typeof ScopedResourceDecl.Type;

export const OutcomeUnionDecl = St({
  name: ArchIdent,
  definition_file: ArchRepoPath,
  discriminant: ArchIdent,
  variants: Opt(
    S.NonEmptyArray(ArchIdent).check(
      S.makeFilter(
        (xs) =>
          xs.length <= MAX_ARCH_SEAM_ITEMS || "variants exceeds maximum count"
      )
    )
  ),
  adapter_files: S.NonEmptyArray(ArchRepoPath).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_ARCH_SEAM_ITEMS ||
        "adapter_files exceeds maximum count"
    )
  ),
});
export type OutcomeUnionDecl = typeof OutcomeUnionDecl.Type;

export const ResourceRegistrySeamDecl = St({
  name: ArchSeamName,
  scope_key: ArchIdent,
  resources: Opt(
    A(ScopedResourceDecl).check(
      S.makeFilter(
        (xs) =>
          xs.length <= MAX_ARCH_SEAM_ITEMS || "resources exceeds maximum count"
      )
    )
  ),
  outcome_unions: Opt(
    A(OutcomeUnionDecl).check(
      S.makeFilter(
        (xs) =>
          xs.length <= MAX_ARCH_SEAM_ITEMS ||
          "outcome_unions exceeds maximum count"
      )
    )
  ),
}).check(
  S.makeFilter(
    (d) =>
      (d.resources !== undefined && d.resources.length > 0) ||
      (d.outcome_unions !== undefined && d.outcome_unions.length > 0) ||
      "resource-registry requires at least one resource or outcome_union"
  )
);
export type ResourceRegistrySeamDecl = typeof ResourceRegistrySeamDecl.Type;

export const WorkflowFiltersDecl = St({
  workflows: S.NonEmptyArray(ArchRepoPath).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_ARCH_SEAM_ITEMS || "workflows exceeds maximum count"
    )
  ),
  required_triggers: Opt(S.NonEmptyArray(ArchIdent)),
  seam_mutating_paths: S.NonEmptyArray(ArchGlobPattern).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_ARCH_SEAM_ITEMS ||
        "seam_mutating_paths exceeds maximum count"
    )
  ),
  forbid_ignored_paths: Opt(A(ArchGlobPattern)),
});
export type WorkflowFiltersDecl = typeof WorkflowFiltersDecl.Type;

export const FfiBindingDecl = St({
  lang: Lit(["rust", "ts"]),
  path: ArchRepoPath,
});
export type FfiBindingDecl = typeof FfiBindingDecl.Type;

export const FfiContractDecl = St({
  manifest: ArchRepoPath,
  bindings: S.NonEmptyArray(FfiBindingDecl).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_ARCH_SEAM_ITEMS || "bindings exceeds maximum count"
    )
  ),
});
export type FfiContractDecl = typeof FfiContractDecl.Type;

export const AssetsContractDecl = St({
  manifest: ArchRepoPath,
  verify_files: Opt(S.Boolean),
});
export type AssetsContractDecl = typeof AssetsContractDecl.Type;

export const WorkflowFfiSeamDecl = St({
  name: ArchSeamName,
  workflow_filters: Opt(WorkflowFiltersDecl),
  ffi: Opt(FfiContractDecl),
  assets: Opt(AssetsContractDecl),
}).check(
  S.makeFilter(
    (d) =>
      d.workflow_filters !== undefined ||
      d.ffi !== undefined ||
      d.assets !== undefined ||
      "workflow-ffi requires workflow_filters, ffi, or assets"
  )
);
export type WorkflowFfiSeamDecl = typeof WorkflowFfiSeamDecl.Type;

export const FfiType = Lit([
  "void",
  "bool",
  "u8",
  "i8",
  "u16",
  "i16",
  "u32",
  "i32",
  "u64",
  "i64",
  "usize",
  "isize",
  "f32",
  "f64",
  "ptr",
  "bytes",
  "utf8",
]);
export type FfiType = typeof FfiType.Type;

export const FfiParamSpec = St({
  name: ArchIdent,
  type: FfiType,
});
export type FfiParamSpec = typeof FfiParamSpec.Type;

export const FfiFunctionSpec = St({
  name: ArchIdent,
  params: A(FfiParamSpec),
  returns: FfiType,
});
export type FfiFunctionSpec = typeof FfiFunctionSpec.Type;

export const FfiManifest = St({
  schemaVersion: L(FFI_MANIFEST_SCHEMA_VERSION),
  abi: Lit(["c", "wasm", "napi", "bun-ffi"]),
  functions: S.NonEmptyArray(FfiFunctionSpec).check(
    S.makeFilter(
      (xs) =>
        xs.length <= MAX_ARCH_SEAM_ITEMS || "functions exceeds maximum count"
    )
  ),
});
export type FfiManifest = typeof FfiManifest.Type;

export const AssetEntrySpec = St({
  id: ArchSeamName,
  path: ArchRepoPath,
  mediaType: NB,
  sha256: H,
  byteLength: StrictNat,
  maxBytes: Opt(StrictNat),
}).check(
  S.makeFilter(
    (a) =>
      a.maxBytes === undefined ||
      a.byteLength <= a.maxBytes ||
      "byteLength exceeds maxBytes"
  )
);
export type AssetEntrySpec = typeof AssetEntrySpec.Type;

export const AssetManifest = St({
  schemaVersion: L(ASSET_MANIFEST_SCHEMA_VERSION),
  assets: S.NonEmptyArray(AssetEntrySpec).check(
    S.makeFilter(
      (xs) => xs.length <= MAX_ARCH_SEAM_ITEMS || "assets exceeds maximum count"
    )
  ),
});
export type AssetManifest = typeof AssetManifest.Type;

export const ArchSeamsManifest = St({
  specCodeTwins: A(SpecCodeTwinSeamDecl),
  crossLangSchemas: A(CrossLangSchemaSeamDecl),
  capabilityIsolations: A(CapabilityIsolationSeamDecl),
  resourceRegistries: A(ResourceRegistrySeamDecl),
  workflowFfis: A(WorkflowFfiSeamDecl),
});
export type ArchSeamsManifest = typeof ArchSeamsManifest.Type;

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
