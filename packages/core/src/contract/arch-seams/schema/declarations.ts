import * as Num from "effect/Number";
import * as S from "effect/Schema";

import { NonBlankWellFormedString as NB } from "../../seam-value.ts";
import { Sha256Digest as H } from "../../text.ts";
import {
  ArchGitCommitSha,
  ArchGlobPattern,
  ArchIdent,
  ArchRepoPath,
  ArchSeamName,
  ASSET_MANIFEST_SCHEMA_VERSION,
  FFI_MANIFEST_SCHEMA_VERSION,
  MAX_ARCH_SEAM_ITEMS,
  MAX_ARCH_SEAM_PATH_LENGTH,
  StrictNat,
} from "./primitives.ts";

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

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
