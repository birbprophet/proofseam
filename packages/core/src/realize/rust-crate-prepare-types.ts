import * as N from "effect/Number";
import * as S from "effect/Schema";

import * as C from "../contract/index.ts";
import {
  RustCrateManifest,
  RustTargetFunction,
  type ValidatedLeanFile,
  type ValidatedRustCrate,
} from "./rust-crate-collect.ts";
import type {
  KernelVector,
  LeancheckerReplayReport,
} from "./rust-crate-lean.ts";
import type { CrateFunctionPath, CrateScope } from "./rust-crate.ts";
import {
  codeDiag,
  type CrateDiagnostic as CD,
  type CrateDiagnosticCode as Code,
  sortCrateDiagnostics as sortD,
} from "./rust-diagnostics.ts";
import type { RustFunctionCoverage } from "./rust-guard.ts";
import { LeanQualifiedIdent, RustFunctionSignature } from "./rust-ir.ts";
import type { ConcreteDisagreement } from "./rust-spec.ts";
import type { VerifiedToolchainProvenance } from "./rust-toolchain.ts";

export const TypedConformanceVectorInput = S.Struct({
  caseId: C.CaseId,
  fnName: RustTargetFunction,
  args: S.Array(S.Json),
  expected: S.Json,
});
export type TypedConformanceVectorInput =
  typeof TypedConformanceVectorInput.Type;
export const ConformanceVectorPolicy = S.Literals([
  "required",
  "kernel",
  "none",
]);
export type ConformanceVectorPolicy = typeof ConformanceVectorPolicy.Type;
export const CrateRustRealizationRequest = S.Struct({
  crateManifest: RustCrateManifest,
  signatures: S.Array(RustFunctionSignature),
  vectors: S.Array(TypedConformanceVectorInput),
  vectorPolicy: S.optionalKey(ConformanceVectorPolicy),
  aeneasModuleName: LeanQualifiedIdent,
  allowedAxioms: S.optionalKey(S.Array(C.KernelAxiom)),
  coveragePolicy: S.optionalKey(S.Literals(["strict", "disclose"])),
  checkWasm: S.optionalKey(S.Boolean),
  freshReplay: S.optionalKey(S.Boolean),
  maxReplayMs: S.optionalKey(
    S.Int.check(S.makeFilter(N.between({ minimum: 1_000, maximum: 600_000 })))
  ),
});
export type CrateRustRealizationRequest =
  typeof CrateRustRealizationRequest.Type;
export const CrateRealizationStage = S.Literals([
  "validate",
  "coverage",
  "toolchain",
  "charon",
  "aeneas",
  "lean-proof",
  "vectors",
  "wasm",
]);
export type CrateRealizationStage = typeof CrateRealizationStage.Type;

export type CrateRustRealizationOutcome =
  | {
      readonly _tag: "Verified";
      readonly crateSourceHash: C.Sha256Digest;
      readonly leanBundleHash: C.Sha256Digest;
      readonly extractionDigest: C.Sha256Digest;
      readonly crateSpecHash: C.Sha256Digest;
      readonly verifiedFunctions: ReadonlyArray<string>;
      readonly vectorsChecked: number;
      readonly vectorPolicy: ConformanceVectorPolicy;
      readonly vectorsDigest?: C.Sha256Digest;
      readonly coverage: RustFunctionCoverage;
      readonly wasmChecked: boolean;
      readonly kernelVersion: string;
      readonly leancheckerModules: ReadonlyArray<string>;
      readonly diagnostics: ReadonlyArray<CD>;
      readonly toolchainProvenance: VerifiedToolchainProvenance;
      readonly replayReport: LeancheckerReplayReport;
    }
  | {
      readonly _tag: "Rejected";
      readonly stage: CrateRealizationStage;
      readonly reason: string;
      readonly extractionDigest?: C.Sha256Digest;
      readonly concreteDisagreements: ReadonlyArray<ConcreteDisagreement>;
      readonly coverage?: RustFunctionCoverage;
      readonly diagnostics: ReadonlyArray<CD>;
      readonly replayReport?: LeancheckerReplayReport;
    };

export type Rej = Extract<CrateRustRealizationOutcome, { _tag: "Rejected" }>;
type RejX = Partial<
  Pick<
    Rej,
    | "extractionDigest"
    | "concreteDisagreements"
    | "coverage"
    | "diagnostics"
    | "replayReport"
  >
>;
type Dx = {
  readonly path?: string | undefined;
  readonly symbol?: string | undefined;
  readonly fieldPath?: string | undefined;
  readonly context?: string | undefined;
  readonly category?: "schema";
};

const SC: Record<CrateRealizationStage, Code> = {
  validate: "CRATE_INVALID_REQUEST",
  coverage: "CRATE_UNCOVERED_FUNCTION",
  toolchain: "CRATE_TOOLCHAIN_UNAVAILABLE",
  charon: "CRATE_FORBIDDEN_RUST",
  aeneas: "CRATE_LEAN_BUNDLE_INVALID",
  "lean-proof": "CRATE_LEAN_BUNDLE_INVALID",
  vectors: "CRATE_VECTOR_DISAGREEMENT",
  wasm: "CRATE_WASM_CHECK_FAILED",
};

export const rejected = (i: {
  readonly stage: CrateRealizationStage;
  readonly reason: string;
  readonly extra?: RejX;
}): Rej => {
  const x = i.extra ?? {};
  const ds =
    x.diagnostics !== undefined && x.diagnostics.length > 0
      ? x.diagnostics
      : [codeDiag({ code: SC[i.stage], message: i.reason })];
  return {
    _tag: "Rejected",
    stage: i.stage,
    reason: i.reason,
    concreteDisagreements: x.concreteDisagreements ?? [],
    diagnostics: sortD(ds),
    ...(x.extractionDigest === undefined
      ? {}
      : { extractionDigest: x.extractionDigest }),
    ...(x.coverage === undefined ? {} : { coverage: x.coverage }),
    ...(x.replayReport === undefined ? {} : { replayReport: x.replayReport }),
  };
};

export const cratePrepareRejectOps = {
  rjD: (
    stage: CrateRealizationStage,
    code: Code,
    reason: string,
    dx?: Dx,
    ex?: RejX
  ) =>
    rejected({
      stage,
      reason,
      extra: {
        ...ex,
        diagnostics: [
          codeDiag({ code, message: reason, ...dx }),
          ...(ex?.diagnostics ?? []),
        ],
      },
    }),
};

export type CrateManifestPolicy = Partial<
  Pick<
    RustCrateManifest,
    "allowedNoStdDeps" | "allowedFeatures" | "allowedCrateTypes"
  >
>;

export type ValVec = {
  readonly input: TypedConformanceVectorInput;
  readonly renderedArgs: ReadonlyArray<string>;
  readonly renderedExpected: string;
  readonly kernel: KernelVector;
  readonly returnType: string;
  readonly fnName: string;
  readonly maxToleranceUnits?: number | undefined;
};

export interface PreparedCrateRealization {
  readonly req: CrateRustRealizationRequest;
  readonly freshReplay: boolean;
  readonly maxReplayMs: number;
  readonly allowedAxioms: ReadonlyArray<string>;
  readonly coveragePolicy: "strict" | "disclose";
  readonly sigs: ReadonlyArray<RustFunctionSignature>;
  readonly targets: ReadonlyArray<string>;
  readonly validatedVectors: ReadonlyArray<ValVec>;
  readonly vectorPolicy: ConformanceVectorPolicy;
  readonly vectorsDigest: C.Sha256Digest | undefined;
  readonly validated: ValidatedRustCrate;
  readonly scope: CrateScope;
  readonly deadCodeDiags: ReadonlyArray<CD>;
  readonly stagedText: (rel: string) => string;
  readonly stagedSourceHash: C.Sha256Digest;
  readonly coverage: RustFunctionCoverage;
  readonly targetPaths: ReadonlyArray<CrateFunctionPath>;
  readonly pathById: ReadonlyMap<string, CrateFunctionPath>;
  readonly leanFileByName: ReadonlyMap<string, ValidatedLeanFile>;
  readonly bundleDeps: ReadonlyMap<string, ReadonlyArray<string>>;
  readonly topo: {
    readonly order: ReadonlyArray<string>;
    readonly cycle: ReadonlyArray<string>;
  };
}
