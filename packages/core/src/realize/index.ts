import * as Arr from "effect/Array";
import * as Order from "effect/Order";

import type { ConformanceVector } from "../contract/index.ts";

const vectorOrder: Order.Order<ConformanceVector> = Order.mapInput(
  Order.String,
  (vector: ConformanceVector) => vector.caseId
);

export const canonicalizeVectors = (
  vectors: ReadonlyArray<ConformanceVector>
): ReadonlyArray<ConformanceVector> => Arr.sort(vectors, vectorOrder);

export {
  buildDiagnosticEnvelope,
  DEFAULT_AUDIT_TIMEOUT_MS,
  DEFAULT_DIAGNOSTIC_HEAD_BYTES,
  DEFAULT_DIAGNOSTIC_TAIL_BYTES,
  type DiagnosticEnvelope,
  extractFailingTests,
  extractUniqueAuditTimeoutFlag,
  FailingTestFramework,
  FailingTestItem,
  FailingTestSummary,
  MAX_AUDIT_TIMEOUT_MS,
  MAX_FAILING_TEST_LINE_CHARS,
  MAX_FAILING_TESTS,
  MIN_AUDIT_TIMEOUT_MS,
  parseAuditTimeoutMs,
  truncateDiagnosticTail,
  type TruncateDiagnosticOptions,
  TruncatedDiagnostic,
  validateAuditTimeoutMs,
} from "./audit-diagnostics.ts";
export {
  AuditControlStatus,
  type AuditControlSpec,
  type AuditTimeoutConfig,
  type ControlAttemptRecord,
  type ControlBatchReport,
  type ControlExecutionReceipt,
  type ControlRunContext,
  type ControlRunResult,
  formatControlBatchMarkdown,
  formatControlBatchText,
  MAX_TIMEOUT_RETRIES,
  type ResolvedAuditTimeoutConfig,
  resolveAuditTimeoutConfig,
  runIsolatedControl,
  runIsolatedControls,
  runWithProgressWatchdog,
  TimeoutKind,
  type WatchdogOutcome,
} from "./audit-runner.ts";
export {
  auditRustCrate,
  CrateAllowlist,
  crateAllowlistDigest,
  CrateAuditError,
  CrateAuditOptions,
  CrateAuditReport,
  type CrateAuditRequest,
  DEFAULT_CRATE_AUDIT_MAX_FILE_BYTES,
  formatCrateAllowlist,
  mergeCrateAllowlists,
  parseAllowedDepFlag,
} from "./crate-audit.ts";
export {
  charonIncludeArgs,
  type CrateFunctionOwner,
  type CrateFunctionPath,
  crateFunctionPaths,
  type CrateScope,
  type CrateScopeFailure,
  type CrateScopeFile,
  crateScopeFailureMessage,
  type CrateScopeOwner,
  resolveCrateScope,
  stripRustCfgTestItems,
  trimCargoWorkspaceToml,
} from "./rust-crate.ts";
export {
  collectAndValidateRustCrate,
  collectAndValidateRustCrateDetailed,
  LeanBundleModule,
  LeanProofBundleSpec,
  RustCrateManifest,
  RustEdition,
  RustTargetFunction,
  type ValidatedCrateFile,
  type ValidatedLeanFile,
  type ValidatedRustCrate,
  validateCrateRustSource,
  validateLeanBundleSource,
} from "./rust-crate-collect.ts";
export {
  type EphemeralStagedFile,
  stageEphemeralFiles,
  writeStagedFile,
} from "./proc.ts";
export { runCrateRustRealization } from "./rust-crate-exec.ts";
export {
  buildLeancheckerReplayArgs,
  DEFAULT_MAX_REPLAY_MS,
  expectedStatement,
  judgeReplay,
  type KernelVector,
  kernelVectorAuditScript,
  kernelVectorFailure,
  kernelVectorModule,
  LeancheckerReplayModuleReport,
  LeancheckerReplayReport,
  leadingLeanImports,
  renderCrateAuditScript,
  summarizeReplayReport,
  topoLeanModuleOrder,
  vecHarnessCall,
  vecHarnessCargoToml,
} from "./rust-crate-lean.ts";
export {
  computeCrateSpecHash,
  ConformanceVectorPolicy,
  prepareCrateRealization,
  CrateRealizationStage,
  CrateRustRealizationRequest,
  typedVectorsDigest,
  TypedConformanceVectorInput,
} from "./rust-crate-prepare.ts";
export type { CrateRustRealizationOutcome } from "./rust-crate-prepare.ts";
export {
  type CrateValidationFailure,
  validateCrateCargoToml,
} from "./rust-crate-toml.ts";
export {
  analyzeCrateDeadCode,
  classifyAuditIssue,
  classifyRustCompilerDiagnostics,
  CrateDiagnostic,
  CrateDiagnosticCategory,
  CrateDiagnosticCode,
  type CrateDiagnosticInput,
  CrateDiagnosticSeverity,
  CrateDiagnosticVisibility,
  type DeadCodeAnalysisInput,
  makeCrateDiagnostic,
  schemaErrorDiagnostic,
  sortCrateDiagnostics,
} from "./rust-diagnostics.ts";
export {
  auditRustFunctionCoverage,
  extractQualifiedRustFunctionNames,
  extractRustFunctionNames,
  inspectRustCrateScope,
  type RustCrateScopeReport,
  type RustFunctionCoverage,
  sanitizedEnv,
  validateRustCrateScope,
  validateRustSource,
} from "./rust-guard.ts";
export {
  type ConcreteDisagreement,
  extractSchemaIssueFieldPath,
  formatSchemaIssueSummary,
  type NoStdRustRealizationConfig,
} from "./rust-spec.ts";
export {
  type ExpectedToolchainPins,
  matchesFullCommitPin,
  parseCharonVersion,
  ProvisionStamp,
  ToolchainProvenance,
  toolchainPinIssues,
  VerifiedToolchainProvenance,
  verifyToolchainProvenance,
} from "./rust-toolchain.ts";
export {
  LeanQualifiedIdent,
  MAX_KERNEL_SEQUENCE_LENGTH,
  MAX_RUST_SEQUENCE_LENGTH,
  renderAeneasLeanLiteral,
  renderAeneasLeanType,
  renderLeanPreconditionProp,
  renderRustLiteral,
  renderRustPreconditionExpr,
  renderRustType,
  RustFnPath,
  RustFunctionSignature,
  RustIdent,
  RustIntType,
  RustParam,
  RustPrecondition,
  RustPreconditionOp,
  RustPreconditionRhs,
  RustScalarType,
  RustType,
  SignedOrUnsignedDecimalString,
  type ValidatedTypedConformanceVector,
  validateRustFunctionSignature,
  validateRustValue,
  validateTypedConformanceVector,
} from "./rust-ir.ts";
export {
  bisectTrace,
  compareTraceNumbers,
  decodeTraceCoveragePolicy,
  DEFAULT_TRACE_COMMAND_TIMEOUT_MS,
  DEFAULT_TRACE_PREFIX_CAP,
  diffTrace,
  diffTraceDetailed,
  diffTraceJsonl,
  EXACT_TOLERANCE,
  hashEntrypointFile,
  type LocalizedTraceFailingVector,
  type NumericComparison,
  parseTraceJsonl,
  runTraceCommand,
  runTraceDiffCommands,
  splitCommand,
  type TraceCommandOptions,
  type TraceCommandRun,
  type TraceCommandSide,
  TraceCoverageEvidence,
  TraceCoveragePolicy,
  TraceDiffError,
  type TraceDiffOptions,
  type TraceDiffOutcome,
  type TraceDiffReceiptWithCoverage,
  type TraceEntrypoint,
  type TracePrecedingAction,
  type TraceSideSteps,
  type TraceStateFieldDiff,
  type TraceStateLocalization,
  type TraceStepSource,
  ulpDistance,
} from "./trace-diff.ts";
export {
  auditTraceSeamCoverage,
  auditTraceSeamCoverageIsolated,
  auditTraceSeamCoverageIsolatedWithConfig,
  decodeTraceDiffReceiptWithCoverage,
  decodeTraceSeamCoverageManifest,
  formatTraceAuditMarkdown,
  formatTraceAuditText,
  formatTraceDiffMarkdown,
  formatTraceDiffText,
  toleranceAtLeastAsStrict,
  type TraceSeamAuditIsolatedResult,
  type TraceSeamAuditRefusal,
  TraceSeamAuditRefusalReason,
  type TraceSeamAuditResult,
  TraceSeamCoverageManifest,
  TraceSeamCoverageRequirement,
} from "./trace-audit.ts";
export {
  classifyRustProfile,
  prepareRustSyntax,
  RustSyntaxUnavailable,
} from "./rust-syntax.ts";
export {
  checkWasmAbi,
  formatWasmAbiFindings,
  inspectWasmInterface,
  type WasmInterface,
} from "./wasm-abi.ts";

export { readTraceDeclarations } from "./trace-declaration.ts";
export type { DeclarationError } from "./declared-file.ts";
export {
  compareDeclaredTrace,
  type DeclaredTraceReport,
  type TraceCapture,
} from "./trace-declared.ts";
export {
  type ConfigPairError,
  PROOFSEAM_TOML_FILE,
  validateConfigPairAt,
  validateConfigPairTexts,
} from "./config-pair.ts";
export {
  type DeclaredProducerRun,
  type DeclaredTraceComparisonResult,
  type DeclaredTraceRefusal,
  type DeclaredTraceStderr,
  type DeclaredTraceSuiteReport,
  formatDeclaredTraceMarkdown,
  formatDeclaredTraceText,
  MAX_DECLARED_STDERR_BYTES,
  producerEnv,
  runDeclaredProducer,
  runDeclaredTraceComparison,
  runDeclaredTraceSuite,
} from "./trace-declared-runner.ts";
