import * as Cause from "effect/Cause";
import * as Context from "effect/Context";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

import * as C from "../contract/index.ts";
import { MemCapError } from "../mem.ts";
import {
  createIndependentKernelVerifierLayer,
  type IndependentKernelChecker as IndependentKernelCheckerBase,
  type IndependentKernelOptions,
  type QuorumProcResult,
} from "./independent-kernel.ts";
import { makeLeanAudit, makeLeanAuditContext } from "./lean-runner.ts";
import {
  buildSandboxInvocation,
  execRaw,
  resolveExecutableIdentity,
} from "./sandbox.ts";
import {
  errStr,
  type Fs,
  KERNEL_PIN,
  LEAN_THREADS,
  type Lean4VerifierConfig,
  type LeanAuditReport,
  mkErr,
  TOOLCHAIN,
  type VerifierBackendShape,
  type VerifierError,
  type VerifyRequest,
} from "./types.ts";

export class VerifierBackend extends Context.Service<
  VerifierBackend,
  VerifierBackendShape
>()("@proofseam/core/verifier/VerifierBackend") {}

export { OLEAN_CODES, OLEAN_EXTENSIONS } from "./statement-inspect.ts";
export {
  buildStatementInspectorSource,
  computeStatementHash,
  computeStatementReportDigest,
  computeTransitiveClosureHash,
  formatStatementInspectReport,
  InspectedTheoremStatement,
  MAX_STATEMENT_CLOSURE_CONSTS,
  parseStatementInspectorOutput,
  scanStatementSource,
  STATEMENT_INSPECT_SCHEMA_VERSION,
  StatementClosureEntry,
  StatementConstantKind,
  StatementInspectErrorCode,
  StatementInspectParseError,
  StatementInspectReport,
  StatementInspectRequest,
  StatementSandboxTag,
} from "./statement-inspect.ts";
export type { ParseStatementInspectorInput } from "./statement-inspect.ts";
export {
  compareReceiptJsonPair,
  compareStatementImmutability,
  computeReceiptSetDigest,
  computeStatementsClosureDigest,
  evaluateStatementImmutabilityJson,
  ImmutabilityStatementsInput,
  STATEMENT_IMMUTABILITY_SCHEMA_VERSION,
  StatementImmutabilityActualDigests,
  StatementImmutabilityFinding,
  StatementImmutabilityInput,
  StatementImmutabilityPin,
  StatementImmutabilityVerdict,
  StatementImmutabilityViolationCode,
} from "./statement-immutability.ts";
export {
  buildVerdictAxiomsFromAuditReports,
  buildVerdictAxiomsLedger,
  computeVerdictAxiomsDigest,
  diffVerdictAxioms,
  extractAssumptionsFromAuditReport,
  formatVerdictAxioms,
  formatVerdictAxiomsDiff,
  formatVerdictAxiomsJson,
  isForbiddenKernelAxiom,
  parseVerdictAxioms,
  parseVerdictAxiomsJson,
  VERDICT_ASSUMPTION_KINDS,
  VERDICT_AXIOMS_SCHEMA_VERSION,
  VerdictAssumptionKind,
  VerdictAxiomApproval,
  VerdictAxiomEntry,
  VerdictAxiomFinding,
  VerdictAxiomFindingCode,
  VerdictAxiomsDiffResult,
  VerdictAxiomsError,
  VerdictAxiomsErrorCode,
  VerdictAxiomsLedger,
  VerdictToken,
} from "./verdict-axioms.ts";
export type {
  AuditReportAssumptionSource,
  BuildFromAuditReportsInput,
  DiffVerdictAxiomsInput,
  VerdictAxiomsBuildInput,
  VerdictAxiomsGranularity,
} from "./verdict-axioms.ts";
export {
  capKilled,
  capMessage,
  guardCommand,
  parseProcStatus,
  parsePsRows,
  PROBE_MIB,
  probeMemGuard,
  treePids,
  treeRssKiB,
  watchTree,
} from "../mem.ts";
export type {
  MemGuard,
  ProbeHost,
  ProcRow,
  RunOk,
  RunOutcome,
} from "../mem.ts";
export {
  auditOlean,
  auditProofZoneDeclarations,
  authoredTheoremCount,
  choiceTargetError,
  inspectStatements,
} from "./lean-audit.ts";
export {
  DRV_SRC,
  LEAN_FORBIDDEN_WORDS,
  LEAN_INPUT_POLICY,
  OLEAN_INSPECTOR,
} from "./lean-driver.ts";
export { runReplayedLeanAudit, runStrictLeanAudit } from "./lean-runner.ts";
export type { KernelReplayRecord } from "./lean-runner.ts";
export {
  buildSandboxInvocation,
  makeLeanDriverCache,
  resolveExecutableIdentity,
} from "./sandbox.ts";
export type { ExecutableIdentity } from "./sandbox.ts";
export {
  DEFAULT_MEMORY_MAX_MIB,
  deriveKernelPin,
  isAuditableModuleName,
  KERNEL_PIN,
  KERNEL_VERSION,
  LEAN_THREADS,
  ProofZoneDeclKind,
  SandboxMode,
  VerifierDiagnosticCode,
  VerifierError,
  VerifyRequest,
} from "./types.ts";
export {
  AssayReport,
  assayGatePassed,
  ModuleAssayReport,
  parseAssayOutput,
  resolveAssayTargets,
  runModuleDefinitionHoleGate,
  selectModuleEmitterTargets,
  VacuityVerdict,
} from "./assay-gate.ts";
export type { ModuleDefinitionHoleGateInput } from "./assay-gate.ts";
export type {
  ActiveSandbox,
  ElaboratedDefInfo,
  ElaboratedTheoremInfo,
  KernelPin,
  Lean4VerifierConfig,
  LeanAuditReport,
  LeanAuditStage,
  LeanDependency,
  LeanDependencyConfig,
  LeanDriverCache,
  LeanPolicyConfig,
  ModuleDeclaration,
  OleanArtifact,
  ProofZoneViolation,
  SandboxSpec,
  StatementInspectConfig,
  VerifierBackendShape,
} from "./types.ts";

export const makeLean4VerifierLayer = (
  c: Lean4VerifierConfig
): Layer.Layer<VerifierBackend, never, CPS.ChildProcessSpawner | Fs> =>
  Layer.effect(
    VerifierBackend,
    Effect.gen(function* () {
      const ctx = yield* makeLeanAuditContext(c);
      const strict = makeLeanAudit({ cfg: c, ctx, strictInternal: true });
      return {
        kind: "lean4",
        toolchain: TOOLCHAIN,
        auditModule: makeLeanAudit({ cfg: c, ctx, strictInternal: false }),
        verifyModule: (r) => Effect.map(strict(r), (x) => x.receipt),
      };
    })
  );

type ReceiptKeyConfig = Pick<
  IndependentKernelOptions<VerifyRequest, VerifierError>,
  "receiptHmacKey"
>;
const signAudit = (
  report: LeanAuditReport,
  secret: string | Uint8Array | undefined
): LeanAuditReport =>
  secret === undefined
    ? report
    : Result.match(C.signReceiptHmac(report.receipt, secret), {
        onFailure: () => report,
        onSuccess: (receipt) => ({ ...report, receipt }),
      });

export const makeIndependentKernelVerifierLayer =
  createIndependentKernelVerifierLayer<
    Lean4VerifierConfig & ReceiptKeyConfig,
    VerifyRequest,
    C.VerificationReceipt,
    LeanAuditReport,
    VerifierError,
    VerifierBackend,
    VerifierBackendShape
  >({
    service: VerifierBackend,
    toolchain: KERNEL_PIN.toolchain,
    defaultThreads: LEAN_THREADS,
    makeError: (moduleName, code, message) =>
      mkErr({
        m: moduleName,
        msg: message,
        code,
        backend: "independent-kernel",
      }),
    retagError: (e) =>
      e.backend === "independent-kernel"
        ? e
        : mkErr({
            m: e.moduleName,
            msg: e.message,
            code: e.code,
            backend: "independent-kernel",
          }),
    withReceipt: (report, receipt) => ({ ...report, receipt }),
    makeService: (auditModule, verifyModule) => ({
      kind: "independent-kernel",
      toolchain: TOOLCHAIN,
      auditModule,
      verifyModule,
    }),
    prepare: (cfg) =>
      Effect.gen(function* () {
        const spawner = yield* CPS.ChildProcessSpawner;
        const ctx = yield* makeLeanAuditContext(cfg);
        return (req, strictInternal, onStage) =>
          makeLeanAudit({
            cfg,
            ctx,
            strictInternal,
            onStage: (stage) =>
              onStage({
                report: signAudit(stage.report, cfg.receiptHmacKey),
                leanBin: stage.leanBin,
                run: stage.run,
                runRaw: (driverDir, command, args, env, timeoutMs) => {
                  const ident = resolveExecutableIdentity({ command });
                  if (Result.isFailure(ident))
                    return Effect.succeed<QuorumProcResult>({
                      _tag: "spawn-error",
                      detail: ident.failure.message,
                    });
                  const resolvedCommand = ident.success.path;
                  const inv = stage.sandbox[0]
                    ? buildSandboxInvocation({
                        platform: stage.sandbox[2],
                        sandboxBin: stage.sandbox[1],
                        stageDir: stage.stageDir,
                        tmpDir: stage.tmpDir,
                        writableStage: false,
                        driverDir,
                        elanHome: stage.elanHome,
                        env,
                        command: resolvedCommand,
                        args,
                      })
                    : { command: resolvedCommand, args, env };
                  return execRaw({
                    s: spawner,
                    c0: inv.command,
                    a0: inv.args,
                    o: { cwd: stage.stageDir, env: inv.env },
                    g: stage.memGuard,
                  }).pipe(
                    Effect.map(({ out, err, status }): QuorumProcResult =>
                      status._tag === "Exited"
                        ? {
                            _tag: "exited",
                            code: Number(status.code),
                            out,
                            err,
                          }
                        : { _tag: "spawn-error", detail: status._tag }
                    ),
                    Effect.timeout(Duration.millis(timeoutMs)),
                    Effect.catchCause(
                      (cause): Effect.Effect<QuorumProcResult> => {
                        const sq = Cause.squash(cause);
                        if (Cause.isTimeoutError(sq))
                          return Effect.succeed({ _tag: "timeout" });
                        if (Schema.is(MemCapError)(sq))
                          return Effect.succeed({
                            _tag: "mem-cap",
                            detail: sq.message,
                          });
                        return Effect.succeed({
                          _tag: "spawn-error",
                          detail: errStr(sq),
                        });
                      }
                    )
                  );
                },
              }),
          })(req);
      }),
  });

export type IndependentKernelVerifierConfig = Lean4VerifierConfig &
  IndependentKernelOptions<VerifyRequest, VerifierError>;
export type IndependentKernelChecker = IndependentKernelCheckerBase<
  VerifyRequest,
  VerifierError
>;
export type {
  IndependentKernelBinaryChecker,
  IndependentKernelBinaryKind,
  IndependentKernelCustomChecker,
  IndependentKernelOptions,
  IndependentKernelRunnerInput,
  IndependentKernelWasmChecker,
  SleanPreFilterConfig,
} from "./independent-kernel.ts";
