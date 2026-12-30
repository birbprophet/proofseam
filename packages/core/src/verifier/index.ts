import { randomBytes } from "node:crypto";
import { realpathSync } from "node:fs";
import * as P from "node:path";

import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Context from "effect/Context";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as Layer from "effect/Layer";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Ref from "effect/Ref";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Semaphore from "effect/Semaphore";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  MemCapError,
  type MemGuard,
  nodeProbeHost,
  probeMemGuard,
  spawnOk,
} from "../mem.ts";
import { checkForbiddenDecls } from "./forbidden-decls.ts";
import {
  createIndependentKernelVerifierLayer,
  type IndependentKernelChecker as IndependentKernelCheckerBase,
  type IndependentKernelOptions,
  type QuorumProcResult,
} from "./independent-kernel.ts";
import {
  auditReceipt,
  parseBuildOutput,
  prepareLeanEnv,
  scanClosure,
} from "./lean-audit.ts";
import { afterModules, buildModules, exactReplay } from "./module-workers.ts";
import {
  bindSpecHash,
  checkRootPins,
  type DepPolicy,
  metaDepRecord,
  recheckStagedOleans,
  resolveDepPolicy,
  resolveSearchDirs,
} from "./olean-deps.ts";
import { makeOleanStage, stageExternalOleans } from "./olean-stage.ts";
import {
  buildSandboxInvocation,
  DRIVER_CACHES,
  execP,
  execRaw,
  getSpawnerProbeCache,
  makeGetDrv,
  mkSbEnv,
  pickEnv,
  resolveBins,
  resolveExecutableIdentity,
  resolveSb,
  wrapErr,
} from "./sandbox.ts";
import {
  type ActiveSandbox,
  type Args,
  type Cfg,
  DEFAULT_MEMORY_MAX_MIB,
  type EnvMap,
  errStr,
  fail,
  type Fs,
  KERNEL_PIN,
  LEAN_THREADS,
  leanJ,
  type Lean4VerifierConfig,
  type LeanAuditReport,
  type LeanAuditStage,
  mkErr,
  type OleanArtifact,
  type Pair,
  SB_TAG,
  type Spawner,
  type StepO,
  toErr,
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

type SbRes = Effect.Effect<ActiveSandbox, VerifierError>;
type GetDrv = ReturnType<typeof makeGetDrv>;
type MemRes = Effect.Effect<MemGuard>;
type RunCtx = readonly [
  Spawner,
  Fs,
  string,
  EnvMap,
  string,
  SbRes,
  GetDrv,
  MemRes,
  Result.Result<DepPolicy, VerifierError>,
];

const makeLeanAudit = (
  cfg: Cfg,
  ctx: RunCtx,
  strictInternal: boolean,
  onStage?: (
    stage: LeanAuditStage
  ) => Effect.Effect<LeanAuditReport, VerifierError>
) =>
  Effect.fn("VerifierBackend.auditModule")(function* (req: VerifyRequest) {
    const mod = req.moduleName;
    const [spawner, fs, projDir, env, eh, getSb, getDrv, getMem, getPolicy] =
      ctx;
    const sync = <A>(f: () => A) => Effect.try({ try: f, catch: toErr(mod) });
    return yield* Effect.gen(function* () {
      const ms = cfg.timeoutMs ?? 60_000;
      if (!Number.isFinite(ms) || ms <= 0)
        return yield* mkErr({
          m: mod,
          msg: "Invalid timeoutMs",
          code: "invalid-input",
        });
      const mm = cfg.memoryMaxMiB ?? DEFAULT_MEMORY_MAX_MIB;
      if (!Number.isSafeInteger(mm) || mm < 64)
        return yield* mkErr({
          m: mod,
          msg: "Invalid memoryMaxMiB",
          code: "invalid-input",
        });
      const policy = yield* Effect.fromResult(getPolicy);
      const searchDirs = yield* sync(() =>
        resolveSearchDirs(policy.searchDirs)
      );
      const local = yield* sync(() =>
        scanClosure({ c: cfg, dir: projDir, req, policy })
      );
      const external = local.externals.length > 0;
      const rawPin: unknown = req.specHash;
      if (rawPin !== "unpinned") {
        if (typeof rawPin !== "string" || !Schema.is(C.Sha256Digest)(rawPin))
          return yield* mkErr({
            m: mod,
            msg: `Invalid specHash pin: ${String(rawPin)}`,
            code: "invalid-input",
          });
        if (!external && rawPin !== local.specHash)
          return yield* mkErr({
            m: mod,
            msg: `spec hash ${local.specHash} != pinned ${rawPin}`,
            code: "invalid-input",
          });
      }
      const s0 = yield* getSb;
      if (external && !s0[0])
        return yield* mkErr({
          m: mod,
          msg: "OS sandbox unavailable for external olean reuse",
          code: "sandbox-unavailable",
        });
      const g0 = yield* getMem;
      const mg: MemGuard = { ...g0, maxMiB: mm };
      const [lean, checker] = yield* sync(() =>
        resolveBins({ c: cfg, eh, ep: env.PATH })
      );
      const stg = yield* fs.makeTempDirectoryScoped({ prefix: "ps-v-" });
      const tmpDir = yield* fs.makeTempDirectoryScoped({ prefix: "ps-tmp-" });
      const put = ([m, t]: Pair) => {
        const d = P.join(stg, `${Str.replace(/\./g, P.sep)(m)}.lean`);
        const mk = fs.makeDirectory(P.dirname(d), { recursive: true });
        return Effect.andThen(mk, fs.writeFileString(d, t));
      };
      yield* Effect.forEach(local.files, put, { concurrency: 1 });
      const e1 = prepareLeanEnv({ lean, env, eh });
      const [rD, dBin] = yield* getDrv({
        s: spawner,
        fs,
        lean,
        env: e1,
        sandbox: s0,
      });
      const [rS, rT] = [realpathSync(stg), realpathSync(tmpDir)];
      const oleanStage = yield* makeOleanStage({ fs, prefix: "ps-dep-" });
      const { depDir } = oleanStage;
      const extraLeanPaths = external ? [depDir] : [];
      const sEnv = mkSbEnv({ e: e1, s: rS, t: rT, extraLeanPaths });
      const run = (lbl: string, command: string, args: Args, o?: StepO) => {
        const inv = s0[0]
          ? buildSandboxInvocation({
              platform: s0[2],
              sandboxBin: s0[1],
              stageDir: rS,
              tmpDir: rT,
              writableStage: o?.rw,
              driverDir: o?.drv,
              extraLeanPaths,
              elanHome: eh,
              env: sEnv,
              command,
              args,
            })
          : { command, args, env: sEnv };
        const po = { cwd: rS, env: inv.env };
        return execP({
          s: spawner,
          c0: inv.command,
          a0: inv.args,
          o: po,
          g: mg,
        }).pipe(
          Effect.timeout(Duration.millis(ms)),
          Effect.mapError(afterModules(args)),
          Effect.mapError(wrapErr({ mod, lbl, ms, closure: local.closure }))
        );
      };
      const rnd = () => randomBytes(8).toString("hex");
      const oleans: ReadonlyArray<OleanArtifact> = external
        ? yield* stageExternalOleans({
            spawner,
            fs,
            lean,
            env: e1,
            sandboxBin: s0[1] ?? "",
            guard: mg,
            timeoutMs: ms,
            nonce: rnd,
            run,
            stage: oleanStage,
            projectDir: realpathSync(projDir),
            dirs: searchDirs,
            roots: policy.roots,
            metaRoots: policy.metaRoots,
            seeds: local.externals,
          })
        : [];
      const sc = external
        ? {
            ...local,
            closure: [
              ...Arr.map(oleans, (o) => o.moduleName),
              ...local.closure,
            ],
            specHash: bindSpecHash({ digests: local.digests, oleans }),
          }
        : local;
      yield* sync(() => {
        checkRootPins({ roots: policy.roots, oleans });
        if (rawPin !== "unpinned" && rawPin !== sc.specHash)
          fail({ msg: `spec hash ${sc.specHash} != pinned ${rawPin}` });
      });
      const runD = (
        lbl: string,
        k: string,
        n: string,
        mods: Args,
        rw = false
      ) => {
        const pre = dBin ? [] : [...leanJ, "--run", P.join(rD, "d.lean")];
        const a = [...pre, k, n, ...mods];
        const p = run(lbl, dBin || lean, a, { rw, drv: rD });
        return Effect.flatMap(p, ({ out, err }) =>
          Str.trim(err)
            ? mkErr({ m: mod, msg: `Stderr: ${err}`, code: "process-failed" })
            : Effect.succeed(out)
        );
      };
      const n = rnd();
      const nMods = 1;
      const parse = (out: string, nonce: string) =>
        parseBuildOutput({
          out,
          nonce,
          expectedMods: nMods,
          budgetLoc: policy.budgetLoc,
        });
      const buildInfo = yield* buildModules({
        closure: local.closure,
        files: local.files,
        stageDir: rS,
        stdRoot: local.stdRoot,
        nonce: rnd,
        run: (nonce, args) => runD("lean build", "build", nonce, args, true),
        parse,
      });
      const lc = exactReplay({
        closure: sc.closure,
        nonce: rnd,
        checker: (m) => run("leanchecker", checker, [m]),
        driver: (nonce, m) => runD("kernel replay", "replay", nonce, [m]),
      });
      const chk = Effect.forEach(sc.closure, lc, { concurrency: 2 });
      const [, rOut] = yield* Effect.all(
        [chk, runD("audit", "audit", n, sc.closure)],
        {
          concurrency: 2,
        }
      );
      const { forbidden } = policy;
      const fn = rnd();
      const fOut =
        forbidden.length === 0
          ? ""
          : yield* runD("forbidden declaration check", "forbid", fn, [
              String(forbidden.length),
              ...forbidden,
              ...sc.closure,
            ]);
      yield* sync(() => recheckStagedOleans({ stageDir: depDir, oleans }));
      const tag = s0[0] ? SB_TAG[s0[2]] : "none";
      const tags = [rOut, n, tag, mg.kind] as const;
      const report = yield* sync(() =>
        auditReceipt({
          req,
          sc,
          build: buildInfo,
          cfg,
          strictInternal,
          tags,
          budgetLoc: policy.budgetLoc,
          oleans,
          metaDeps: metaDepRecord({ metaRoots: policy.metaRoots, oleans }),
          forbidden,
        })
      );
      if (forbidden.length > 0)
        yield* sync(() =>
          checkForbiddenDecls({
            out: fOut,
            nonce: fn,
            names: forbidden,
            theorems: Arr.map(report.elaboratedTheorems ?? [], (t) => t.name),
          })
        );
      if (onStage === undefined) return report;
      return yield* onStage({
        report,
        stageDir: rS,
        tmpDir: rT,
        closure: sc.closure,
        env: sEnv,
        elanHome: eh,
        leanBin: lean,
        sandbox: s0,
        memGuard: mg,
        run,
      });
    }).pipe(Effect.scoped, Effect.mapError(toErr(mod)));
  });

const makeLeanAuditContext = (c: Lean4VerifierConfig) =>
  Effect.gen(function* () {
    const [s, fs] = [yield* CPS.ChildProcessSpawner, yield* FS.FileSystem];
    const [env, eh] = pickEnv(process.env);
    const sbSem = yield* Semaphore.make(1);
    const sbRef = yield* Ref.make<Effect.Success<SbRes> | undefined>(undefined);
    const sharedDrv =
      c.driverCache !== undefined
        ? DRIVER_CACHES.get(c.driverCache)
        : undefined;
    const probeCache =
      sharedDrv !== undefined && c.sandboxCommand === undefined
        ? getSpawnerProbeCache({ cache: sharedDrv, spawner: s })
        : undefined;
    const sbKey = `${c.sandboxMode ?? "strict"}|${env.PATH ?? ""}`;
    const sb: SbRes = sbSem.withPermit(
      Effect.gen(function* () {
        const cached = yield* Ref.get(sbRef);
        if (cached !== undefined) return cached;
        const sharedHit = probeCache?.sb.get(sbKey);
        if (sharedHit !== undefined) {
          yield* Ref.set(sbRef, sharedHit);
          return sharedHit;
        }
        const res = yield* resolveSb({ s, c, ep: env.PATH });
        if (res[0] || c.sandboxMode === "off") {
          yield* Ref.set(sbRef, res);
          probeCache?.sb.set(sbKey, res);
        }
        return res;
      })
    );
    const drvSem = yield* Semaphore.make(1);
    const drvScope = yield* Effect.scope;
    const policy = Result.try({
      try: () => resolveDepPolicy(c),
      catch: toErr(""),
    });
    const getDrv = makeGetDrv({
      sem: drvSem,
      scope: drvScope,
      drvSrc: Result.isSuccess(policy) ? policy.success.drvSrc : "",
      shared: sharedDrv,
    });
    const host = nodeProbeHost(process.env);
    const maxMiB = DEFAULT_MEMORY_MAX_MIB;
    const memKey = `${host.platform}|${host.probeBin}|${host.env.XDG_RUNTIME_DIR ?? ""}|${host.env.DBUS_SESSION_BUS_ADDRESS ?? ""}`;
    const mem = yield* Effect.cached(
      Effect.gen(function* () {
        const hit = probeCache?.mem.get(memKey);
        if (hit !== undefined) return { ...hit, maxMiB };
        const probed = yield* probeMemGuard({
          run: spawnOk(s),
          host,
          maxMiB,
        });
        probeCache?.mem.set(memKey, probed);
        return probed;
      })
    );
    const pd = P.resolve(c.projectDir);
    const ctx: RunCtx = [s, fs, pd, env, eh, sb, getDrv, mem, policy];
    return ctx;
  });

const makeLeanAuditRunner = (
  c: Lean4VerifierConfig,
  ctx: RunCtx,
  strictInternal: boolean,
  onStage?: (
    stage: LeanAuditStage
  ) => Effect.Effect<LeanAuditReport, VerifierError>
) => makeLeanAudit(c, ctx, strictInternal, onStage);

export const runStrictLeanAudit = Effect.fn("runStrictLeanAudit")(function* ({
  config,
  request,
}: {
  readonly config: Lean4VerifierConfig;
  readonly request: VerifyRequest;
}): Effect.fn.Return<
  LeanAuditReport,
  VerifierError,
  CPS.ChildProcessSpawner | Fs
> {
  return yield* Effect.scoped(
    Effect.gen(function* () {
      const ctx = yield* makeLeanAuditContext(config);
      return yield* makeLeanAudit(config, ctx, true)(request);
    })
  );
});

const hashStagedOleans = (stage: LeanAuditStage) =>
  Effect.gen(function* () {
    const fs = yield* FS.FileSystem;
    return yield* Effect.forEach(
      stage.closure,
      (moduleName) =>
        Effect.map(
          fs.readFile(
            P.join(
              stage.stageDir,
              `${Str.replaceAll(".", P.sep)(moduleName)}.olean`
            )
          ),
          (bytes) => ({ moduleName, sha256: C.sha256Digest(bytes) })
        ),
      { concurrency: 4 }
    );
  });

export interface KernelReplayRecord {
  readonly checkerDigest: C.Sha256Digest;
  readonly modules: ReadonlyArray<OleanArtifact>;
  readonly rehashed: ReadonlyArray<OleanArtifact>;
}

export const runReplayedLeanAudit = Effect.fn("runReplayedLeanAudit")(
  function* ({
    config,
    request,
  }: {
    readonly config: Lean4VerifierConfig;
    readonly request: VerifyRequest;
  }): Effect.fn.Return<
    {
      readonly audit: LeanAuditReport;
      readonly replay: KernelReplayRecord;
    },
    VerifierError,
    CPS.ChildProcessSpawner | Fs
  > {
    const mod = request.moduleName;
    const refuse = (msg: string) =>
      mkErr({ m: mod, msg, code: "process-failed" });
    return yield* Effect.scoped(
      Effect.gen(function* () {
        const ctx = yield* makeLeanAuditContext(config);
        const [, fs, , env, eh] = ctx;
        const recorded = yield* Ref.make<KernelReplayRecord | undefined>(
          undefined
        );
        const audit = yield* makeLeanAudit(config, ctx, true, (stage) =>
          Effect.gen(function* () {
            const [, checker] = yield* Effect.try({
              try: () => resolveBins({ c: config, eh, ep: env.PATH }),
              catch: toErr(mod),
            });
            const identity = yield* Effect.fromResult(
              resolveExecutableIdentity({ command: checker })
            );
            const before = yield* hashStagedOleans(stage);
            yield* Effect.forEach(
              stage.closure,
              (m) => stage.run("kernel replay", checker, [m]),
              { concurrency: 2 }
            );
            const after = yield* hashStagedOleans(stage);
            yield* Ref.set(recorded, {
              checkerDigest: identity.sha256,
              modules: before,
              rehashed: after,
            });
            return stage.report;
          }).pipe(
            Effect.provideService(FS.FileSystem, fs),
            Effect.mapError(toErr(mod))
          )
        )(request);
        const replay = yield* Ref.get(recorded);
        if (replay === undefined)
          return yield* refuse("Kernel replay did not run");
        return { audit, replay };
      })
    );
  }
);

export const makeLean4VerifierLayer = (
  c: Lean4VerifierConfig
): Layer.Layer<VerifierBackend, never, CPS.ChildProcessSpawner | Fs> =>
  Layer.effect(
    VerifierBackend,
    Effect.gen(function* () {
      const ctx = yield* makeLeanAuditContext(c);
      const strict = makeLeanAudit(c, ctx, true);
      return {
        kind: "lean4",
        toolchain: TOOLCHAIN,
        auditModule: makeLeanAudit(c, ctx, false),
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
          makeLeanAuditRunner(cfg, ctx, strictInternal, (stage) =>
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
            })
          )(req);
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
export {
  classifyImportedAxioms,
  type ImportedAxiomClassification,
  type ImportedAxiomRecord,
  LAKE_MANIFEST_LOCK_SCHEMA_VERSION,
  type LakeManifestLock,
  type LakeManifestPackage,
  parseLakeManifest,
  readLakeManifestLock,
} from "./lake-manifest.ts";
