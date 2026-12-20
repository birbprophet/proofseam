import { randomBytes } from "node:crypto";
import { existsSync, realpathSync } from "node:fs";
import * as P from "node:path";

import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Context from "effect/Context";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as Layer from "effect/Layer";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Ref from "effect/Ref";
import * as Schema from "effect/Schema";
import * as Semaphore from "effect/Semaphore";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import {
  createIndependentKernelVerifierLayer,
  type IndependentKernelChecker as IndependentKernelCheckerBase,
  type IndependentKernelOptions,
  type QuorumProcResult,
} from "./independent-kernel.ts";
import { auditReceipt, parseBuildOutput, scanClosure } from "./lean-audit.ts";
import { DRV_SRC } from "./lean-driver.ts";
import {
  capKilled,
  guardCommand,
  MemCapError,
  type MemGuard,
  nodeProbeHost,
  probeMemGuard,
  spawnOk,
  watchTree,
} from "./mem.ts";
import {
  buildSandboxInvocation,
  DRIVER_CACHES,
  execP,
  makeGetDrv,
  mkSbEnv,
  pickEnv,
  resolveBins,
  resolveSb,
  wrapErr,
} from "./sandbox.ts";
import {
  type ActiveSandbox,
  type Args,
  canon,
  type Cfg,
  DEFAULT_MEMORY_MAX_MIB,
  type EnvMap,
  errStr,
  type Fs,
  isExec,
  KERNEL_PIN,
  LEAN_THREADS,
  leanJ,
  type Lean4VerifierConfig,
  type LeanAuditReport,
  type LeanAuditStage,
  mkErr,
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
>()("@proofseam/verifier/VerifierBackend") {}

export { OLEAN_CODES, OLEAN_EXTENSIONS } from "./olean-audit.ts";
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
} from "./mem.ts";
export type { MemGuard, ProbeHost, ProcRow, RunOk, RunOutcome } from "./mem.ts";
export { auditOlean, inspectStatements } from "./inspect-olean.ts";
export { auditProofZoneDeclarations } from "./lean-audit.ts";
export { LEAN_FORBIDDEN_WORDS, LEAN_INPUT_POLICY } from "./lean-driver.ts";
export { buildSandboxInvocation, makeLeanDriverCache } from "./sandbox.ts";
export {
  DEFAULT_MEMORY_MAX_MIB,
  deriveKernelPin,
  KERNEL_PIN,
  KERNEL_VERSION,
  LEAN_THREADS,
  ProofZoneDeclKind,
  SandboxMode,
  VerifierDiagnosticCode,
  VerifierError,
  VerifyRequest,
} from "./types.ts";
export type {
  ActiveSandbox,
  KernelPin,
  Lean4VerifierConfig,
  LeanAuditReport,
  LeanAuditStage,
  LeanDriverCache,
  ModuleDeclaration,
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
    const [spawner, fs, projDir, env, eh, getSb, getDrv, getMem] = ctx;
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
      const sc = yield* sync(() => scanClosure({ c: cfg, dir: projDir, req }));
      const rawPin: unknown = req.specHash;
      if (rawPin !== "unpinned") {
        if (typeof rawPin !== "string" || !Schema.is(C.Sha256Digest)(rawPin))
          return yield* mkErr({
            m: mod,
            msg: `Invalid specHash pin: ${String(rawPin)}`,
            code: "invalid-input",
          });
        if (rawPin !== sc.specHash)
          return yield* mkErr({
            m: mod,
            msg: `spec hash ${sc.specHash} != pinned ${rawPin}`,
            code: "invalid-input",
          });
      }
      const s0 = yield* getSb;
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
      yield* Effect.forEach(sc.files, put, { concurrency: 1 });
      const abs = P.isAbsolute(lean);
      const bD = abs ? P.dirname(lean) : P.join(eh, "bin");
      const lp = Arr.join(Arr.dedupe([bD, "/usr/bin", "/bin"]), ":");
      const pv = process.platform === "win32" ? env.PATH : lp;
      const sr = abs ? P.dirname(P.dirname(canon(lean))) : "";
      const e0 = pv !== undefined ? { ...env, PATH: pv } : env;
      const hasSr = sr !== "" && existsSync(P.join(sr, "lib/lean"));
      const e1 = hasSr ? { ...e0, LEAN_SYSROOT: sr } : e0;
      const [rD, dBin] = yield* getDrv(spawner, fs, lean, e1);
      const [rS, rT] = [realpathSync(stg), realpathSync(tmpDir)];
      const sEnv = mkSbEnv({ e: e1, s: rS, t: rT });
      const run = (lbl: string, command: string, args: Args, o?: StepO) => {
        const inv = s0[0]
          ? buildSandboxInvocation({
              platform: s0[2],
              sandboxBin: s0[1],
              stageDir: rS,
              tmpDir: rT,
              writableStage: o?.rw,
              driverDir: o?.drv,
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
          Effect.mapError(wrapErr({ mod, lbl, ms }))
        );
      };
      const runD = (lbl: string, k: string, n: string, rw = false) => {
        const pre = dBin ? [] : [...leanJ, "--run", P.join(rD, "d.lean")];
        const a = [...pre, k, n, ...sc.closure];
        const p = run(lbl, dBin || lean, a, { rw, drv: rD });
        return Effect.flatMap(p, ({ out, err }) =>
          Str.trim(err)
            ? mkErr({ m: mod, msg: `Stderr: ${err}`, code: "process-failed" })
            : Effect.succeed(out)
        );
      };
      const rnd = () => randomBytes(8).toString("hex");
      const [dn, n] = [rnd(), rnd()];
      const dOut = yield* runD("lean build", "build", dn, true);
      const nMods = sc.closure.length;
      const buildInfo = yield* sync(() =>
        parseBuildOutput({ out: dOut, nonce: dn, expectedMods: nMods })
      );
      const lc = (m: string) => run("leanchecker", checker, [m]);
      const chk = Effect.forEach(sc.closure, lc, { concurrency: 2 });
      const [, rOut] = yield* Effect.all([chk, runD("audit", "audit", n)], {
        concurrency: 2,
      });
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
    const sb: SbRes = sbSem.withPermit(
      Effect.gen(function* () {
        const cached = yield* Ref.get(sbRef);
        if (cached !== undefined) return cached;
        const res = yield* resolveSb({ s, c, ep: env.PATH });
        if (res[0] || c.sandboxMode === "off") yield* Ref.set(sbRef, res);
        return res;
      })
    );
    const drvSem = yield* Semaphore.make(1);
    const drvScope = yield* Effect.scope;
    const sharedDrv =
      c.driverCache !== undefined
        ? DRIVER_CACHES.get(c.driverCache)
        : undefined;
    const getDrv = makeGetDrv({
      sem: drvSem,
      scope: drvScope,
      drvSrc: DRV_SRC,
      shared: sharedDrv,
    });
    const host = nodeProbeHost(process.env);
    const maxMiB = DEFAULT_MEMORY_MAX_MIB;
    const mem = yield* Effect.cached(
      probeMemGuard({ run: spawnOk(s), host, maxMiB })
    );
    const pd = P.resolve(c.projectDir);
    const ctx: RunCtx = [s, fs, pd, env, eh, sb, getDrv, mem];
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

export const makeIndependentKernelVerifierLayer =
  createIndependentKernelVerifierLayer<
    Lean4VerifierConfig,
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
              report: stage.report,
              leanBin: stage.leanBin,
              run: stage.run,
              runRaw: (driverDir, command, args, env, timeoutMs) => {
                if (!isExec(command))
                  return Effect.succeed<QuorumProcResult>({
                    _tag: "spawn-error",
                    detail: "missing binary",
                  });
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
                      command,
                      args,
                    })
                  : { command, args, env };
                const [cmd, finalArgs, finalEnv] = guardCommand({
                  guard: stage.memGuard,
                  cmd: inv.command,
                  args: inv.args,
                  env: inv.env,
                });
                const work = Effect.scoped(
                  Effect.gen(function* () {
                    const h = yield* spawner.spawn(
                      ChildProcess.make(cmd, [...finalArgs], {
                        cwd: stage.stageDir,
                        env: finalEnv,
                        extendEnv: false,
                        stdin: "ignore",
                        forceKillAfter: "2 seconds",
                      })
                    );
                    const rd = (s: typeof h.stdout) =>
                      s.pipe(Stream.decodeText, Stream.mkString);
                    const all = Effect.all(
                      [rd(h.stdout), rd(h.stderr), h.exitStatus],
                      { concurrency: "unbounded" }
                    );
                    const [out, err, st] =
                      stage.memGuard.kind === "watchdog"
                        ? yield* Effect.raceFirst(
                            all,
                            watchTree({
                              spawner,
                              platform: process.platform,
                              pid: Number(h.pid),
                              maxMiB: stage.memGuard.maxMiB,
                            })
                          )
                        : yield* all;
                    if (capKilled({ guard: stage.memGuard, status: st }))
                      return {
                        _tag: "mem-cap" as const,
                        detail: `memory cap ${String(stage.memGuard.maxMiB)} MiB exceeded`,
                      };
                    return st._tag === "Exited"
                      ? {
                          _tag: "exited" as const,
                          code: Number(st.code),
                          out,
                          err,
                        }
                      : { _tag: "spawn-error" as const, detail: st._tag };
                  })
                );
                return work.pipe(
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
