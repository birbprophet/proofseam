import { randomBytes } from "node:crypto";
import { realpathSync } from "node:fs";
import * as P from "node:path";

import * as Arr from "effect/Array";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Ref from "effect/Ref";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Semaphore from "effect/Semaphore";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  type MemGuard,
  nodeProbeHost,
  probeMemGuard,
  spawnOk,
} from "../mem.ts";
import { checkForbiddenDecls } from "./forbidden-decls.ts";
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
  CHECKER_CRASH_MAX_RETRIES,
  DRIVER_CACHES,
  execP,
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
  fail,
  type Fs,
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
  type VerifierError,
  type VerifyRequest,
} from "./types.ts";

type SbRes = Effect.Effect<ActiveSandbox, VerifierError>;
type GetDrv = ReturnType<typeof makeGetDrv>;
type MemRes = Effect.Effect<MemGuard>;
export type RunCtx = readonly [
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

export const makeLeanAudit = ({
  cfg,
  ctx,
  strictInternal,
  onStage,
}: {
  readonly cfg: Cfg;
  readonly ctx: RunCtx;
  readonly strictInternal: boolean;
  readonly onStage?:
    | ((stage: LeanAuditStage) => Effect.Effect<LeanAuditReport, VerifierError>)
    | undefined;
}) =>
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
          ...(o?.retrySilentCrash === undefined
            ? {}
            : { retrySilentCrash: o.retrySilentCrash }),
        }).pipe(
          Effect.timeout(Duration.millis(ms)),
          Effect.mapError(afterModules(args)),
          Effect.mapError(wrapErr({ mod, lbl, ms, closure: local.closure }))
        );
      };
      const rnd = () => randomBytes(8).toString("hex");
      const drv = getDrv({
        s: spawner,
        fs,
        lean,
        env: e1,
        sandbox: s0,
      });
      const staged = external
        ? stageExternalOleans({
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
        : Effect.succeed<ReadonlyArray<OleanArtifact>>([]);
      const [drvExit, oleansExit] = yield* Effect.all(
        [Effect.exit(drv), Effect.exit(staged)],
        { concurrency: 2 }
      );
      const [rD, dBin] = yield* drvExit;
      const oleans = yield* oleansExit;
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
        checker: (m) =>
          run("leanchecker", checker, [m], {
            retrySilentCrash: CHECKER_CRASH_MAX_RETRIES,
          }),
        driver: (nonce, m) => runD("kernel replay", "replay", nonce, [m]),
      });
      const chk = Effect.forEach(sc.closure, lc, { concurrency: 2 });
      const { forbidden } = policy;
      const fn = rnd();
      const forbidEff =
        forbidden.length === 0
          ? Effect.succeed("")
          : runD("forbidden declaration check", "forbid", fn, [
              String(forbidden.length),
              ...forbidden,
              ...sc.closure,
            ]);
      const auditEff = runD("audit", "audit", n, sc.closure);
      const [chkExit, auditExit, forbidExit] = yield* Effect.all(
        [Effect.exit(chk), Effect.exit(auditEff), Effect.exit(forbidEff)],
        { concurrency: 3 }
      );
      yield* chkExit;
      const rOut = yield* auditExit;
      const fOut = yield* forbidExit;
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

export const makeLeanAuditContext = (c: Lean4VerifierConfig) =>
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
    const probeSb = Effect.gen(function* () {
      const sharedHit = probeCache?.sb.get(sbKey);
      if (sharedHit !== undefined) return sharedHit;
      const res = yield* resolveSb({ s, c, ep: env.PATH });
      if (res[0] || c.sandboxMode === "off") probeCache?.sb.set(sbKey, res);
      return res;
    });
    const sb: SbRes = sbSem.withPermit(
      Effect.gen(function* () {
        const cached = yield* Ref.get(sbRef);
        if (cached !== undefined) return cached;
        const res =
          probeCache === undefined
            ? yield* probeSb
            : yield* probeCache.sbSem.withPermit(probeSb);
        if (res[0] || c.sandboxMode === "off") yield* Ref.set(sbRef, res);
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
    const probeMem = Effect.gen(function* () {
      const hit = probeCache?.mem.get(memKey);
      if (hit !== undefined) return { ...hit, maxMiB };
      const probed = yield* probeMemGuard({
        run: spawnOk(s),
        host,
        maxMiB,
      });
      probeCache?.mem.set(memKey, probed);
      return probed;
    });
    const mem = yield* Effect.cached(
      probeCache === undefined
        ? probeMem
        : probeCache.memSem.withPermit(probeMem)
    );
    const pd = P.resolve(c.projectDir);
    const ctx: RunCtx = [s, fs, pd, env, eh, sb, getDrv, mem, policy];
    return ctx;
  });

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
      return yield* makeLeanAudit({
        cfg: config,
        ctx,
        strictInternal: true,
      })(request);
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
        const audit = yield* makeLeanAudit({
          cfg: config,
          ctx,
          strictInternal: true,
          onStage: (stage) =>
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
                (m) =>
                  stage.run("kernel replay", checker, [m], {
                    retrySilentCrash: CHECKER_CRASH_MAX_RETRIES,
                  }),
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
            ),
        })(request);
        const replay = yield* Ref.get(recorded);
        if (replay === undefined)
          return yield* refuse("Kernel replay did not run");
        return { audit, replay };
      })
    );
  }
);
