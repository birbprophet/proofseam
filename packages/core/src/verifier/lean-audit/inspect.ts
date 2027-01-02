import { randomBytes } from "node:crypto";
import { existsSync, realpathSync } from "node:fs";
import * as P from "node:path";

import * as Arr from "effect/Array";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import {
  type MemGuard,
  nodeProbeHost,
  probeMemGuard,
  spawnOk,
} from "../../mem.ts";
import { afterModules, buildModules, exactReplay } from "../module-workers.ts";
import {
  bindSpecHash,
  checkRootPins,
  recheckStagedOleans,
  resolveDepPolicy,
  resolveSearchDirs,
  withMetaRoots,
} from "../olean-deps.ts";
import { makeOleanStage, stageExternalOleans } from "../olean-stage.ts";
import {
  buildSandboxInvocation,
  CHECKER_CRASH_MAX_RETRIES,
  compileCachedLeanBin,
  DRIVER_CACHES,
  execP,
  getProcessBinCache,
  getSpawnerProbeCache,
  mkSbEnv,
  pickEnv,
  readable,
  resolveBins,
  resolveSb,
  splitProtocol,
  wrapErr,
} from "../sandbox.ts";
import {
  buildStatementInspectorSource,
  parseStatementInspectorOutput,
  type StatementInspectReport,
  type StatementInspectRequest,
} from "../statement-inspect.ts";
import {
  type Args,
  badAx,
  canon,
  CONST_RE,
  DEFAULT_MEMORY_MAX_MIB,
  type EnvMap,
  fail,
  joinCsv,
  KERNEL_VERSION,
  leanJ,
  type LeanAuditReport,
  mkErr,
  type Pair,
  SandboxMode,
  SB_TAG,
  type StatementInspectConfig,
  STD_ALLOWED,
  type StepO,
  toErr,
  TOOLCHAIN,
  VerifierDiagnosticCode,
  type VerifierError,
} from "../types.ts";
import { sortUnique, scanClosure } from "./closure.ts";
import { parseBuildOutput } from "./receipt.ts";

export const authoredTheoremCount = (audit: LeanAuditReport): number =>
  Arr.filter(audit.elaboratedTheorems ?? [], (t) => !t.isDerived).length;
export const choiceTargetError = ({
  audit,
  moduleName,
  targets,
}: {
  readonly audit: LeanAuditReport;
  readonly moduleName: string;
  readonly targets: Args;
}): VerifierError | undefined => {
  const refused = Arr.filter(
    audit.elaboratedDefs ?? [],
    (d) => d.isChoiceSpec && targets.includes(d.name)
  );
  return refused.length === 0
    ? undefined
    : mkErr({
        m: moduleName,
        msg: `definition-choice ${moduleName}: emitter target depends on Classical.choice: ${joinCsv(Arr.map(refused, (d) => d.name))}`,
        code: "definition-choice",
      });
};
export const prepareLeanEnv = ({
  lean,
  env,
  eh,
}: {
  readonly lean: string;
  readonly env: EnvMap;
  readonly eh: string;
}) => {
  const abs = P.isAbsolute(lean);
  const bD = abs ? P.dirname(lean) : P.join(eh, "bin");
  const lp = Arr.join(Arr.dedupe([bD, "/usr/bin", "/bin"]), ":");
  const pv = process.platform === "win32" ? env.PATH : lp;
  const sr = abs ? P.dirname(P.dirname(canon(lean))) : "";
  const e0 = pv !== undefined ? { ...env, PATH: pv } : env;
  return sr !== "" && existsSync(P.join(sr, "lib/lean"))
    ? { ...e0, LEAN_SYSROOT: sr }
    : e0;
};
export const OLEAN_ELAB_FLAGS = [
  "-DautoImplicit=false",
  "-DwarningAsError=true",
] as const;
const INSPECT_ERR_RE =
  /^uncaught exception: (missing-theorem|forbidden-syntax|opaque-declaration|unexpected-axiom|unaudited-import|unresolved-dependency|budget-exceeded|spoofing|invalid-input) /u;
export const wrapInspectErr =
  ({ mod, lbl, ms, closure }: Parameters<typeof wrapErr>[0]) =>
  (c: unknown) => {
    if (lbl === "statement-inspect" && typeof c === "string") {
      const { detail } = splitProtocol(c);
      const code = INSPECT_ERR_RE.exec(detail)?.[1];
      if (code !== undefined && Schema.is(VerifierDiagnosticCode)(code))
        return mkErr({ m: mod, msg: readable(detail), code });
    }
    return wrapErr({ mod, lbl, ms, closure })(c);
  };
export const inspectStatements = ({
  config: c,
  request: req,
}: {
  readonly config: StatementInspectConfig;
  readonly request: StatementInspectRequest;
}): Effect.Effect<
  StatementInspectReport,
  VerifierError,
  CPS.ChildProcessSpawner | FS.FileSystem
> =>
  Effect.gen(function* () {
    const mod = req.moduleName;
    const sync = <A>(f: () => A) => Effect.try({ try: f, catch: toErr(mod) });
    if (c.zeroCache !== undefined && c.zeroCache !== true)
      return yield* mkErr({
        m: mod,
        msg: "zeroCache cannot be disabled for statement inspection",
        code: "invalid-input",
      });
    const mode = c.sandboxMode ?? "strict";
    if (!Schema.is(SandboxMode)(mode))
      return yield* mkErr({
        m: mod,
        msg: "Invalid sandboxMode",
        code: "invalid-input",
      });
    if (mode === "off")
      return yield* mkErr({
        m: mod,
        msg: "OS sandbox cannot be disabled for strict statement inspection",
        code: "sandbox-unavailable",
      });
    const ms = c.timeoutMs ?? 60_000;
    if (!Number.isFinite(ms) || ms <= 0)
      return yield* mkErr({
        m: mod,
        msg: "Invalid timeoutMs",
        code: "invalid-input",
      });
    const mm = c.memoryMaxMiB ?? DEFAULT_MEMORY_MAX_MIB;
    if (!Number.isSafeInteger(mm) || mm < 64)
      return yield* mkErr({
        m: mod,
        msg: "Invalid memoryMaxMiB",
        code: "invalid-input",
      });
    if (req.includeImports === true && req.theorems !== undefined)
      return yield* mkErr({
        m: mod,
        msg: "includeImports cannot be combined with a theorems filter",
        code: "invalid-input",
      });
    const policy = yield* sync(() => resolveDepPolicy(c));
    const searchDirs = yield* sync(() => resolveSearchDirs(policy.searchDirs));
    const requestedTheorems = yield* sync(() => {
      if (req.theorems === undefined) return undefined;
      if (req.theorems.length === 0)
        fail({
          msg: "theorems filter must not be empty",
          code: "invalid-input",
        });
      for (const t of req.theorems)
        if (!CONST_RE.test(t) || badAx(t) || /^_private(?:\.|$)/u.test(t))
          fail({ msg: `Invalid theorem name: ${t}`, code: "invalid-input" });
      return sortUnique(req.theorems);
    });
    const [spawner, fs] = [
      yield* CPS.ChildProcessSpawner,
      yield* FS.FileSystem,
    ];
    const [env, eh] = pickEnv(process.env);
    const sharedDrvForProbes =
      c.driverCache !== undefined
        ? DRIVER_CACHES.get(c.driverCache)
        : undefined;
    const probeCache =
      sharedDrvForProbes !== undefined && c.sandboxCommand === undefined
        ? getSpawnerProbeCache({ cache: sharedDrvForProbes, spawner })
        : undefined;
    const sbKey = `strict|${env.PATH ?? ""}`;
    const probeSb = Effect.gen(function* () {
      const sbHit = probeCache?.sb.get(sbKey);
      if (sbHit !== undefined) return sbHit;
      const res = yield* resolveSb({
        s: spawner,
        c: { ...c, sandboxMode: "strict" },
        ep: env.PATH,
      });
      if (res[0]) probeCache?.sb.set(sbKey, res);
      return res;
    });
    const sb =
      probeCache === undefined
        ? yield* probeSb
        : yield* probeCache.sbSem.withPermit(probeSb);
    if (!sb[0])
      return yield* mkErr({
        m: mod,
        msg: "OS sandbox unavailable for strict statement inspection",
        code: "sandbox-unavailable",
      });
    const host = nodeProbeHost(process.env);
    const memKey = `${host.platform}|${host.probeBin}|${host.env.XDG_RUNTIME_DIR ?? ""}|${host.env.DBUS_SESSION_BUS_ADDRESS ?? ""}`;
    const probeMem = Effect.gen(function* () {
      const memHit = probeCache?.mem.get(memKey);
      if (memHit !== undefined) return memHit;
      const res = yield* probeMemGuard({
        run: spawnOk(spawner),
        host,
        maxMiB: mm,
      });
      probeCache?.mem.set(memKey, res);
      return res;
    });
    const g0 =
      probeCache === undefined
        ? yield* probeMem
        : yield* probeCache.memSem.withPermit(probeMem);
    const mg: MemGuard = { ...g0, maxMiB: mm };
    const [lean, checker] = yield* sync(() =>
      resolveBins({ c, eh, ep: env.PATH })
    );
    const local = yield* sync(() =>
      scanClosure({
        c,
        dir: P.resolve(c.projectDir),
        policy,
        req: {
          moduleName: req.moduleName,
          specHash: req.specHash ?? "unpinned",
          sourcePath: req.sourcePath,
        },
      })
    );
    const external = local.externals.length > 0;
    const checkSpecPin = (specHash: C.Sha256Digest) => {
      if (
        req.specHash !== undefined &&
        req.specHash !== "unpinned" &&
        req.specHash !== specHash
      )
        fail({ msg: `spec hash ${specHash} != pinned ${req.specHash}` });
    };
    if (!external) yield* sync(() => checkSpecPin(local.specHash));
    const stg = yield* fs.makeTempDirectoryScoped({ prefix: "ps-show-" });
    const tmpDir = yield* fs.makeTempDirectoryScoped({
      prefix: "ps-show-tmp-",
    });
    yield* Effect.forEach(
      local.files,
      ([m, t]: Pair) => {
        const d = P.join(stg, `${Str.replace(/\./g, P.sep)(m)}.lean`);
        return Effect.andThen(
          fs.makeDirectory(P.dirname(d), { recursive: true }),
          fs.writeFileString(d, t)
        );
      },
      { concurrency: 1 }
    );
    const e1 = prepareLeanEnv({ lean, env, eh });
    const [rS, rT] = [realpathSync(stg), realpathSync(tmpDir)];
    const oleanStage = yield* makeOleanStage({ fs, prefix: "ps-show-dep-" });
    const { depDir } = oleanStage;
    const extraLeanPaths = external ? [depDir] : [];
    const sEnv = mkSbEnv({ e: e1, s: rS, t: rT, extraLeanPaths });
    const stdAllowedPrefixes =
      policy.metaRoots.size === 0 ? STD_ALLOWED : [...STD_ALLOWED, "Lean"];
    const sharedDrv =
      c.driverCache !== undefined
        ? (DRIVER_CACHES.get(c.driverCache) ?? getProcessBinCache())
        : getProcessBinCache();
    const [[drvDirResolved, drvBin], [inspectDirResolved, inspectBin]] =
      yield* Effect.all(
        [
          compileCachedLeanBin({
            cache: sharedDrv,
            sandboxBin: sb[1],
            s: spawner,
            fs,
            lean,
            env: e1,
            name: "d",
            src: policy.drvSrc,
            timeoutMs: ms,
            opts: { guard: mg },
          }),
          compileCachedLeanBin({
            cache: sharedDrv,
            sandboxBin: sb[1],
            s: spawner,
            fs,
            lean,
            env: e1,
            name: "inspect",
            src: withMetaRoots({
              source: buildStatementInspectorSource(stdAllowedPrefixes),
              metaRoots: policy.metaRoots,
            }),
            timeoutMs: ms,
            opts: { guard: mg },
          }),
        ],
        { concurrency: 2 }
      );
    const run = (lbl: string, command: string, args: Args, o?: StepO) => {
      const inv = buildSandboxInvocation({
        platform: sb[2],
        sandboxBin: sb[1],
        stageDir: rS,
        tmpDir: rT,
        writableStage: o?.rw,
        driverDir: o?.drv,
        extraLeanPaths,
        elanHome: eh,
        env: sEnv,
        command,
        args,
      });
      return execP({
        s: spawner,
        c0: inv.command,
        a0: inv.args,
        o: { cwd: rS, env: inv.env },
        g: mg,
        ...(o?.retrySilentCrash === undefined
          ? {}
          : { retrySilentCrash: o.retrySilentCrash }),
      }).pipe(
        Effect.timeout(Duration.millis(ms)),
        Effect.mapError(afterModules(args)),
        Effect.mapError(
          wrapInspectErr({ mod, lbl, ms, closure: local.closure })
        )
      );
    };
    const rnd = () => randomBytes(8).toString("hex");
    const oleans = external
      ? yield* stageExternalOleans({
          spawner,
          fs,
          lean,
          env: e1,
          sandboxBin: sb[1],
          guard: mg,
          timeoutMs: ms,
          nonce: rnd,
          run,
          stage: oleanStage,
          projectDir: realpathSync(P.resolve(c.projectDir)),
          dirs: searchDirs,
          roots: policy.roots,
          metaRoots: policy.metaRoots,
          seeds: local.externals,
        })
      : [];
    const sc = external
      ? {
          closure: [...Arr.map(oleans, (o) => o.moduleName), ...local.closure],
          specHash: bindSpecHash({ digests: local.digests, oleans }),
        }
      : local;
    yield* sync(() => {
      checkRootPins({ roots: policy.roots, oleans });
      checkSpecPin(sc.specHash);
    });
    const dPre =
      drvBin === ""
        ? [...leanJ, "--run", P.join(drvDirResolved, "d.lean")]
        : [];
    const runWorker = (command: string, workerNonce: string, args: Args) =>
      Effect.flatMap(
        run(
          command === "build" ? "lean build" : "kernel replay",
          drvBin || lean,
          [...dPre, command, workerNonce, ...args],
          { rw: command === "build", drv: drvDirResolved }
        ),
        ({ out, err }) =>
          Str.trim(err) !== ""
            ? mkErr({ m: mod, msg: `Stderr: ${err}`, code: "process-failed" })
            : Effect.succeed(out)
      );
    const parse = (out: string, workerNonce: string) =>
      parseBuildOutput({
        out,
        nonce: workerNonce,
        expectedMods: 1,
        budgetLoc: policy.budgetLoc,
      });
    yield* buildModules({
      closure: local.closure,
      files: local.files,
      stageDir: rS,
      stdRoot: local.stdRoot,
      nonce: rnd,
      run: (workerNonce, args) => runWorker("build", workerNonce, args),
      parse,
    });
    const nonce = rnd();
    const pre =
      inspectBin === ""
        ? [...leanJ, "--run", P.join(inspectDirResolved, "inspect.lean")]
        : [];
    const replay = exactReplay({
      closure: sc.closure,
      nonce: rnd,
      checker: (m) =>
        run("leanchecker", checker, [m], {
          retrySilentCrash: CHECKER_CRASH_MAX_RETRIES,
        }),
      driver: (replayNonce, m) => runWorker("replay", replayNonce, [m]),
    });
    const [, { out, err }] = yield* Effect.all(
      [
        Effect.forEach(sc.closure, replay, { concurrency: 2 }),
        run(
          "statement-inspect",
          inspectBin || lean,
          [
            ...pre,
            nonce,
            req.moduleName,
            String(sc.closure.length),
            ...sc.closure,
            ...(req.includeImports === true ? ["--imports"] : []),
            ...(requestedTheorems ?? []),
          ],
          { drv: inspectDirResolved }
        ),
      ],
      { concurrency: 2 }
    );
    if (Str.trim(err) !== "")
      return yield* mkErr({
        m: mod,
        msg: `Stderr: ${err}`,
        code: "process-failed",
      });
    yield* sync(() => recheckStagedOleans({ stageDir: depDir, oleans }));
    const parsed = parseStatementInspectorOutput({
      output: out,
      nonce,
      expectedVersion: KERNEL_VERSION,
      toolchain: TOOLCHAIN,
      moduleName: req.moduleName,
      specHash: sc.specHash,
      closureModules: sc.closure,
      stdAllowedPrefixes,
      metaRoots: policy.metaRoots,
      expectedAxioms: c.expectedAxioms,
      requestedTheorems,
      includeImports: req.includeImports,
      sandbox: SB_TAG[sb[2]],
      memGuard: mg.kind,
    });
    if (Result.isFailure(parsed))
      return yield* mkErr({
        m: mod,
        msg: parsed.failure.message,
        code: parsed.failure.code,
      });
    return parsed.success;
  }).pipe(Effect.scoped, Effect.mapError(toErr(req.moduleName)));
