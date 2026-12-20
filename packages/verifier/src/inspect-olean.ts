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

import { parseBuildOutput, scanClosure } from "./lean-audit.ts";
import { DRV_SRC } from "./lean-driver.ts";
import { type MemGuard, nodeProbeHost, probeMemGuard, spawnOk } from "./mem.ts";
import { OLEAN_INSPECTOR } from "./olean-audit.ts";
import {
  buildSandboxInvocation,
  compileCachedLeanBin,
  DRIVER_CACHES,
  execP,
  getProcessBinCache,
  mkSbEnv,
  pickEnv,
  resolveBins,
  resolveSb,
  wrapErr,
} from "./sandbox.ts";
import {
  buildStatementInspectorSource,
  parseStatementInspectorOutput,
  type StatementInspectReport,
  type StatementInspectRequest,
} from "./statement-inspect.ts";
import {
  type Args,
  badAx,
  canon,
  CONST_RE,
  DEFAULT_MEMORY_MAX_MIB,
  fail,
  KERNEL_PIN,
  KERNEL_VERSION,
  leanJ,
  mkErr,
  type Pair,
  SandboxMode,
  SB_TAG,
  sortStr,
  type StatementInspectConfig,
  STD_ALLOWED,
  type StepO,
  toErr,
  TOOLCHAIN,
  VerifierDiagnosticCode,
  type VerifierError,
} from "./types.ts";

const OLEAN_ELAB_FLAGS = [
  "-DautoImplicit=false",
  "-DwarningAsError=true",
] as const;

const INSPECT_ERR_RE =
  /^uncaught exception: (missing-theorem|forbidden-syntax|opaque-declaration|unexpected-axiom|unaudited-import|unresolved-dependency|budget-exceeded|spoofing|invalid-input) /u;

const wrapInspectErr =
  (mod: string, lbl: string, ms: number) => (c: unknown) => {
    if (lbl === "statement-inspect" && typeof c === "string") {
      const match = INSPECT_ERR_RE.exec(c);
      const code = match?.[1];
      if (code !== undefined && Schema.is(VerifierDiagnosticCode)(code))
        return mkErr({ m: mod, msg: c, code });
    }
    return wrapErr({ mod, lbl, ms })(c);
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
    const requestedTheorems = yield* sync(() => {
      if (req.theorems === undefined) return undefined;
      if (req.theorems.length === 0)
        fail({
          msg: "theorems filter must not be empty",
          code: "invalid-input",
        });
      for (const t of req.theorems) {
        if (!CONST_RE.test(t) || badAx(t) || /^_private(?:\.|$)/u.test(t))
          fail({ msg: `Invalid theorem name: ${t}`, code: "invalid-input" });
      }
      return Arr.dedupe(sortStr(req.theorems));
    });
    const [spawner, fs] = [
      yield* CPS.ChildProcessSpawner,
      yield* FS.FileSystem,
    ];
    const [env, eh] = pickEnv(process.env);
    const sb = yield* resolveSb({
      s: spawner,
      c: { ...c, sandboxMode: "strict" },
      ep: env.PATH,
    });
    if (!sb[0])
      return yield* mkErr({
        m: mod,
        msg: "OS sandbox unavailable for strict statement inspection",
        code: "sandbox-unavailable",
      });
    const g0 = yield* probeMemGuard({
      run: spawnOk(spawner),
      host: nodeProbeHost(process.env),
      maxMiB: mm,
    });
    const mg: MemGuard = { ...g0, maxMiB: mm };
    const [lean, checker] = yield* sync(() =>
      resolveBins({ c, eh, ep: env.PATH })
    );
    const projDir = P.resolve(c.projectDir);
    const sc = yield* sync(() =>
      scanClosure({
        c,
        dir: projDir,
        req: {
          moduleName: req.moduleName,
          specHash: req.specHash ?? "unpinned",
          sourcePath: req.sourcePath,
        },
      })
    );
    if (
      req.specHash !== undefined &&
      req.specHash !== "unpinned" &&
      req.specHash !== sc.specHash
    )
      return yield* mkErr({
        m: mod,
        msg: `spec hash ${sc.specHash} != pinned ${req.specHash}`,
        code: "invalid-input",
      });
    const stg = yield* fs.makeTempDirectoryScoped({ prefix: "ps-show-" });
    const tmpDir = yield* fs.makeTempDirectoryScoped({
      prefix: "ps-show-tmp-",
    });
    const put = ([m, t]: Pair) => {
      const d = P.join(stg, `${Str.replace(/\./g, P.sep)(m)}.lean`);
      return Effect.andThen(
        fs.makeDirectory(P.dirname(d), { recursive: true }),
        fs.writeFileString(d, t)
      );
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
    const [rS, rT] = [realpathSync(stg), realpathSync(tmpDir)];
    const sEnv = mkSbEnv({ e: e1, s: rS, t: rT });
    const sharedDrv =
      c.driverCache !== undefined
        ? (DRIVER_CACHES.get(c.driverCache) ?? getProcessBinCache())
        : getProcessBinCache();
    const [[drvDirResolved, drvBin], [inspectDirResolved, inspectBin]] =
      yield* Effect.all(
        [
          compileCachedLeanBin({
            cache: sharedDrv,
            s: spawner,
            fs,
            lean,
            env: e1,
            name: "d",
            src: DRV_SRC,
            timeoutMs: ms,
            opts: { guard: mg },
          }),
          compileCachedLeanBin({
            cache: sharedDrv,
            s: spawner,
            fs,
            lean,
            env: e1,
            name: "inspect",
            src: buildStatementInspectorSource(STD_ALLOWED),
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
      }).pipe(
        Effect.timeout(Duration.millis(ms)),
        Effect.mapError(wrapInspectErr(mod, lbl, ms))
      );
    };
    const rnd = () => randomBytes(8).toString("hex");
    const dn = rnd();
    const dPre =
      drvBin === ""
        ? [...leanJ, "--run", P.join(drvDirResolved, "d.lean")]
        : [];
    const { out: dOut, err: dErr } = yield* run(
      "lean build",
      drvBin || lean,
      [...dPre, "build", dn, ...sc.closure],
      { rw: true, drv: drvDirResolved }
    );
    if (Str.trim(dErr) !== "")
      return yield* mkErr({
        m: mod,
        msg: `Stderr: ${dErr}`,
        code: "process-failed",
      });
    yield* sync(() =>
      parseBuildOutput({
        out: dOut,
        nonce: dn,
        expectedMods: sc.closure.length,
      })
    );
    const nonce = rnd();
    const pre =
      inspectBin === ""
        ? [...leanJ, "--run", P.join(inspectDirResolved, "inspect.lean")]
        : [];
    const inspectArgs = [
      ...pre,
      nonce,
      req.moduleName,
      String(sc.closure.length),
      ...sc.closure,
      ...(requestedTheorems ?? []),
    ];
    const chk = Effect.forEach(
      sc.closure,
      (m) => run("leanchecker", checker, [m]),
      {
        concurrency: 2,
      }
    );
    const [, { out, err }] = yield* Effect.all(
      [
        chk,
        run("statement-inspect", inspectBin || lean, inspectArgs, {
          drv: inspectDirResolved,
        }),
      ],
      { concurrency: 2 }
    );
    if (Str.trim(err) !== "")
      return yield* mkErr({
        m: mod,
        msg: `Stderr: ${err}`,
        code: "process-failed",
      });
    const sandbox = SB_TAG[sb[2]];
    const parsed = parseStatementInspectorOutput({
      output: out,
      nonce,
      expectedVersion: KERNEL_VERSION,
      toolchain: TOOLCHAIN,
      moduleName: req.moduleName,
      specHash: sc.specHash,
      closureModules: sc.closure,
      stdAllowedPrefixes: STD_ALLOWED,
      expectedAxioms: c.expectedAxioms,
      requestedTheorems,
      sandbox,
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

export const auditOlean = ({
  path,
  sandboxMode = "strict",
}: {
  readonly path: string;
  readonly sandboxMode?: SandboxMode;
}) =>
  Effect.gen(function* () {
    if (sandboxMode === "off")
      return yield* mkErr({
        m: path,
        msg: "OS sandbox cannot be disabled for untrusted olean audit",
        code: "sandbox-unavailable",
      });
    const [s, fs] = [yield* CPS.ChildProcessSpawner, yield* FS.FileSystem];
    const [base, eh] = pickEnv(process.env);
    const stageDir = yield* fs.makeTempDirectoryScoped({ prefix: "ps-olean-" });
    const tmpDir = yield* fs.makeTempDirectoryScoped({ prefix: "ps-tmp-" });
    const cfg = { projectDir: stageDir, workspaceDir: stageDir, sandboxMode };
    const sb = yield* resolveSb({ s, c: cfg, ep: base.PATH });
    if (!sb[0])
      return yield* mkErr({
        m: path,
        msg: "OS sandbox unavailable for untrusted olean audit",
        code: "sandbox-unavailable",
      });
    const bin = P.join(eh, KERNEL_PIN.elanBinDir);
    const command = P.join(
      bin,
      process.platform === "win32" ? "lean.exe" : "lean"
    );
    const env = mkSbEnv({
      e: { ...base, LEAN_SYSROOT: P.dirname(bin), PATH: bin },
      s: stageDir,
      t: tmpDir,
    });
    const guard = yield* probeMemGuard({
      run: spawnOk(s),
      host: nodeProbeHost(process.env),
      maxMiB: DEFAULT_MEMORY_MAX_MIB,
    });
    const [oDir, oBin] = yield* compileCachedLeanBin({
      cache: getProcessBinCache(),
      s,
      fs,
      lean: command,
      env,
      name: "olean",
      src: OLEAN_INSPECTOR,
      timeoutMs: 20_000,
      opts: { guard, extraLeanArgs: OLEAN_ELAB_FLAGS },
    });
    const runCmd = oBin !== "" ? oBin : command;
    const args =
      oBin !== ""
        ? []
        : [...leanJ, ...OLEAN_ELAB_FLAGS, "--run", P.join(oDir, "olean.lean")];
    const dest = P.join(stageDir, "input.olean");
    yield* fs.copyFile(path, dest);
    yield* Effect.forEach(
      [".server", ".private"],
      (suffix) =>
        Effect.flatMap(fs.exists(path + suffix), (exists) =>
          exists ? fs.copyFile(path + suffix, dest + suffix) : Effect.void
        ),
      { concurrency: 1 }
    );
    const inv = buildSandboxInvocation({
      platform: sb[2],
      sandboxBin: sb[1],
      stageDir,
      tmpDir,
      driverDir: oDir,
      elanHome: eh,
      env,
      command: runCmd,
      args,
    });
    const { out, err } = yield* execP({
      s,
      c0: inv.command,
      a0: inv.args,
      o: { cwd: stageDir, env: inv.env },
      g: guard,
    }).pipe(
      Effect.timeout(Duration.seconds(20)),
      Effect.mapError(wrapErr({ mod: path, lbl: "audit", ms: 20_000 }))
    );
    if (err || Str.trim(out) !== `OK:${KERNEL_VERSION}`)
      return yield* mkErr({
        m: path,
        msg: err || out,
        code: "process-failed",
      });
  }).pipe(Effect.scoped, Effect.mapError(toErr(path)));
