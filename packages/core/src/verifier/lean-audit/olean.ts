import * as P from "node:path";

import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as FS from "effect/FileSystem";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { nodeProbeHost, probeMemGuard, spawnOk } from "../../mem.ts";
import { OLEAN_INSPECTOR } from "../lean-driver.ts";
import {
  buildSandboxInvocation,
  compileCachedLeanBin,
  execP,
  getProcessBinCache,
  mkSbEnv,
  pickEnv,
  resolveExecutableIdentity,
  resolveSb,
  wrapErr,
} from "../sandbox.ts";
import {
  DEFAULT_MEMORY_MAX_MIB,
  KERNEL_PIN,
  KERNEL_VERSION,
  leanJ,
  mkErr,
  SandboxMode,
  toErr,
} from "../types.ts";
import { OLEAN_ELAB_FLAGS } from "./inspect.ts";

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
    const sb = yield* resolveSb({
      s,
      c: { projectDir: stageDir, workspaceDir: stageDir, sandboxMode },
      ep: base.PATH,
    });
    if (!sb[0])
      return yield* mkErr({
        m: path,
        msg: "OS sandbox unavailable for untrusted olean audit",
        code: "sandbox-unavailable",
      });
    const bin = P.join(eh, KERNEL_PIN.elanBinDir);
    const rawCommand = P.join(
      bin,
      process.platform === "win32" ? "lean.exe" : "lean"
    );
    const cmdIdent = resolveExecutableIdentity({ command: rawCommand });
    if (Result.isFailure(cmdIdent))
      return yield* mkErr({
        m: path,
        msg: `Missing lean executable: ${rawCommand}`,
        code: "process-failed",
      });
    const command = cmdIdent.success.path;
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
      sandboxBin: sb[1],
      s,
      fs,
      lean: command,
      env,
      name: "olean",
      src: OLEAN_INSPECTOR,
      timeoutMs: 20_000,
      opts: { guard, extraLeanArgs: OLEAN_ELAB_FLAGS },
    });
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
      command: oBin !== "" ? oBin : command,
      args:
        oBin !== ""
          ? []
          : [
              ...leanJ,
              ...OLEAN_ELAB_FLAGS,
              "--run",
              P.join(oDir, "olean.lean"),
            ],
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
