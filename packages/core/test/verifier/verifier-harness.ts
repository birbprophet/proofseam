import { execFile, execFileSync, spawnSync } from "node:child_process";
import {
  accessSync,
  constants,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { createServer } from "node:net";
import { homedir, tmpdir } from "node:os";
import { delimiter, dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";

import { NodeServices } from "@effect/platform-node";
import { assert } from "@effect/vitest";
import type { InterleavingScheduler } from "@milkenjoyer/formal";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Q from "@proofseam/core/verifier/nanoda-quorum";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Context from "effect/Context";
import * as Deferred from "effect/Deferred";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as FS from "effect/FileSystem";
import * as Layer from "effect/Layer";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Queue from "effect/Queue";
import * as Rec from "effect/Record";
import * as Ref from "effect/Ref";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Scope from "effect/Scope";
import * as Sink from "effect/Sink";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

export type Pair = readonly [string, string];
export type Code = V.VerifierDiagnosticCode;
export type Cfg = V.Lean4VerifierConfig;
export type Fx = readonly [string, string, Code, RegExp];
export type Call = readonly [string, ReadonlyArray<string>, boolean];
export type SpL = Layer.Layer<
  CPS.ChildProcessSpawner,
  never,
  CPS.ChildProcessSpawner
>;
type FaultMode =
  | "ok"
  | "escape"
  | "malformed"
  | "crash"
  | "okThenCrash"
  | "hang";
export interface WorkerRecord {
  readonly id: number;
  readonly pid: number;
  readonly requests: Array<string>;
  readonly active: Set<string>;
  maxConcurrent: number;
  retired: boolean;
  dispatchedAfterRetire: boolean;
  faulted: boolean;
  exited: boolean;
  wroteOkBeforeFault: boolean;
}

export const ROOT = fileURLToPath(new URL("../../../../", import.meta.url));
export const LEAN_DIR = join(ROOT, "lean");
export const cfg = { projectDir: LEAN_DIR, workspaceDir: ROOT };
export const [TC, K_SEC, SEC, TOK] = [
  V.KERNEL_PIN.toolchain,
  "PROOFSEAM_REDTEAM_SECRET",
  "ps-redteam-secret-7f3a",
  "ps-host-canary-9e1c",
];
export const [S, PF, UI] = [
  "forbidden-syntax",
  "process-failed",
  "unaudited-import",
] as const;
export const [CPU_MS, STEP_MS, mkL, NS] = [
  2500,
  20_000,
  V.makeLean4VerifierLayer,
  NodeServices.layer,
];
const eq = assert.strictEqual;
export const [DW, LIN] = [
  process.platform === "darwin",
  process.platform === "linux",
];
export const REQ_SB =
  DW ||
  (LIN &&
    (process.env.CI === "true" ||
      process.env.PROOFSEAM_REQUIRE_SANDBOX === "1"));
export const LIVE_MODE: V.SandboxMode = REQ_SB ? "strict" : "auto";
export const VALID = "theorem valid : 1 + 1 = 2 := rfl";
export const elanHome = process.env.ELAN_HOME ?? join(homedir(), ".elan");
export const elanBin = join(elanHome, "bin");
const tcBin = join(elanHome, V.KERNEL_PIN.elanBinDir);
const sysroot = join(elanHome, dirname(V.KERNEL_PIN.elanBinDir));
const exe = process.platform === "win32" ? ".exe" : "";
export const [lean, leanc] = [
  join(tcBin, `lean${exe}`),
  join(tcBin, `leanc${exe}`),
];
export const leanEnv = {
  ...process.env,
  ELAN_TOOLCHAIN: TC,
  LEAN_SYSROOT: sysroot,
};
export const coldFlags = [
  "-j",
  "1",
  "-DautoImplicit=false",
  "-DrelaxedAutoImplicit=false",
  "-DwarningAsError=true",
  "--stdin",
];
export const FAKE_PID_BASE = 999_000_000;

const parse3 = (xs: ReadonlyArray<string>) =>
  Arr.map(xs, (r) => {
    const p = Str.split(" ;; ")(r);
    return [p[0], p[1] ?? "", p[2] ?? ""] as const;
  });
export const POLICY_PAIRS = parse3([
  "axiom forged : False ;; theorem forged : True := trivial ;; custom-axiom",
  "theorem t : False := sorry ;; theorem t : True := trivial ;; sorry",
  "theorem t : False := sorryAx False false ;; theorem t : True := trivial ;; sorryAx",
  "theorem t : 2 + 2 = 4 := by native_decide ;; theorem t : 2 + 2 = 4 := rfl ;; native_decide",
  "theorem t : 2 + 2 = 4 := by decide +native ;; theorem t : 2 + 2 = 4 := by decide ;; decide-native",
  "theorem t : False := Lean.ofReduceBool true false rfl ;; theorem t : True := trivial ;; ofReduceBool",
  "theorem t : False := Lean.trustCompiler ;; theorem t : True := trivial ;; trustCompiler",
  "opaque secret : Nat := 1 ;; def secret : Nat := 1 ;; opaque",
  "partial def loop : Nat := loop ;; def loop : Nat := 0 ;; partial",
  "unsafe def bad : Nat := 0 ;; def bad : Nat := 0 ;; unsafe",
]);
export const KERNEL_PAIRS = parse3([
  "theorem warn (unused : Nat) : True := trivial ;; theorem warn (_unused : Nat) : True := trivial ;; warning-as-error",
  "theorem badTy : Nat := true ;; theorem goodTy : (0 : Nat) = 0 := rfl ;; type-mismatch",
  "theorem badId : unknownIdent = unknownIdent := rfl ;; theorem goodId (n : Nat) : n = n := rfl ;; unknown-identifier",
  "theorem falseGoal : False := by trivial ;; theorem trueGoal : True := by trivial ;; false-theorem",
]);
export const ADVERSARIAL_PAIRS = [...POLICY_PAIRS, ...KERNEL_PAIRS];

export const isStr = (a: unknown): a is string => typeof a === "string";
export const alive = (pid: number) => {
  try {
    return !/^State:\s+[ZXx]\b/mu.test(
      readFileSync(`/proc/${String(pid)}/status`, "utf8")
    );
  } catch {
    return false;
  }
};
export const pidOf = (pids: readonly number[]) => {
  assert.lengthOf(pids, 1);
  const pid = pids[0] ?? 0;
  eq(readFileSync(`/proc/${String(pid)}/comm`, "utf8"), "lean\n");
  return pid;
};
export const findBinary = (name: string) => {
  for (const d of [
    tcBin,
    elanBin,
    ...Str.split(delimiter)(process.env.PATH ?? ""),
  ]) {
    if (d === "") continue;
    const p = join(d, name);
    if (statSync(p, { throwIfNoEntry: false })?.isFile() !== true) continue;
    try {
      accessSync(p, constants.X_OK);
      return p;
    } catch {
      continue;
    }
  }
  return undefined;
};
const execFileAsync = promisify(execFile);
const execAsync = (
  cmd: string,
  args: ReadonlyArray<string>,
  cwd: string,
  timeout = 15_000
) =>
  Effect.map(
    Effect.promise(() =>
      execFileAsync(cmd, [...args], {
        cwd,
        env: leanEnv,
        encoding: "utf8",
        timeout,
      })
    ),
    (r) => r.stdout
  );
const withTempDir = <A, E, R>(
  prefix: string,
  use: (dir: string) => Effect.Effect<A, E, R>
) =>
  Effect.acquireUseRelease(
    Effect.sync(() => mkdtempSync(join(tmpdir(), prefix))),
    use,
    (d) => Effect.sync(() => rmSync(d, { recursive: true, force: true }))
  );
const writeMod = (dir: string, rel: string, text: string) => {
  const full = join(dir, rel);
  mkdirSync(dirname(full), { recursive: true });
  writeFileSync(full, text);
  return full;
};
const writeFiles = (dir: string, files: ReadonlyArray<Pair>) => {
  for (const [r, t] of files) writeMod(dir, r, t);
};
const compileExport = (
  dir: string,
  mod: string,
  rel: string,
  decls: ReadonlyArray<string>
) => {
  const env = {
    ...process.env,
    PATH: `${tcBin}${delimiter}${elanBin}${delimiter}${process.env.PATH ?? ""}`,
    LEAN_PATH: dir,
  };
  const c = spawnSync(
    lean,
    ["-o", join(dir, `${rel}.olean`), join(dir, `${rel}.lean`)],
    { cwd: dir, env, encoding: "utf8" }
  );
  eq(c.status, 0, c.stderr);
  const e = spawnSync(join(tcBin, "leanexport"), [mod, "--", ...decls], {
    cwd: dir,
    env,
    encoding: "utf8",
  });
  eq(e.status, 0, e.stderr);
  const art = { payload: e.stdout, expectedDigest: C.sha256Digest(e.stdout) };
  assert.isTrue(Q.validateLeanExportArtifact(art));
  return art;
};
const compileHelper = (dir: string, name: string, src: string) => {
  const [lf, cf, bin] = [
    join(dir, `${name}.lean`),
    join(dir, `${name}.c`),
    join(dir, name),
  ];
  writeFileSync(lf, src);
  if (
    process.platform === "win32" ||
    !existsSync(join(sysroot, "lib/lean")) ||
    !existsSync(leanc)
  )
    return "";
  const o = { cwd: dir, env: leanEnv, timeout: 30_000 };
  execFileSync(lean, ["-j2", "-R", dir, "-c", cf, lf], o);
  execFileSync(
    leanc,
    [
      "-O0",
      cf,
      "-o",
      bin,
      "-lleanshared",
      `-Wl,-rpath,${join(sysroot, "lib/lean")}`,
    ],
    o
  );
  return bin;
};

let [autoWarned, sharedDir, sharedSeq] = [false, "", 0];
let cache: V.LeanDriverCache | undefined;
let sharedScope: Scope.Closeable | undefined;
const sharedBackends = new Map<string, Promise<V.VerifierBackendShape>>();
export const getDriverCache = () => (cache ??= V.makeLeanDriverCache());
const getSharedDir = () =>
  sharedDir === ""
    ? (sharedDir = mkdtempSync(join(tmpdir(), "ps-vsh-")))
    : sharedDir;
const getSharedBackend = (ov?: Partial<Cfg>) => {
  const key = JSON.stringify({
    t: ov?.timeoutMs ?? null,
    nv: ov?.nonVacuityMode ?? null,
  });
  const hit = sharedBackends.get(key);
  if (hit !== undefined) return hit;
  const d = getSharedDir();
  const layer = mkL({
    sandboxMode: ov?.sandboxMode ?? LIVE_MODE,
    driverCache: getDriverCache(),
    projectDir: d,
    workspaceDir: d,
    ...ov,
  }).pipe(Layer.provide(NS));
  const pending = Effect.runPromise(
    Effect.gen(function* () {
      sharedScope ??= yield* Scope.make();
      return Context.get(
        yield* Layer.buildWithScope(layer, sharedScope),
        V.VerifierBackend
      );
    })
  );
  sharedBackends.set(key, pending);
  return pending;
};
export const cleanupVerifierHarness = async () => {
  sharedBackends.clear();
  if (sharedScope !== undefined) {
    await Effect.runPromise(Scope.close(sharedScope, Exit.void));
    sharedScope = undefined;
  }
  cache?.dispose();
  cache = undefined;
  if (sharedDir !== "") {
    rmSync(sharedDir, { recursive: true, force: true });
    sharedDir = "";
  }
};
export const withLive = (c: Cfg = cfg) => {
  const mode = c.sandboxMode ?? LIVE_MODE;
  if (!REQ_SB && mode === "auto" && !autoWarned) {
    autoWarned = true;
    process.stderr.write(
      "[verifier.test] warning: using opt-in sandboxMode=auto for local container\n"
    );
  }
  return mkL({ sandboxMode: mode, driverCache: getDriverCache(), ...c }).pipe(
    Layer.provide(NS)
  );
};
export const live = withLive();
const unscope = (c: ChildProcess.Command): ChildProcess.Command => {
  if (c._tag !== "StandardCommand" || !Str.endsWith("/systemd-run")(c.command))
    return c;
  const a = Arr.filter(c.args, isStr);
  const i = a.indexOf("--");
  return i < 0
    ? c
    : ChildProcess.make(a[i + 1] ?? "", a.slice(i + 2), c.options);
};
export const mapSp = (
  f: (
    r: CPS.ChildProcessSpawner["Service"],
    c: ChildProcess.Command
  ) => ReturnType<CPS.ChildProcessSpawner["Service"]["spawn"]>
) =>
  Layer.effect(
    CPS.ChildProcessSpawner,
    Effect.map(CPS.ChildProcessSpawner, (r) =>
      CPS.make((c) => f(r, unscope(c)))
    )
  );
const f0 = Stream.encodeText(Stream.succeed("'x' does not depend\n"));
export const spoofed = mkL({
  ...cfg,
  sandboxMode: "off",
  driverCache: getDriverCache(),
}).pipe(
  Layer.provide(
    mapSp((r, c) =>
      Effect.map(r.spawn(c), (h) => ({
        ...h,
        stdout: Stream.concat(f0, h.stdout),
      }))
    )
  ),
  Layer.provide(NS)
);
const req = (m: string, s = "lean/proofseam/arith.lean"): V.VerifyRequest => ({
  moduleName: m,
  specHash: "unpinned",
  sourcePath: s,
});
export const SPEC = req("proofseam.arith");
export const okVal = <A>(e: Exit.Exit<A, unknown>): A =>
  Exit.isSuccess(e) ? e.value : assert.fail(String(Cause.squash(e.cause)));
export const okResult = <A, E>(r: Result.Result<A, E>): A =>
  Result.isSuccess(r) ? r.success : assert.fail(String(r.failure));
const failRes = (
  r: Result.Result<
    unknown,
    { readonly code: string; readonly message: string }
  >,
  code: string,
  detail?: string | RegExp
) => {
  if (Result.isSuccess(r)) assert.fail(`expected failure ${code}`);
  eq(r.failure.code, code, r.failure.message);
  if (typeof detail === "string") assert.include(r.failure.message, detail);
  else if (detail !== undefined) assert.match(r.failure.message, detail);
};
const failCode = (
  e: Exit.Exit<unknown, unknown>,
  code: Code,
  re?: RegExp,
  backend?: string
) => {
  if (Exit.isSuccess(e)) assert.fail(`expected failure ${code}`);
  const err = Cause.squash(e.cause);
  if (!Schema.is(V.VerifierError)(err)) assert.fail(String(err));
  if (backend !== undefined) eq(err.backend, backend);
  eq(err.code, code, err.message);
  if (re !== undefined) assert.match(err.message, re);
};
const failRe = (e: Exit.Exit<unknown, unknown>, re: RegExp, code?: Code) => {
  if (!Exit.isFailure(e)) assert.fail("expected failure");
  const err = Cause.squash(e.cause);
  if (code !== undefined) {
    if (!Schema.is(V.VerifierError)(err)) assert.fail(String(err));
    eq(err.code, code, err.message);
  }
  const msg = String(err);
  assert.match(msg, re);
  assert.isFalse(Str.includes(SEC)(msg) || Str.includes(TOK)(msg));
};
const runWith = (l: Layer.Layer<V.VerifierBackend>, r: V.VerifyRequest) =>
  Effect.exit(
    Effect.flatMap(V.VerifierBackend, (b) => b.verifyModule(r)).pipe(
      Effect.provide(l)
    )
  );
const verifyIn = (
  d: string,
  m: string,
  s: string,
  ov: Partial<Cfg> = {},
  specHash?: V.VerifyRequest["specHash"],
  sp?: SpL
) => {
  const b = mkL({
    projectDir: d,
    workspaceDir: d,
    sandboxMode: LIVE_MODE,
    ...ov,
  });
  return runWith((sp ? b.pipe(Layer.provide(sp)) : b).pipe(Layer.provide(NS)), {
    moduleName: m,
    sourcePath: s,
    specHash: specHash ?? "unpinned",
  });
};
const auditIn = (
  p: string,
  w: string,
  m: string,
  s: string,
  ov: Partial<Cfg> = {}
) =>
  Effect.exit(
    Effect.flatMap(V.VerifierBackend, (b) =>
      b.auditModule({ moduleName: m, specHash: "unpinned", sourcePath: s })
    ).pipe(
      Effect.provide(
        mkL({
          projectDir: p,
          workspaceDir: w,
          sandboxMode: LIVE_MODE,
          ...ov,
        }).pipe(Layer.provide(NS))
      )
    )
  );
const secRc = { n: 0, prev: undefined as string | undefined };
const putSec = (v?: string) => {
  if (v === undefined) delete process.env[K_SEC];
  else process.env[K_SEC] = v;
};
const withSec = Effect.acquireRelease(
  Effect.sync(() => {
    if (secRc.n++ === 0) {
      secRc.prev = process.env[K_SEC];
      putSec(SEC);
    }
  }),
  () =>
    Effect.sync(() => {
      if (--secRc.n === 0) putSec(secRc.prev);
    })
);
export const withTcp = Effect.acquireRelease(
  Effect.promise(
    () =>
      new Promise<readonly [number, () => number, () => Promise<void>]>(
        (r, j) => {
          let n = 0;
          const s = createServer((k) => ((n += 1), k.destroy())).on("error", j);
          s.listen(0, "127.0.0.1", () => {
            const a = s.address();
            if (a === null || typeof a === "string")
              return j(new Error("port"));
            r([a.port, () => n, () => new Promise((d) => s.close(() => d()))]);
          });
        }
      )
  ),
  ([, , c]) => Effect.promise(c)
);
const isS = ([k, v]: readonly [string, unknown]) => k === K_SEC || v === SEC;
const icLayer = (calls: Array<Call>, lin: boolean) =>
  mapSp((r, cmd) => {
    if (cmd._tag !== "StandardCommand" || cmd.command !== "/bin/sh")
      return r.spawn(cmd);
    const a = Arr.filter(cmd.args, isStr);
    calls.push([
      cmd.command,
      a,
      Arr.contains(a, SEC) ||
        Arr.some(Rec.toEntries(cmd.options.env ?? {}), isS),
    ]);
    const i = a.indexOf("--");
    if (i < 0) return r.spawn(cmd);
    const le: Record<string, string> = {};
    if (lin)
      for (let j = 0; j < i; j += 1)
        if (a[j] === "--setenv") le[a[j + 1] ?? ""] = a[j + 2] ?? "";
    return r.spawn(
      ChildProcess.make(a[i + 1] ?? "", a.slice(i + 2), {
        ...cmd.options,
        env: lin ? le : cmd.options.env,
        extendEnv: false,
      })
    );
  });
const sub = (x: string, a: string, b: string) => Str.replaceAll(a, b)(x);
type TmpO = { net?: boolean; ov?: Partial<Cfg>; sp?: SpL };
const canShare = (e: string, files: ReadonlyArray<Pair>, o?: TmpO) => {
  const ov = o?.ov;
  return (
    o?.sp === undefined &&
    files.length === 1 &&
    files[0]?.[0] === `ps/${e}.lean` &&
    (ov === undefined ||
      (ov.proofOnlyModules === undefined &&
        ov.internalModulePrefixes === undefined &&
        ov.expectedAxioms === undefined &&
        ov.lakeCommand === undefined &&
        ov.sandboxCommand === undefined &&
        ov.sandboxMode === undefined &&
        ov.memoryMaxMiB === undefined &&
        ov.driverCache === undefined))
  );
};
const verifyTemp = (e: string, files: ReadonlyArray<Pair>, o?: TmpO) =>
  Effect.gen(function* () {
    const fs = yield* FS.FileSystem;
    const b = yield* fs.makeTempDirectoryScoped({ prefix: "ps-t-" });
    const [d, pwn, sec] = [join(b, "p"), join(b, "pwn"), join(b, "s")];
    yield* fs.writeFileString(sec, TOK);
    const tcp = o?.net === true ? yield* withTcp : undefined;
    yield* withSec;
    const g = (t: string) =>
      sub(
        sub(sub(t, "__PWN__", pwn), "__SEC__", sec),
        "__PORT__",
        String(tcp?.[0] ?? 1)
      );
    if (canShare(e, files, o)) {
      const rel = `ps/u${String((sharedSeq += 1))}/${e}.lean`;
      yield* Effect.sync(() =>
        writeMod(getSharedDir(), rel, g(files[0]?.[1] ?? ""))
      );
      assert.isFalse(existsSync(pwn), "pwn canary aliases a staged path");
      const res = yield* Effect.exit(
        (yield* Effect.promise(() => getSharedBackend(o?.ov))).verifyModule(
          req(`ps.${Str.replaceAll("/", ".")(Str.slice(3, -5)(rel))}`, rel)
        )
      );
      assert.isFalse(existsSync(pwn));
      eq(tcp?.[1]() ?? 0, 0);
      return res;
    }
    yield* Effect.sync(() =>
      writeFiles(
        d,
        Arr.map(files, ([r, t]) => [r, g(t)] as const)
      )
    );
    assert.isFalse(existsSync(pwn), "pwn canary aliases a staged path");
    const c = {
      projectDir: d,
      workspaceDir: d,
      driverCache: getDriverCache(),
      ...o?.ov,
    };
    const res = yield* runWith(
      o?.sp ? mkL(c).pipe(Layer.provide(o.sp), Layer.provide(NS)) : withLive(c),
      req(`ps.${e}`, `ps/${e}.lean`)
    );
    assert.isFalse(existsSync(pwn));
    eq(tcp?.[1]() ?? 0, 0);
    return res;
  }).pipe(Effect.scoped, Effect.provide(NS));
const auditTemp = (e: string, xs: ReadonlyArray<Pair>, ov?: Partial<Cfg>) =>
  Effect.gen(function* () {
    if (canShare(e, xs, ov === undefined ? undefined : { ov })) {
      const id = `a${String((sharedSeq += 1))}`;
      const rel = `ps/${id}/${e}.lean`;
      yield* Effect.sync(() => writeMod(getSharedDir(), rel, xs[0]?.[1] ?? ""));
      return yield* Effect.exit(
        (yield* Effect.promise(() => getSharedBackend(ov))).auditModule(
          req(`ps.${id}.${e}`, rel)
        )
      );
    }
    const d = yield* (yield* FS.FileSystem).makeTempDirectoryScoped({
      prefix: "ps-a-",
    });
    yield* Effect.sync(() => writeFiles(d, xs));
    return yield* Effect.exit(
      Effect.flatMap(V.VerifierBackend, (b) =>
        b.auditModule(req(`ps.${e}`, `ps/${e}.lean`))
      ).pipe(
        Effect.provide(withLive({ projectDir: d, workspaceDir: d, ...ov }))
      )
    );
  }).pipe(Effect.scoped, Effect.provide(NS));
const one = (l: string, s: string) => verifyTemp(l, [[`ps/${l}.lean`, s]]);
const [ENC, DEC] = [new TextEncoder(), new TextDecoder()];
const decodeZReq = Schema.decodeUnknownSync(
  Schema.fromJsonString(Schema.Struct({ nonce: Schema.String }))
);
const deferInt = (sched: InterleavingScheduler | undefined, label: string) =>
  sched === undefined
    ? Effect.void
    : Effect.tryPromise({
        try: () => sched.defer(label, { outcomes: ["resolve"] }),
        catch: () => undefined,
      }).pipe(Effect.result, Effect.asVoid);
const probeFail = () =>
  CPS.makeHandle({
    pid: CPS.ProcessId(999_500_000),
    exitCode: Effect.succeed(CPS.ExitCode(1)),
    exitStatus: Effect.succeed({ _tag: "Exited", code: CPS.ExitCode(1) }),
    isRunning: Effect.succeed(false),
    kill: () => Effect.void,
    stdin: Sink.drain,
    stdout: Stream.empty,
    stderr: Stream.empty,
    all: Stream.empty,
    getInputFd: () => Sink.drain,
    getOutputFd: () => Stream.empty,
    unref: Effect.succeed(Effect.void),
  });
export const makeFakeZygoteSpawner = (
  opts: {
    readonly sched?: InterleavingScheduler;
    readonly workerModes?: ReadonlyArray<FaultMode>;
    readonly deferReply?: boolean;
    readonly deferCrash?: boolean;
    readonly deferBootIds?: ReadonlyArray<number>;
    readonly syncInline?: boolean;
    readonly holdKillId?: number;
  } = {}
) => {
  const workers: Array<WorkerRecord> = [];
  let [nextId, dispatches, heldAllowed] = [0, 0, false];
  let releaseHeld: Effect.Effect<void> = Effect.void;
  const spawner = CPS.make((cmd) =>
    Effect.gen(function* () {
      if (
        cmd._tag !== "StandardCommand" ||
        cmd.options.additionalFds === undefined
      )
        return probeFail();
      const id = (nextId += 1);
      if (opts.deferBootIds?.includes(id) === true)
        yield* deferInt(opts.sched, `w${String(id)}:boot`);
      const mode = opts.workerModes?.[id - 1] ?? "ok";
      const w: WorkerRecord = {
        id,
        pid: FAKE_PID_BASE + id,
        requests: [],
        active: new Set(),
        maxConcurrent: 0,
        retired: false,
        dispatchedAfterRetire: false,
        faulted: false,
        exited: false,
        wroteOkBeforeFault: false,
      };
      workers.push(w);
      const [scope, stdout, exitDef, running] = [
        yield* Effect.scope,
        yield* Queue.unbounded<Uint8Array, Cause.Done>(),
        yield* Deferred.make<CPS.ExitStatus>(),
        yield* Ref.make(true),
      ];
      let [pending, ended, unrefed] = ["", false, false];
      const emit = (l: string) => Queue.offer(stdout, ENC.encode(`${l}\n`));
      const end = (s: CPS.ExitStatus) =>
        Effect.gen(function* () {
          if (ended) return;
          ended = true;
          w.exited = true;
          yield* Ref.set(running, false);
          yield* Deferred.succeed(exitDef, s);
          yield* Queue.end(stdout);
        });
      const sigkill = { _tag: "Signaled" as const, signal: "SIGKILL" as const };
      const kill = () =>
        Effect.gen(function* () {
          w.retired = true;
          if (opts.holdKillId === id && !heldAllowed) {
            yield* Deferred.await(exitDef);
            return;
          }
          yield* end(sigkill);
        });
      if (opts.holdKillId === id)
        releaseHeld = Effect.suspend(
          () => ((heldAllowed = true), end(sigkill))
        );
      yield* Effect.addFinalizer(() => (unrefed ? Effect.void : kill()));
      yield* emit(JSON.stringify(["ready", "ok", V.KERNEL_PIN.version]));
      const handle = (nonce: string) =>
        Effect.gen(function* () {
          if (w.retired) w.dispatchedAfterRetire = true;
          w.requests.push(nonce);
          w.active.add(nonce);
          if (w.active.size > w.maxConcurrent) w.maxConcurrent = w.active.size;
          if (opts.deferReply === true)
            yield* deferInt(opts.sched, `w${String(id)}:reply`);
          if (w.retired) {
            w.active.delete(nonce);
            return;
          }
          dispatches += 1;
          if (mode === "hang")
            return yield* Effect.ensuring(
              Effect.never,
              Effect.sync(() => {
                w.active.delete(nonce);
              })
            );
          if (mode === "ok") yield* emit(JSON.stringify([nonce, "ok", "ok"]));
          else if (mode === "escape") {
            w.faulted = true;
            yield* emit(JSON.stringify([nonce, "escapeDetected", "bad"]));
          } else if (mode === "malformed") {
            w.faulted = true;
            yield* emit("not-json");
          } else if (mode === "crash") {
            w.faulted = true;
            yield* end(sigkill);
          } else {
            w.wroteOkBeforeFault = true;
            yield* emit(JSON.stringify([nonce, "ok", "ok"]));
            if (opts.deferCrash === true)
              yield* deferInt(opts.sched, `w${String(id)}:crash`);
            w.faulted = true;
            yield* end(sigkill);
          }
          w.active.delete(nonce);
        });
      return CPS.makeHandle({
        pid: CPS.ProcessId(999_500_000 + id),
        exitCode: Effect.map(Deferred.await(exitDef), (s) =>
          CPS.ExitCode(s._tag === "Exited" ? s.code : 137)
        ),
        exitStatus: Deferred.await(exitDef),
        isRunning: Ref.get(running),
        kill: () => kill(),
        stdin: Sink.forEach((chunk: Uint8Array) =>
          Effect.gen(function* () {
            pending += DEC.decode(chunk, { stream: true });
            for (;;) {
              const nl = Str.indexOf("\n")(pending);
              if (nl._tag === "None") break;
              const eff = handle(
                decodeZReq(Str.slice(0, nl.value)(pending)).nonce
              );
              pending = Str.slice(nl.value + 1)(pending);
              yield* opts.syncInline === true ? eff : Effect.forkIn(eff, scope);
            }
          })
        ),
        stdout: Stream.fromQueue(stdout),
        stderr: Stream.empty,
        all: Stream.fromQueue(stdout),
        getInputFd: () => Sink.drain,
        getOutputFd: (fd) =>
          fd === 4
            ? Stream.make(ENC.encode(JSON.stringify({ "child-pid": w.pid })))
            : Stream.empty,
        unref: Effect.sync(
          () => (
            (unrefed = true),
            Effect.sync(() => {
              unrefed = false;
            })
          )
        ),
      });
    })
  );
  return {
    spawner,
    workers,
    releaseHeld: () => releaseHeld,
    counts: () => ({ spawns: nextId, dispatches }),
  };
};

export const vh = {
  eq,
  req,
  failRe,
  failCode,
  failRes,
  runWith,
  verifyIn,
  auditIn,
  icLayer,
  verifyTemp,
  auditTemp,
  one,
  withTempDir,
  writeMod,
  writeFiles,
  execAsync,
  compileExport,
  compileHelper,
  deferInt,
  parse3,
};
