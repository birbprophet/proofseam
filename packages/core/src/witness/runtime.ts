import { Buffer } from "node:buffer";
import { createHash, randomBytes } from "node:crypto";
import * as fs from "node:fs";
import { homedir } from "node:os";
import * as p from "node:path";
import { fileURLToPath } from "node:url";

import * as NodeServices from "@effect/platform-node/NodeServices";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as Clock from "effect/Clock";
import * as Context from "effect/Context";
import * as Def from "effect/Deferred";
import * as Duration from "effect/Duration";
import * as E from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Order from "effect/Order";
import { ChildProcess } from "effect/process";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Sem from "effect/Semaphore";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";
import * as Struct from "effect/Struct";

import {
  capKilled,
  capMessage,
  guardCommand,
  type MemGuard,
  nodeProbeHost,
  probeMemGuard,
  spawnOk,
  watchTree,
} from "../mem.ts";
import { MIN_ENV, sandboxEnvironment } from "../sandbox-env.ts";
import {
  bindAround,
  isBelow,
  pinnedIdentity,
  readPinnedExec,
  refuseExec,
  resolveStagedExec,
  stageArgs,
  type StagedExec,
  type StagedExecError,
  stageInput,
} from "../staged-exec.ts";
import { decodeStrictUtf8 } from "../strict-utf8.ts";
import {
  type Call,
  dedupeP,
  type Env,
  err,
  escRe,
  ex,
  inPath,
  isD,
  isRec,
  j,
  type LakeInfo,
  LakeMan,
  type LakeOwn,
  LakeToml,
  leanReqs,
  leanThreadArgs,
  lk,
  type Opt,
  parseLakeToml,
  pK,
  type PkgOwn,
  rd,
  rm,
  rp,
  rpl,
  type SArr,
  type SbX,
  sync,
  sysBad,
  WITNESS_MEMORY_MAX_MIB,
  WitnessError,
  words,
  wr,
} from "./core.ts";

const DRIVER = fileURLToPath(new URL("./driver.lean", import.meta.url));
interface EmbeddedFile extends Blob {
  readonly name?: string;
}
declare const Bun:
  | {
      readonly embeddedFiles?: ReadonlyArray<EmbeddedFile>;
    }
  | undefined;
const embeddedDriver = (): EmbeddedFile | undefined => {
  const files = typeof Bun !== "undefined" ? Bun.embeddedFiles : undefined;
  if (files === undefined) return undefined;
  for (const f of files) {
    if (
      f.name === "driver.lean" ||
      (f.name !== undefined && Str.endsWith("/driver.lean")(f.name))
    )
      return f;
  }
  return undefined;
};
const hasDiskDriver = () => !Str.includes("$bunfs")(DRIVER) && ex(DRIVER);
const readDriver = (): E.Effect<string, WitnessError> => {
  if (hasDiskDriver()) return sync(() => rd(DRIVER));
  const emb = embeddedDriver();
  if (emb !== undefined)
    return E.tryPromise({
      try: async () =>
        decodeStrictUtf8(new Uint8Array(await emb.arrayBuffer())),
      catch: (e) => err(String(e)),
    });
  return sync(() => rd(DRIVER));
};
const TC_RE = /^leanprover\/lean4:v\d+\.\d+\.\d+(?:-rc\d+)?$/;

const byDescLen = Order.mapInput(Order.Number, (x: string) => -x.length);

export const mkEnv = ({
  src,
  root,
}: {
  readonly src: NodeJS.ProcessEnv;
  readonly root?: string | undefined;
}) => {
  const [home, tf] = [homedir(), root ? j(root, "lean-toolchain") : ""];
  const eh = src.ELAN_HOME ?? j(home, ".elan");
  const dft = src.ELAN_TOOLCHAIN ?? "leanprover/lean4:v4.36.0";
  const tc = tf && ex(tf) ? Str.trim(rd(tf)) : dft;
  if (!TC_RE.test(tc)) throw new Error(`Untrusted toolchain: ${tc}`);
  const dir = rpl(/:/g, "---")(rpl(/\//g, "--")(tc));
  const sr = rp(j(eh, "toolchains", dir));
  const bD = j(sr, "bin");
  if (!ex(j(bD, "lean"))) throw new Error(`Missing toolchain: ${tc}`);
  for (const n of ["lean", "lake"]) resolveStagedExec(j(bD, n));
  const e1 = { PATH: `${bD}:/usr/bin:/bin`, HOME: home, ELAN_HOME: eh };
  const env = { ...e1, ELAN_TOOLCHAIN: tc, LEAN_SYSROOT: sr };
  const b0 = j(home, ".cache/proofseam-witness");
  for (const d of [b0, `${b0}-run`]) fs.mkdirSync(d, { recursive: true });
  const [bC, rC, q] = [rp(b0), rp(`${b0}-run`), (n: string) => j(bD, n)];
  return {
    env,
    tc,
    sr,
    bC,
    rC,
    q,
    tmp: src.TMPDIR ?? "/tmp",
    vitest:
      src.VITEST !== undefined &&
      src.VITEST !== "" &&
      src.VITEST !== "false" &&
      src.VITEST !== "0",
  };
};

export type Rt = ReturnType<typeof mkEnv> & {
  readonly sem: Sem.Semaphore;
  readonly jobs: number;
  readonly mem: MemGuard;
};

export type Ctx = readonly [
  Rt,
  string,
  string | undefined,
  number | undefined,
  LakeInfo,
];

export const memGuardOnce = E.runSync(
  E.cached(
    E.scoped(
      E.gen(function* () {
        const services = yield* Layer.build(NodeServices.layer);
        const s = Context.get(services, CPS.ChildProcessSpawner);
        const host = nodeProbeHost(process.env);
        const maxMiB = WITNESS_MEMORY_MAX_MIB;
        return yield* probeMemGuard({ run: spawnOk(s), host, maxMiB });
      })
    )
  )
);

const cleanDetail = (raw: string, redact: SArr) => {
  let text = rpl(/\r\n?/g, "\n")(raw);
  text = rpl(/PSW(?:_LP)?:[0-9a-f]+:[^\n]*/g, "<redacted>")(text);
  const dirs = A.sort(byDescLen)(
    A.dedupe(
      A.filter(
        A.flatMap(redact, (x) => (x ? [x, rp(x)] : [])),
        Boolean
      )
    )
  );
  for (const dir of dirs) {
    text = rpl(new RegExp(escRe(`${dir}${p.sep}`), "g"), "")(text);
    text = rpl(new RegExp(escRe(dir), "g"), "<stage>")(text);
  }
  return Str.slice(-1e3)(Str.trim(text));
};

type ExecErr = {
  readonly killed?: boolean | undefined;
  readonly signal?: string | null | undefined;
  readonly code?: string | number | null | undefined;
};

const formatExecError = (
  phase: string,
  timeoutMs: number,
  e: ExecErr,
  out: string,
  se: string,
  redact: SArr
) => {
  const maxBuf = e.code === "ERR_CHILD_PROCESS_STDIO_MAXBUFFER";
  const timedOut = Boolean(e.killed && !maxBuf);
  const sig = e.signal ?? "";
  let code = "";
  if (typeof e.code === "number") code = `exit ${String(e.code)}`;
  else if (typeof e.code === "string") code = e.code;
  const meta = [] as Array<string>;
  if (timedOut) {
    meta.push(`timed out after ${String(timeoutMs)}ms`);
    if (sig) meta.push(`signal ${sig}`);
  } else {
    if (code) meta.push(code);
    if (sig) meta.push(`signal ${sig}`);
  }
  const tag = meta.length > 0 ? `${phase}, ${A.join(meta, ", ")}` : phase;
  const [tSe, tOut] = [Str.trim(se), Str.trim(out)];
  const raw = tSe !== "" && tOut !== "" ? `${tSe}\n${tOut}` : tSe || tOut;
  const detail =
    cleanDetail(raw, redact) ||
    (maxBuf ? "stdout/stderr maxBuffer exceeded" : "");
  return detail !== ""
    ? `Lean failed (${tag}): ${detail}`
    : `Lean failed (${tag})`;
};

const MAX_BUFFER = 128_000_000;
const EXEC_FD = 3;
const DRIVER_FD = 4;
interface Inputs {
  readonly executable: Uint8Array;
  readonly driver?: Uint8Array | undefined;
}
const exec = (
  [cmd0, args0]: Call,
  o: Opt,
  phase: string,
  si?: string,
  redact: SArr = [],
  staged?: Inputs
): E.Effect<string, WitnessError> =>
  E.scoped(
    E.gen(function* () {
      const services = yield* Layer.build(NodeServices.layer);
      const spawner = Context.get(services, CPS.ChildProcessSpawner);
      const stdin =
        si !== undefined ? Stream.encodeText(Stream.succeed(si)) : "ignore";
      const call = { cmd: cmd0, args: args0, env: o.env };
      const [cmd, args, env] = o.mem
        ? guardCommand({ guard: o.mem, ...call })
        : [cmd0, args0, o.env];
      const handle = yield* spawner.spawn(
        ChildProcess.make(cmd, [...args], {
          cwd: o.cwd,
          env,
          extendEnv: false,
          stdin,
          forceKillAfter: "1 second",
          ...(staged === undefined
            ? {}
            : {
                additionalFds: {
                  [`fd${EXEC_FD}`]: stageInput(staged.executable),
                  ...(staged.driver === undefined
                    ? {}
                    : {
                        [`fd${DRIVER_FD}`]: stageInput(staged.driver),
                      }),
                },
              }),
        })
      );
      const read = (st: typeof handle.stdout) =>
        E.suspend(() => {
          const chunks: Array<Uint8Array> = [];
          let total = 0;
          return Stream.runForEach(st, (chunk) => {
            total += chunk.byteLength;
            if (total > MAX_BUFFER)
              return E.fail(
                err(
                  formatExecError(
                    phase,
                    o.timeout,
                    { code: "ERR_CHILD_PROCESS_STDIO_MAXBUFFER" },
                    "",
                    "",
                    redact
                  )
                )
              );
            chunks.push(chunk);
            return E.void;
          }).pipe(
            E.flatMap(() =>
              E.try({
                try: () => decodeStrictUtf8(Buffer.concat(chunks)),
                catch: () => err(`Invalid UTF-8 in ${phase} output`),
              })
            )
          );
        });
      const work = E.all(
        [read(handle.stdout), read(handle.stderr), handle.exitStatus],
        { concurrency: "unbounded" }
      );
      const mem = o.mem;
      const [out, se, status] = yield* mem?.kind === "watchdog"
        ? E.raceFirst(
            work,
            watchTree({
              spawner,
              platform: process.platform,
              pid: Number(handle.pid),
              maxMiB: mem.maxMiB,
            }).pipe(
              E.mapError((m) =>
                err(
                  formatExecError(phase, o.timeout, {}, "", m.message, redact)
                )
              )
            )
          )
        : work;
      if (status._tag === "Exited" && Number(status.code) === 0) return out;
      const capSe =
        mem !== undefined && capKilled({ guard: mem, status })
          ? capMessage({ maxMiB: mem.maxMiB, detail: "systemd SIGKILL" })
          : se;
      const execErr: ExecErr =
        status._tag === "Exited"
          ? { code: Number(status.code) }
          : { signal: status.signal };
      return yield* err(
        formatExecError(phase, o.timeout, execErr, out, capSe, redact)
      );
    })
  ).pipe(
    E.timeout(Duration.millis(o.timeout)),
    E.mapError((e) => {
      if (S.is(WitnessError)(e)) return e;
      if (Cause.isTimeoutError(e))
        return err(
          formatExecError(phase, o.timeout, { killed: true }, "", "", redact)
        );
      return err(formatExecError(phase, o.timeout, {}, "", String(e), redact));
    }),
    Sem.withPermit(o.sem)
  );

const MAC_ANC = words(
  `/ /dev /usr /System /Library /private\n  /private/var /private/var/db /private/etc`
);
const MAC_BASE = `(version 1) (deny default) (deny network*) (deny process-info*)\n(allow process-info* (target self)) (allow process-fork) (allow signal (target self))\n(allow sysctl-read (sysctl-name-prefix "hw.") (sysctl-name-prefix "machdep.")\n  (sysctl-name-prefix "kern.os") (sysctl-name "kern.hostname") (sysctl-name "kern.maxproc")\n  (sysctl-name "kern.ngroups") (sysctl-name "kern.usrstack") (sysctl-name "kern.usrstack64")\n  (sysctl-name "kern.secure_kernel") (sysctl-name "vm.pagesize"))\n(allow file-write-data (literal "/dev/null") (literal "/dev/dtracehelper"))`;
const BW_FLAGS = words(
  `--unshare-all --unshare-user --disable-userns\n  --cap-drop ALL --die-with-parent --new-session --proc /proc\n  --dev /dev --tmpfs /tmp --ro-bind /usr /usr`
);
const BW_RO = words(
  `/lib /lib64 /bin /sbin /etc/ld.so.cache /etc/ld.so.conf\n  /etc/ld.so.conf.d /etc/localtime /etc/alternatives /sys/devices/system/cpu`
);

export const bindReadable = (i: {
  readonly roots: SArr;
  readonly command: string;
}) =>
  A.flatMap(i.roots, (root) =>
    bindAround({
      root,
      target: root,
      command: i.command,
      bind: () => "--ro-bind",
    })
  );
const searchDirs = (env: Env) =>
  A.filter(Str.split(p.delimiter)(env["LEAN_PATH"] ?? ""), (x) => x !== "");
const gitMasks = (roots: SArr, sysroot: string, search: SArr) => {
  for (const entry of search) {
    const check = Result.try(() => fs.readdirSync(entry));
    if (Result.isFailure(check)) {
      const cause = check.failure;
      if (
        isRec(cause) &&
        (cause["code"] === "EACCES" || cause["code"] === "EPERM")
      )
        throw cause instanceof Error
          ? cause
          : new Error("Unlistable directory", { cause });
    }
  }
  const pending = A.filter(roots, isD);
  const masks: Array<string> = [];
  while (pending.length > 0) {
    const dir = pending.pop();
    if (dir === undefined) break;
    const entries = Result.try(() =>
      fs.readdirSync(dir, { withFileTypes: true })
    );
    if (Result.isFailure(entries)) {
      const cause = entries.failure;
      if (
        !isRec(cause) ||
        (cause["code"] !== "EACCES" && cause["code"] !== "EPERM") ||
        A.some(search, (entry) => inPath({ root: dir, x: entry }))
      )
        throw cause;
      masks.push("--tmpfs", dir, "--remount-ro", dir);
      continue;
    }
    for (const entry of entries.success) {
      const file = j(dir, entry.name);
      if (entry.name === ".git") {
        if (entry.isDirectory())
          masks.push("--tmpfs", file, "--remount-ro", file);
        else if (entry.isFile()) masks.push("--ro-bind", "/dev/null", file);
        else throw new Error("Unsupported Git metadata entry");
      } else if (dir !== sysroot && entry.isDirectory()) pending.push(file);
    }
  }
  return masks;
};

const witnessEnv = (env: Env, stage: string): Env => {
  const out: Env = { HOME: stage, TMPDIR: stage };
  for (const key of words(
    "PATH ELAN_HOME ELAN_TOOLCHAIN LEAN_SYSROOT LEAN_PATH"
  )) {
    const value = env[key];
    if (value !== undefined) out[key] = value;
  }
  return out;
};

const q = (x: string) => rpl(/"/g, '\\"')(rpl(/\\/g, "\\\\")(x));
const quotePath = (file: string) => `"${q(file)}"`;
export const macExecutables = (paths: SArr) =>
  A.join(
    A.map(paths, (file) => `(literal ${quotePath(file)})`),
    " "
  );

interface SbCall {
  readonly call: Call;
  readonly env: Env;
  readonly stage: string;
  readonly staged?: Inputs;
}
export const buildSb = ({
  exe,
  args,
  st,
  rt,
  env,
  driver,
  r,
  ro,
  platform = process.platform,
  sandboxBin,
}: {
  readonly exe: StagedExec;
  readonly args: SArr;
  readonly st: string;
  readonly rt: Rt;
  readonly env: Env;
  readonly driver?: StagedExec | undefined;
  readonly r?: string | undefined;
  readonly ro?: SArr | undefined;
  readonly platform?: NodeJS.Platform | undefined;
  readonly sandboxBin?: string | undefined;
}): SbCall | null => {
  const [cmd, rSt, rR] = [exe.path, rp(st), r ? rp(r) : ""];
  const innerEnv = witnessEnv(env, rSt);
  const rd0 = [rt.sr, rSt, ...A.flatMap(ro ?? [], (x) => [x, rp(x)])];
  const rdR = A.dedupe(r && rR ? [...rd0, r, rR] : rd0);
  const macRdR = A.filter(
    A.dedupe([...rdR, rt.bC]),
    (x) => !isBelow({ root: rt.bC, path: x })
  );
  const gs = A.dedupe(
    A.flatMap(macRdR, (x) => {
      const g = j(x, ".git");
      return [g, rp(g)];
    })
  );
  const macBin = sandboxBin ?? "/usr/bin/sandbox-exec";
  if (platform === "darwin" && (sandboxBin !== undefined || ex(macBin))) {
    const fm = (k: string) => (x: string) => `(${k} "${q(x)}")`;
    const sb = (xs: readonly string[], k = "subpath") =>
      A.join(A.map(xs, fm(k)), " ");
    const anc = new Set(MAC_ANC);
    for (const x of A.filter(macRdR, p.isAbsolute))
      for (let d = p.dirname(x); d !== "/"; d = p.dirname(d)) anc.add(d);
    const pf = `${MAC_BASE}
(allow file-read-metadata ${sb([...anc], "literal")})
(allow process-exec ${macExecutables(driver ? [cmd, driver.path] : [cmd])})
(allow file-read* (literal "/") (literal "/dev/null") (literal "/dev/urandom")
  (literal "/dev/random") (literal "/dev/zero") (literal "/dev/dtracehelper") (subpath "/usr/lib")
  (subpath "/usr/share") (subpath "/System/Library") (subpath "/System/Cryptexes")
  (subpath "/Library/Apple") (subpath "/private/var/db/dyld")
  (subpath "/private/etc/localtime") ${sb(macRdR)})
${gs.length > 0 ? `(deny file-read* ${sb(gs)} ${sb(gs, "literal")})` : ""}
(deny file-read* (regex #"/[.]git(/|$)"))
(allow file-write* (subpath "${q(rSt)}"))
(deny file-map-executable (subpath "${q(rSt)}"))`;
    const a = ["-p", pf, "--", cmd, ...args];
    return { call: [macBin, a], env: innerEnv, stage: rSt };
  }
  const bwrapBin = sandboxBin ?? "/usr/bin/bwrap";
  if (platform === "linux" && (sandboxBin !== undefined || ex(bwrapBin))) {
    const bwR = A.flatMap(BW_RO, (x) => ["--ro-bind-try", x, x]);
    const bwRo0 = dedupeP(A.filter(A.map(rdR, rp), ex));
    const bwRo = A.filter(
      bwRo0,
      (x) => !A.some(bwRo0, (anc) => anc !== x && inPath({ root: anc, x }))
    );
    const m = bindReadable({ roots: bwRo, command: cmd });
    const gm = gitMasks(bwRo, rt.sr, searchDirs(innerEnv));
    const data =
      driver === undefined
        ? []
        : ["--perms", "0555", "--ro-bind-data", String(DRIVER_FD), driver.path];
    const inner = sandboxEnvironment({
      env: innerEnv,
      validate: (_, value) => {
        if (/[\0\r\n]/u.test(value))
          throw new Error("Invalid environment value");
      },
    });
    const tl = [
      "--bind",
      rSt,
      rSt,
      ...gm,
      ...data,
      "--chdir",
      rR || rSt,
      ...stageArgs({ fd: EXEC_FD, target: cmd }),
      "--",
      cmd,
      ...args,
    ];
    const a = [...inner, ...BW_FLAGS, ...bwR, ...m, ...tl];
    return {
      call: [bwrapBin, a],
      env: MIN_ENV,
      stage: rSt,
      staged: { executable: exe.bytes, driver: driver?.bytes },
    };
  }
  return null;
};

const isEexist = (e: unknown): boolean =>
  typeof e === "object" && e !== null && "code" in e && e.code === "EEXIST";

const acquireBinLock = (lock: string): E.Effect<boolean, WitnessError> =>
  E.try({
    try: () => {
      const fd = fs.openSync(lock, "wx");
      fs.closeSync(fd);
      return true;
    },
    catch: (e) =>
      isEexist(e) ? ({ _tag: "BinLockBusy" } as const) : err(String(e)),
  }).pipe(E.catchTag("BinLockBusy", () => E.succeed(false)));

const clearStaleLock = (lock: string, now: number): E.Effect<void> =>
  E.sync(() => {
    const st = fs.statSync(lock, { throwIfNoEntry: false });
    if (st !== undefined && now - st.mtimeMs > 300_000) rm(lock);
  });

const pinDriver = (bin: string, fresh: boolean) =>
  E.fromResult(
    Result.flatMap(pinnedIdentity(bin), (known) =>
      !fresh && known !== undefined
        ? Result.succeed(bin)
        : Result.map(resolveStagedExec(bin), () => bin)
    )
  ).pipe(E.mapError((e) => err(e.message)));

const binM = new Map<string, Def.Deferred<string, WitnessError>>();
export const ensureBin = E.fnUntraced(function* (rt: Rt) {
  const src = yield* readDriver();
  const h = createHash("sha256").update(`${rt.sr}\0${src}`);
  const bin = j(rt.bC, `drv-${Str.slice(0, 16)(h.digest("hex"))}`);
  if (ex(bin)) return yield* pinDriver(bin, false);
  const inflight = binM.get(bin);
  if (inflight) return yield* Def.await(inflight);
  const d = Def.makeUnsafe<string, WitnessError>();
  binM.set(bin, d);
  const lock = `${bin}.lock`;
  let locked = false;
  let st = "";
  const build = E.gen(function* () {
    yield* E.whileLoop({
      while: () => !locked && !ex(bin),
      body: () =>
        E.gen(function* () {
          locked = yield* acquireBinLock(lock);
          if (locked || ex(bin)) return;
          const now = yield* Clock.currentTimeMillis;
          yield* clearStaleLock(lock, now);
          yield* E.sleep(Duration.millis(100));
        }),
      step: () => undefined,
    });
    if (ex(bin)) return yield* pinDriver(bin, false);
    st = yield* sync(() => fs.mkdtempSync(j(rt.bC, "b-")));
    const [cf, of] = [j(st, "d.c"), j(st, "d.bin")];
    const o1 = {
      cwd: st,
      env: { ...rt.env, HOME: st },
      timeout: 240_000,
      sem: rt.sem,
    };
    const rF = `-Wl,-rpath,${j(rt.sr, "lib/lean")}`;
    const lc = ["-O0", cf, "-o", of, "-lleanshared", rF];
    const df = j(st, "driver.lean");
    yield* wr({ f: df, c: src });
    const lnA = leanThreadArgs(rt.jobs, [
      `--root=${p.dirname(df)}`,
      "-c",
      cf,
      df,
    ]);
    yield* exec([rt.q("lean"), lnA], o1, "build-driver");
    yield* exec([rt.q("leanc"), lc], o1, "build-driver");
    yield* sync(() => fs.renameSync(of, bin));
    return yield* pinDriver(bin, true);
  }).pipe(
    E.ensuring(
      E.sync(() => {
        binM.delete(bin);
        if (st !== "") rm(st);
        if (locked) rm(lock);
      })
    )
  );
  return yield* Def.into(build, d).pipe(E.andThen(Def.await(d)));
});

type Owner = "other" | "project" | "external";
const lsF = words("build packages config.olean lakefile.olean");
const lkSt = (z: string) => A.some(lsF, (f) => ex(j(z, f)));
const tPkDir = (r: string, l: string, d: string) =>
  inPath({ root: r, x: d }) ||
  (inPath({ root: l, x: d }) && !inPath({ root: l, x: r }) && lkSt(l));
const tPk = (own: LakeOwn) => tPkDir(own.root, own.lake, own.pkgDir);
const extOut = (q: PkgOwn) => inPath({ root: q.root, x: q.out });
const stripGuil = (x: string) => rpl(/^«+/, "")(rpl(/»+$/, "")(x));
const lexIn = (r: string, x: string) => {
  const rel = p.relative(p.resolve(r), p.resolve(x));
  return rel === "" || (!Str.startsWith("..")(rel) && !p.isAbsolute(rel));
};
const pkgPath = (base: string, name: string, sub: string) => {
  if (
    name === "" ||
    Str.includes("/")(name) ||
    Str.includes("\\")(name) ||
    p.isAbsolute(name)
  )
    return;
  const x = p.resolve(base, name, sub);
  return lexIn(base, x) ? x : undefined;
};
const ownerOf = (own: LakeOwn, x: string, tmp = ""): Owner => {
  const len = (b: string) => (inPath({ root: b, x }) ? pK(b).length : -1);
  let ext = tPk(own) && !sysBad({ x: own.pkgDir, tmp }) ? len(own.pkgDir) : -1;
  for (const q of own.pkgs)
    ext = Math.max(ext, len(q.root), extOut(q) ? len(q.out) : -1);
  const prj = Math.max(-1, len(own.root), len(own.out), len(own.lake));
  if (prj >= ext && prj >= 0) return "project";
  return ext >= 0 ? "external" : "other";
};
const validDep = (x: string, tmp: string, own?: LakeOwn) => {
  if (!isD(x) || sysBad({ x, tmp }) || !own) return false;
  if (ownerOf(own, x, tmp) !== ("external" as const)) return false;
  return A.some(
    own.pkgs,
    (q) =>
      inPath({ root: q.root, x }) || (extOut(q) && inPath({ root: q.out, x }))
  );
};

const requireAccessibleLeanPath = (x: string): string => {
  const st = Result.try({
    try: () => fs.statSync(x),
    catch: (e) => e,
  });
  if (Result.isFailure(st))
    throw new Error(`--lean-path entry is missing or inaccessible: ${x}`);
  if (!st.success.isDirectory())
    throw new Error(`--lean-path entry is not a directory: ${x}`);
  const acc = Result.try({
    try: () => {
      fs.accessSync(x, fs.constants.R_OK | fs.constants.X_OK);
    },
    catch: (e) => e,
  });
  if (Result.isFailure(acc))
    throw new Error(`--lean-path entry is not an accessible directory: ${x}`);
  return rp(x);
};

export const lakeMeta = ({
  lr,
  extra,
  tmp = "",
}: {
  readonly lr?: string | undefined;
  readonly extra?: SArr | undefined;
  readonly tmp?: string;
}): LakeInfo => {
  const deps = [] as Array<string>;
  const extra0 = [] as Array<string>;
  const opts = [] as Array<string>;
  const add = (d: string) => isD(d) && deps.push(rp(d));
  let [own, query] = [undefined as LakeOwn | undefined, false];
  if (lr) {
    const outD = (x: string) => j(x, ".lake/build/lib/lean");
    const root = rp(lr);
    const pkgs = [] as Array<PkgOwn>;
    const seen = new Set<string>();
    const addPkg = (x: string, explicit = false) => {
      if (!isD(x)) return false;
      const pr = rp(x);
      const k = pK(pr);
      if (
        seen.has(k) ||
        sysBad({ x: pr, tmp }) ||
        !lk(pr) ||
        inPath({ root: outD(root), x: pr })
      )
        return false;
      if (!explicit && inPath({ root: pr, x: root })) return false;
      seen.add(k);
      pkgs.push({ root: pr, out: rp(outD(pr)) });
      return true;
    };
    const [mf, lf, lnF] = [
      j(lr, "lake-manifest.json"),
      j(lr, "lakefile.toml"),
      j(lr, "lakefile.lean"),
    ] as const;
    const tParsed = ex(lf) ? parseLakeToml(rd(lf)) : undefined;
    const tDoc =
      tParsed?.doc !== undefined
        ? Struct.renameKeys(S.decodeSync(LakeToml)(tParsed.doc), {
            require: "reqs",
          })
        : undefined;
    if (tParsed !== undefined && !tParsed.valid) query = true;
    const lReqs = ex(lnF) ? leanReqs(rd(lnF)) : [];
    let pD = j(lr, ".lake/packages");
    if (tDoc && typeof tDoc.packagesDir === "string" && tDoc.packagesDir !== "")
      pD = p.resolve(lr, tDoc.packagesDir);
    const dec = ex(mf) ? S.decodeResult(LakeMan)(rd(mf)) : undefined;
    const declared = [] as Array<string>;
    if (dec?._tag === "Success") {
      pD = p.resolve(lr, dec.success.packagesDir ?? pD);
      const pks = dec.success.packages ?? [];
      query = query || pks.length > 0;
      for (const pk of [...pks].reverse()) {
        const mat = pkgPath(pD, stripGuil(pk.name), pk.subDir ?? "");
        const x = pk.dir && pk.copy !== true ? p.resolve(lr, pk.dir) : mat;
        if (x !== undefined && addPkg(x, true)) declared.push(pK(rp(x)));
      }
    } else if (ex(mf)) query = true;
    const tReqs = tDoc?.reqs;
    if (A.isArray(tReqs)) {
      for (const item of tReqs) {
        if (
          isRec(item) &&
          typeof item["path"] === "string" &&
          item["path"] !== ""
        )
          addPkg(p.resolve(lr, item["path"]), true);
      }
    }
    for (const path of lReqs) if (path) addPkg(p.resolve(lr, path), true);
    const [lkD, pkD] = [rp(j(root, ".lake")), rp(pD)];
    const trustedPk = tPkDir(root, lkD, pkD);
    const symPk =
      !trustedPk &&
      dec?._tag === "Success" &&
      typeof dec.success.packagesDir === "string" &&
      dec.success.packagesDir !== "" &&
      lexIn(lr, pD);
    if (isD(pD) && !sysBad({ x: pkD, tmp }) && (trustedPk || symPk))
      for (const e of A.sort(Order.String)(fs.readdirSync(pD))) {
        const x = j(pD, e);
        if (symPk && !declared.includes(pK(rp(x)))) continue;
        if (addPkg(x)) query = true;
      }
    own = {
      root,
      out: rp(outD(root)),
      lake: lkD,
      pkgDir: pkD,
      pkgs: A.filter(pkgs, (q) => pK(q.root) !== pK(root)),
    };
    for (const pk of own.pkgs)
      if (pK(pk.out) !== pK(own.out) && validDep(pk.out, tmp, own)) add(pk.out);
    const addBackwardOpts = (obj: unknown, prefix: string): void => {
      if (!isRec(obj)) return;
      for (const [k, v] of Rec.toEntries(obj)) {
        const fullKey = `${prefix}.${k}`;
        if (
          typeof v === "boolean" ||
          (typeof v === "number" && Number.isInteger(v))
        )
          opts.push(`-D${fullKey}=${String(v)}`);
        else if (isRec(v)) addBackwardOpts(v, fullKey);
      }
    };
    if (tDoc) {
      addBackwardOpts(tDoc.backward, "backward");
      if (isRec(tDoc.leanOptions))
        addBackwardOpts(tDoc.leanOptions["backward"], "backward");
    }
    if (
      (A.isArray(tReqs) && tReqs.length > 0) ||
      (tReqs !== undefined && !A.isArray(tReqs)) ||
      lReqs.length > 0
    )
      query = true;
  }
  for (const x of extra ?? []) {
    const c = requireAccessibleLeanPath(x);
    if (!own || ownerOf(own, c, tmp) !== ("project" as const)) extra0.push(c);
  }
  return {
    deps: dedupeP(deps),
    extra: dedupeP(extra0),
    opts: A.dedupe(opts),
    query,
    ...(own ? { own } : {}),
  };
};

interface SbRun {
  readonly ctx: Ctx;
  readonly ca: Call;
  readonly wD: string;
  readonly env0: Env;
  readonly driver?: StagedExec | undefined;
  readonly phase: string;
  readonly x?: SbX;
}
const runStagedSb = ({
  ctx,
  ca: [cmd, args],
  wD,
  env0,
  driver,
  phase,
  x,
}: SbRun): E.Effect<string, WitnessError | StagedExecError> =>
  E.suspend(() => E.fromResult(readPinnedExec(cmd))).pipe(
    E.filterOrFail(
      (exe) => !isBelow({ root: rp(wD), path: exe.path }),
      (exe) => refuseExec({ code: "exposed", path: exe.path })
    ),
    E.flatMap((exe) =>
      sync(() =>
        buildSb({
          exe,
          args,
          st: wD,
          rt: ctx[0],
          env: env0,
          driver,
          r: ctx[2],
          ro: x?.[0] && A.filter(x[0], (root) => root !== driver?.path),
        })
      )
    ),
    E.flatMap((sb) => {
      if (!sb) return E.fail(err("OS sandbox unavailable"));
      const { call, stage, staged, env } = sb;
      const timeout = ctx[3] ?? x?.[2] ?? 60_000;
      const [cwd, sem, mem] = [ctx[2] ?? stage, ctx[0].sem, ctx[0].mem];
      const o = { cwd, env, timeout, sem, mem };
      const redact = [wD, stage, p.dirname(stage)];
      return exec(call, o, phase, x?.[1], redact, staged);
    })
  );
const identityErr = (e: StagedExecError) => E.fail(err(e.message));
export const runSb = (i: SbRun) =>
  runStagedSb(i).pipe(E.catchTag("StagedExecError", identityErr));

export const queryCopy = ({
  path,
  bytes,
  write = fs.writeFileSync,
}: {
  readonly path: string;
  readonly bytes: Uint8Array;
  readonly write?: (fd: number, data: Uint8Array) => void;
}) =>
  E.acquireRelease(
    sync(() => fs.openSync(path, "wx", 0o500)),
    () => E.sync(() => fs.unlinkSync(path))
  ).pipe(
    E.flatMap((fd) =>
      sync(() => write(fd, bytes)).pipe(
        E.ensuring(E.sync(() => fs.closeSync(fd)))
      )
    ),
    E.as(path),
    E.uninterruptible
  );

export const resolveDeps = ({
  ctx,
  lD,
}: {
  readonly ctx: Ctx;
  readonly lD: string;
}) =>
  E.gen(function* () {
    const [rt, drv, lr, , li] = ctx;
    const fallback = dedupeP([
      ...A.filter(li.deps, (d) => validDep(d, rt.tmp, li.own)),
      ...A.filter(
        li.extra,
        (d) => !li.own || ownerOf(li.own, d, rt.tmp) !== ("project" as const)
      ),
    ]);
    if (!lr || !li.query) return fallback;
    const m = randomBytes(8).toString("hex");
    const inCache =
      isBelow({ root: rt.bC, path: p.resolve(drv) }) ||
      inPath({ root: rt.bC, x: drv });
    const checked = inCache
      ? yield* E.fromResult(readPinnedExec(drv)).pipe(
          E.catchTag("StagedExecError", identityErr)
        )
      : undefined;
    const driver =
      checked && process.platform === "darwin"
        ? {
            ...checked,
            path: yield* queryCopy({
              path: j(rt.bC, `query-${m}`),
              bytes: checked.bytes,
            }),
          }
        : checked;
    const drvPath = driver?.path ?? drv;
    const lc: Call = [rt.q("lake"), ["--offline", "env", drvPath, "lp", m]];
    const lakeRo = (base: string, root: string) => {
      const z = rp(j(base, ".lake"));
      const ok =
        isD(z) &&
        lkSt(z) &&
        !inPath({ root: base, x: z }) &&
        !inPath({ root: z, x: base }) &&
        !inPath({ root: z, x: root }) &&
        !sysBad({ x: z, tmp: rt.tmp });
      return ok ? [z] : [];
    };
    const own0 = li.own;
    const pr = own0?.pkgs ?? [];
    const ro = A.dedupe([
      ...(inCache ? [drvPath] : []),
      ...(own0
        ? [
            ...A.flatMap(pr, (x) => [x.root, ...lakeRo(x.root, own0.root)]),
            ...lakeRo(own0.root, own0.root),
          ]
        : []),
    ]);
    if (driver && !ro.includes(drvPath)) return fallback;
    const lpO = yield* runStagedSb({
      ctx,
      ca: lc,
      wD: lD,
      env0: rt.env,
      phase: "resolve-deps",
      driver,
      x: [ro, "", 55_000],
    }).pipe(
      E.catchTags({
        StagedExecError: identityErr,
        WitnessError: () => E.succeed(""),
      })
    );
    const p0 = `PSW_LP:${m}:`;
    const hit = A.findLast(Str.split("\n")(lpO), Str.startsWith(p0));
    if (hit._tag !== "Some") return fallback;
    const raw = Str.slice(p0.length)(hit.value);
    const xs0 = A.filter(
      A.map(Str.split(p.delimiter)(raw), (x) => (x ? rp(x) : "")),
      (x) => x !== ""
    );
    const sysK = pK(j(rt.sr, "lib/lean"));
    const sysI = A.findFirstIndex(xs0, (x) => pK(x) === sysK);
    const ws = sysI._tag === "Some" ? xs0.slice(0, sysI.value) : xs0;
    const rootK = ws.length > 0 ? pK(ws[ws.length - 1] ?? "") : "";
    const xs = A.filter(xs0, isD);
    const own = li.own;
    const keep = A.filter(xs, (x) => {
      if (pK(x) === sysK || (rootK !== "" && pK(x) === rootK)) return false;
      return validDep(x, rt.tmp, own);
    });
    return dedupeP([...keep, ...A.filter(li.extra, (x) => pK(x) !== rootK)]);
  }).pipe(E.scoped);
