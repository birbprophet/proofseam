import { createHash } from "node:crypto";
import {
  accessSync,
  closeSync,
  constants,
  existsSync,
  fstatSync,
  lstatSync,
  mkdtempSync,
  openSync,
  readdirSync,
  readFileSync,
  readlinkSync,
  readSync,
  realpathSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { homedir } from "node:os";
import * as P from "node:path";

import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import { ChildProcess } from "effect/process";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Scope from "effect/Scope";
import * as Semaphore from "effect/Semaphore";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  capKilled,
  guardCommand,
  MemCapError,
  memCapError,
  type MemGuard,
  watchTree,
} from "../mem.ts";
import { appendFallbackToolPath } from "../staged-exec.ts";
import { readUtf8Strict } from "../strict-utf8.ts";
import {
  type ActiveSandbox,
  type Args,
  canon,
  type Cfg,
  DRIVER_CACHE_BRAND,
  drvCode,
  type EnvMap,
  errStr,
  fail,
  type Fs,
  isExec,
  KERNEL_PIN,
  LEAN_THREADS,
  leanJ,
  type LeanDriverCache,
  mkErr,
  mkSet,
  oleanFailure,
  type Pair,
  type ProcO,
  safe,
  safeKey,
  SandboxMode,
  type SandboxSpec,
  SB_TAG,
  sp,
  type Spawner,
  TOOLCHAIN,
  toErr,
  under,
  type VerifierError,
} from "./types.ts";

export interface SpawnerProbeCache {
  readonly mem: Map<string, MemGuard>;
  readonly sb: Map<string, ActiveSandbox>;
}
export interface InternalDriverCache {
  readonly entries: Map<string, Pair>;
  readonly keySems: Map<string, Semaphore.Semaphore>;
  readonly sem: Semaphore.Semaphore;
  probes: WeakMap<Spawner, SpawnerProbeCache>;
  dir: string;
  scope: Scope.Closeable | undefined;
}
export const DRIVER_CACHES = new WeakMap<
  LeanDriverCache,
  InternalDriverCache
>();
const CACHE_DIRS = new Set<string>();
let exitHookRegistered = false;
const ensureExitCleanup = () => {
  if (exitHookRegistered) return;
  exitHookRegistered = true;
  process.once("exit", () => {
    for (const d of CACHE_DIRS) {
      rmSync(d, { recursive: true, force: true });
    }
    CACHE_DIRS.clear();
  });
};
const registerCacheDir = (d: string) => {
  ensureExitCleanup();
  const real = realpathSync(d);
  CACHE_DIRS.add(real);
  return real;
};
const dropCacheDir = (d: string) => {
  if (d === "") return;
  CACHE_DIRS.delete(d);
  rmSync(d, { recursive: true, force: true });
};
const makeInternalDriverCache = (): InternalDriverCache => ({
  entries: new Map<string, Pair>(),
  keySems: new Map<string, Semaphore.Semaphore>(),
  sem: Semaphore.makeUnsafe(1),
  probes: new WeakMap<Spawner, SpawnerProbeCache>(),
  dir: "",
  scope: undefined,
});
export const getSpawnerProbeCache = ({
  cache,
  spawner,
}: {
  readonly cache: InternalDriverCache;
  readonly spawner: Spawner;
}): SpawnerProbeCache => {
  let entry = cache.probes.get(spawner);
  if (entry === undefined) {
    entry = {
      mem: new Map<string, MemGuard>(),
      sb: new Map<string, ActiveSandbox>(),
    };
    cache.probes.set(spawner, entry);
  }
  return entry;
};
export const makeLeanDriverCache = (): LeanDriverCache => {
  const internal = makeInternalDriverCache();
  const token: LeanDriverCache = {
    [DRIVER_CACHE_BRAND]: true,
    dispose: () => {
      internal.entries.clear();
      internal.keySems.clear();
      internal.probes = new WeakMap<Spawner, SpawnerProbeCache>();
      dropCacheDir(internal.dir);
      internal.dir = "";
      internal.scope = undefined;
    },
  };
  DRIVER_CACHES.set(token, internal);
  return token;
};
let processBinCache: InternalDriverCache | undefined;
export const getProcessBinCache = (): InternalDriverCache => {
  processBinCache ??= makeInternalDriverCache();
  return processBinCache;
};

const MIN_ENV = { PATH: "/usr/bin:/bin" };
const LIN_SYS = sp("/usr /lib /lib64 /bin /sbin");
const BW_F = sp(
  "--unshare-all --unshare-user --disable-userns --cap-drop ALL --die-with-parent --new-session --proc /proc --dev /dev --tmpfs /tmp --ro-bind /usr /usr"
);
const L_RO = sp(
  "/lib /lib64 /bin /sbin /etc/ld.so.cache /etc/ld.so.conf /etc/ld.so.conf.d /etc/localtime /etc/alternatives /sys/devices/system/cpu"
);
const BW_HEAD = [...BW_F, ...Arr.flatMap(L_RO, (p) => ["--ro-bind-try", p, p])];
const MAC_RD =
  '(literal "/") (literal "/dev/null") (literal "/dev/urandom") (literal "/dev/random") (literal "/dev/zero") (literal "/dev/dtracehelper") (subpath "/usr/lib") (subpath "/usr/share") (subpath "/System/Library") (subpath "/System/Cryptexes") (subpath "/Library/Apple") (subpath "/private/var/db/dyld") (subpath "/private/etc/localtime")';
const MAC_SYS =
  '(sysctl-name-prefix "hw.") (sysctl-name-prefix "machdep.") (sysctl-name-prefix "kern.os") (sysctl-name "kern.hostname") (sysctl-name "kern.maxproc") (sysctl-name "kern.ngroups") (sysctl-name "kern.usrstack") (sysctl-name "kern.usrstack64") (sysctl-name "kern.secure_kernel") (sysctl-name "vm.pagesize")';
const MAC_ANC = sp(
  "/dev /usr /System /Library /private /private/var /private/var/db /private/etc"
);
const MAC_PRE = `(version 1)\n(deny default)\n(deny network*)\n(allow sysctl-read)\n(allow file-read-metadata)\n(allow file-read* ${MAC_RD} (literal "/usr/bin/true"))\n(allow process-exec (literal "/usr/bin/true"))`;

interface PinnedExec {
  readonly path: string;
  readonly sha256: C.Sha256Digest | undefined;
}
const EXEC_PINS = new Map<string, C.Sha256Digest>();
const STAGED_EXECS = new WeakMap<Args, PinnedExec>();
const STAGED_FD = 3;
const bindEntry = (p: string) => {
  const st = lstatSync(p, { throwIfNoEntry: false });
  if (st?.isSymbolicLink()) return ["--symlink", readlinkSync(p), p];
  return st?.isDirectory() || st?.isFile() ? ["--ro-bind-try", p, p] : [];
};
const bindRoot = (i: { readonly root: string; readonly command: string }) => {
  if (i.root === i.command || !under({ r: i.root, t: i.command }))
    return ["--ro-bind", i.root, i.root];
  const out: Array<string> = [];
  const chain = Str.split(P.sep)(P.relative(i.root, i.command));
  let dir = i.root;
  for (const next of chain) {
    const names = Result.try(() => readdirSync(dir));
    for (const name of Result.isSuccess(names) ? names.success : []) {
      if (name === next) continue;
      const entry = Result.try(() => bindEntry(P.join(dir, name)));
      if (Result.isSuccess(entry)) out.push(...entry.success);
    }
    dir = P.join(dir, next);
  }
  return out;
};
const bindRoots = (i: {
  readonly roots: ReadonlyArray<string>;
  readonly command: string;
}) => {
  const roots = Arr.dedupe(i.roots);
  const outer = Arr.filter(
    roots,
    (t) => !Arr.some(roots, (r) => r !== t && under({ r, t }))
  );
  return Arr.flatMap(outer, (root) => bindRoot({ root, command: i.command }));
};
const stageExec = ({
  head,
  command,
  args,
  shared = "",
}: {
  readonly head: Args;
  readonly command: string;
  readonly args: Args;
  readonly shared?: string;
}): Args => {
  const bind = [
    "--perms",
    "0555",
    "--ro-bind-data",
    String(STAGED_FD),
    command,
    "--remount-ro",
    "/",
  ];
  const staged = [...head, ...bind, "--", command, ...args];
  const exposed = shared !== "" && under({ r: shared, t: command });
  const sha256 = exposed ? undefined : EXEC_PINS.get(command);
  STAGED_EXECS.set(staged, { path: command, sha256 });
  return staged;
};

const sbplQ = (p: string) =>
  `"${Str.replaceAll('"', '\\"')(Str.replaceAll("\\", "\\\\")(safe({ v: p, req: true })))}"`;
const roPaths = (s: SandboxSpec, lin: boolean) => {
  const out = mkSet();
  const add = (...ps: ReadonlyArray<string | undefined>) => {
    for (const p of ps) if (p) out.add(safe({ v: p, req: true }));
  };
  const rE = s.elanHome ? canon(s.elanHome) : "";
  const b0 = P.isAbsolute(s.command) ? P.dirname(s.command) : "";
  const [rB, rC] = b0 ? [canon(b0), P.dirname(canon(s.command))] : ["", ""];
  const inE = (d: string) => rE !== "" && under({ r: rE, t: d });
  const sys = (d: string) =>
    lin && Arr.some(LIN_SYS, (r) => under({ r, t: d }));
  if (rE && (existsSync(s.elanHome) || (rB !== "" && inE(rB))))
    add(rE, s.elanHome);
  const sr = s.env?.LEAN_SYSROOT ?? "";
  const rSr = sr && existsSync(sr) ? canon(sr) : "";
  for (const [d, o] of [[rB, b0], [rC], [rSr, sr]]) {
    if (!d || inE(d) || sys(d)) continue;
    add(d, o);
    const lb = P.join(P.dirname(d), "lib");
    if (P.basename(d) === "bin" && existsSync(lb)) add(canon(lb));
  }
  return Arr.fromIterable(out);
};
export const mkSbEnv = ({
  e,
  s,
  t,
  extraLeanPaths = [],
}: {
  readonly e: Readonly<EnvMap>;
  readonly s: string;
  readonly t: string;
  readonly extraLeanPaths?: ReadonlyArray<string> | undefined;
}) => {
  const lp = Arr.join([s, ...extraLeanPaths], P.delimiter);
  const a = { ...e, HOME: s, LEAN_PATH: lp };
  return { ...a, TMPDIR: t, TEMP: t, TMP: t };
};
const sbplList = (k: string, ps: Iterable<string>) =>
  Arr.join(
    Arr.map(Arr.fromIterable(ps), (p) => `(${k} ${sbplQ(p)})`),
    " "
  );
const ancs = (ps: Args) => {
  const o = new Set<string>(["/", ...MAC_ANC]);
  for (const p of Arr.filter(ps, P.isAbsolute))
    for (let d = P.dirname(p); d !== "/"; d = P.dirname(d)) o.add(d);
  return o;
};

export const buildSandboxInvocation = (s: SandboxSpec) => {
  const [stg, cmd] = [canon(s.stageDir), safe({ v: s.sandboxBin, req: true })];
  const [rw, e0] = [s.writableStage === true, s.env ?? {}];
  const command = safe({ v: s.command, req: true });
  const d0 = s.driverDir !== undefined ? [canon(s.driverDir)] : [];
  const xLp = Arr.map(s.extraLeanPaths ?? [], (p) => canon(p));
  if (s.platform === "linux") {
    const ds = [...roPaths(s, true), ...d0, ...xLp];
    const a = [...BW_HEAD, ...bindRoots({ roots: ds, command })];
    a.push(rw ? "--bind" : "--ro-bind", stg, stg, "--chdir", stg, "--clearenv");
    const em = Rec.toEntries(
      mkSbEnv({ e: e0, s: stg, t: "/tmp", extraLeanPaths: xLp })
    );
    for (const [k, v] of Arr.sortWith(em, ([x]) => x, Order.String))
      a.push("--setenv", safeKey(k), safe({ v }));
    const args = stageExec({ head: a, command, args: s.args, shared: stg });
    return { command: cmd, args, env: MIN_ENV };
  }
  if (s.platform === "darwin") {
    const tmp = canon(s.tmpDir ?? fail({ msg: "tmpDir required on darwin" }));
    const rs = [...roPaths(s, false), ...d0, ...xLp, stg, tmp];
    const ex = sbplList("literal", new Set([s.command, canon(s.command)]));
    const md = `(allow file-read-metadata ${sbplList("literal", ancs(rs))})`;
    const wr = sbplList("subpath", rw ? [tmp, stg] : [tmp]);
    const pf = `(version 1)\n(deny default)\n(deny network*)\n(deny process-info*)\n(allow process-info* (target self))\n(allow signal (target self))\n(allow sysctl-read ${MAC_SYS})\n${md}\n(allow process-exec ${ex})\n(allow file-read* ${MAC_RD} ${sbplList("subpath", rs)})\n(allow file-write-data (literal "/dev/null") (literal "/dev/dtracehelper"))\n(allow file-write* ${wr})\n(deny file-map-executable ${sbplList("subpath", [stg, tmp])})`;
    const env = mkSbEnv({ e: e0, s: stg, t: tmp, extraLeanPaths: xLp });
    const args = ["-p", pf, "--", command, ...s.args];
    return { command: cmd, args, env };
  }
  return fail({
    msg: `OS sandbox unsupported on ${s.platform}`,
    code: "sandbox-unavailable",
  });
};

const EXEC_OPEN_FLAGS =
  constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK;

const readPinnedExec = ({
  path,
  sha256,
}: PinnedExec): Result.Result<Uint8Array, VerifierError> => {
  if (sha256 === undefined)
    return Result.fail(
      mkErr({
        m: "",
        msg: `Executable has no verified private identity: ${path}`,
        code: "process-failed",
      })
    );
  const opened = Result.try({
    try: () => openSync(path, EXEC_OPEN_FLAGS),
    catch: toErr(""),
  });
  if (Result.isFailure(opened)) return Result.fail(opened.failure);
  const fd = opened.success;
  const read = Result.try({
    try: () => {
      const st = fstatSync(fd);
      if (!st.isFile() || (st.mode & 0o111) === 0)
        fail({
          msg: `Staged executable is not an executable file: ${path}`,
          code: "process-failed",
        });
      const bytes = readFileSync(fd);
      if (C.sha256Digest(bytes) !== sha256)
        fail({
          msg: `Executable changed after verification: ${path}`,
          code: "process-failed",
        });
      return bytes;
    },
    catch: toErr(""),
  });
  Result.try(() => closeSync(fd));
  return read;
};

export const execRaw = ({
  s,
  c0,
  a0,
  o,
  g,
}: {
  readonly s: Spawner;
  readonly c0: string;
  readonly a0: Args;
  readonly o: ProcO;
  readonly g?: MemGuard;
}) =>
  Effect.scoped(
    Effect.gen(function* () {
      const [cmd, args, env] = g
        ? guardCommand({ guard: g, cmd: c0, args: a0, env: o.env })
        : [c0, a0, o.env];
      const pinned = STAGED_EXECS.get(a0);
      const staged =
        pinned === undefined
          ? undefined
          : yield* Effect.fromResult(readPinnedExec(pinned));
      const h = yield* s.spawn(
        ChildProcess.make(cmd, [...args], {
          ...o,
          env,
          extendEnv: false,
          stdin: "ignore",
          forceKillAfter: "2 seconds",
          ...(staged === undefined
            ? {}
            : {
                additionalFds: {
                  [`fd${STAGED_FD}`]: {
                    type: "input",
                    stream: Stream.succeed(staged),
                  },
                },
              }),
        })
      );
      const rd = (x: typeof h.stdout) =>
        x.pipe(Stream.decodeText, Stream.mkString);
      const work = Effect.all([rd(h.stdout), rd(h.stderr), h.exitStatus], {
        concurrency: "unbounded",
      });
      const [out, err, status] = yield* g?.kind === "watchdog"
        ? Effect.raceFirst(
            work,
            watchTree({
              spawner: s,
              platform: process.platform,
              pid: Number(h.pid),
              maxMiB: g.maxMiB,
            })
          )
        : work;
      if (g !== undefined && capKilled({ guard: g, status }))
        return yield* memCapError({
          maxMiB: g.maxMiB,
          detail: "systemd SIGKILL",
        });
      return { out, err, status };
    })
  );

export const execP = (input: Parameters<typeof execRaw>[0]) =>
  Effect.flatMap(execRaw(input), ({ out, err, status }) =>
    status._tag === "Exited" && Number(status.code) === 0
      ? Effect.succeed({ out, err })
      : Effect.fail(Str.trim(`${out}\n${err}`) || status._tag)
  );

export interface ExecutableIdentity {
  readonly path: string;
  readonly sha256: C.Sha256Digest;
}

const HASH_CHUNK_BYTES = 65_536;

const hashRegularExecFd = (fd: number): C.Sha256Digest => {
  const hash = createHash("sha256");
  const buf = Buffer.allocUnsafe(HASH_CHUNK_BYTES);
  let pos = 0;
  for (;;) {
    const n = readSync(fd, buf, 0, buf.length, pos);
    if (n === 0) break;
    hash.update(buf.subarray(0, n));
    pos += n;
  }
  return `sha256:${hash.digest("hex")}`;
};

const verifyExecCandidate = (
  candidate: string
): Result.Result<ExecutableIdentity, VerifierError> => {
  const opened = Result.try({
    try: () => {
      const checked = safe({ v: candidate, req: true });
      if (!P.isAbsolute(checked))
        fail({ msg: `Executable path must be absolute: ${checked}` });
      const real = safe({ v: realpathSync(checked), req: true });
      if (!P.isAbsolute(real))
        fail({ msg: `Resolved executable path must be absolute: ${real}` });
      return [real, openSync(real, EXEC_OPEN_FLAGS)] as const;
    },
    catch: toErr(""),
  });
  if (Result.isFailure(opened)) return Result.fail(opened.failure);
  const [real, fd] = opened.success;
  const verified = Result.try({
    try: () => {
      const st = fstatSync(fd);
      const lst = lstatSync(real);
      if (
        !st.isFile() ||
        !lst.isFile() ||
        st.dev !== lst.dev ||
        st.ino !== lst.ino
      )
        fail({ msg: `Executable is not a regular file: ${real}` });
      if (process.platform !== "win32" && (st.mode & 0o111) === 0)
        fail({ msg: `Executable lacks execute bit: ${real}` });
      accessSync(real, constants.X_OK);
      return Object.freeze({ path: real, sha256: hashRegularExecFd(fd) });
    },
    catch: toErr(""),
  });
  Result.try(() => closeSync(fd));
  if (Result.isSuccess(verified))
    EXEC_PINS.set(verified.success.path, verified.success.sha256);
  return verified;
};

export const resolveExecutableIdentity = (i: {
  readonly command: string;
  readonly searchPath?: string | undefined;
}): Result.Result<ExecutableIdentity, VerifierError> => {
  const raw = i.command;
  if (raw === "" || raw === "." || raw === ".." || /[\0\r\n]/.test(raw))
    return Result.fail(
      mkErr({ m: "", msg: "Invalid executable command", code: "invalid-input" })
    );
  if (P.isAbsolute(raw)) return verifyExecCandidate(raw);
  if (Str.includes("/")(raw) || Str.includes("\\")(raw))
    return Result.fail(
      mkErr({
        m: "",
        msg: `Executable path must be absolute: ${raw}`,
        code: "invalid-input",
      })
    );
  const spVal = i.searchPath;
  if (spVal === undefined || spVal === "")
    return Result.fail(
      mkErr({
        m: "",
        msg: `Missing searchPath for executable: ${raw}`,
        code: "process-failed",
      })
    );
  for (const dir of Str.split(P.delimiter)(spVal)) {
    if (dir === "" || !P.isAbsolute(dir) || /[\0\r\n]/.test(dir)) continue;
    const hit = verifyExecCandidate(P.join(dir, raw));
    if (Result.isSuccess(hit)) return hit;
  }
  return Result.fail(
    mkErr({
      m: "",
      msg: `Executable unavailable: ${raw}`,
      code: "process-failed",
    })
  );
};

const pinExec = (command: string) =>
  Result.isSuccess(resolveExecutableIdentity({ command }));

export const BWRAP_APPARMOR_PROFILE = `abi <abi/4.0>,
include <tunables/global>

profile bwrap /usr/bin/bwrap flags=(unconfined) {
  userns,
  include if exists <local/bwrap>
}`;

export type BwrapPreflightFailureKind =
  | "missing"
  | "userns-apparmor"
  | "userns-blocked"
  | "timeout"
  | "other";

const isAppArmorUsernsRestricted = (): boolean => {
  if (process.platform !== "linux") return false;
  const raw = Result.try(() =>
    readUtf8Strict("/proc/sys/kernel/apparmor_restrict_unprivileged_userns")
  );
  return Result.isSuccess(raw) && Str.trim(raw.success) === "1";
};

const USERNS_BLOCKED_RE =
  /(?:creating new namespace failed|setting up uid map|no permissions to creat(?:e|ing) new namespace|unprivileged user namespace|operation not permitted|permission denied)/iu;
const APPARMOR_HINT_RE = /(?:apparmor|unprivileged[_ ]userns|aa-status)/iu;
const TIMEOUT_RE = /(?:timeout|timed out)/iu;

export const classifyBwrapPreflightFailure = (i: {
  readonly detail: string;
  readonly appArmorRestricted: boolean;
}): BwrapPreflightFailureKind => {
  if (TIMEOUT_RE.test(i.detail)) return "timeout";
  if (APPARMOR_HINT_RE.test(i.detail)) return "userns-apparmor";
  if (USERNS_BLOCKED_RE.test(i.detail))
    return i.appArmorRestricted ? "userns-apparmor" : "userns-blocked";
  return "other";
};

export const formatSandboxPreflightFailure = (i: {
  readonly kind: BwrapPreflightFailureKind;
  readonly command: string;
  readonly detail?: string | undefined;
}): string => {
  const det = i.detail === undefined || i.detail === "" ? "" : `: ${i.detail}`;
  if (i.kind === "missing")
    return `OS sandbox binary unavailable (bwrap missing): ${i.command}`;
  if (i.kind === "userns-apparmor")
    return `OS sandbox preflight failed: AppArmor is blocking unprivileged user namespaces for ${i.command} on Linux${det}\nAn administrator can install this profile at /etc/apparmor.d/bwrap and reload AppArmor (sudo apparmor_parser -r /etc/apparmor.d/bwrap):\n${BWRAP_APPARMOR_PROFILE}`;
  if (i.kind === "userns-blocked")
    return `OS sandbox preflight failed: ${i.command} is present, but user namespaces are blocked${det}`;
  if (i.kind === "timeout")
    return `OS sandbox preflight timed out: ${i.command}${det}`;
  return `OS sandbox preflight failed (strict): ${i.detail ?? i.command}`;
};

export const resolveSb = ({
  s,
  c,
  ep,
  appArmorRestricted,
}: {
  readonly s: Spawner;
  readonly c: Cfg;
  readonly ep?: string | undefined;
  readonly appArmorRestricted?: (() => boolean) | undefined;
}) =>
  Effect.gen(function* () {
    const mode = c.sandboxMode ?? "strict";
    const iv = (msg: string) =>
      Effect.fail(mkErr({ m: "", msg, code: "invalid-input" }));
    if (!Schema.is(SandboxMode)(mode)) return yield* iv("Invalid sandboxMode");
    const cmd = c.sandboxCommand;
    if (cmd !== undefined && !P.isAbsolute(cmd))
      return yield* iv("sandboxCommand must be absolute");
    if (mode === "off") return [false] as const;
    const orA = (msg: string) =>
      mode === "strict"
        ? Effect.fail(mkErr({ m: "", msg, code: "sandbox-unavailable" }))
        : Effect.logWarning(
            `[proofseam/verifier] OS sandbox degraded in auto mode: ${msg}`
          ).pipe(Effect.as([false] as const));
    const p = process.platform;
    if (p !== "linux" && p !== "darwin")
      return yield* orA(`OS sandbox unsupported on platform ${p}`);
    const nm = SB_TAG[p];
    const search = `/usr/bin${P.delimiter}/bin${ep ? `${P.delimiter}${ep}` : ""}`;
    const ident = resolveExecutableIdentity({
      command: cmd ?? nm,
      ...(cmd === undefined ? { searchPath: search } : {}),
    });
    if (Result.isFailure(ident))
      return yield* orA(
        formatSandboxPreflightFailure({ kind: "missing", command: cmd ?? nm })
      );
    const raw = ident.success.path;
    const okPrimary = resolveExecutableIdentity({ command: "/usr/bin/true" });
    const okIdent = Result.isSuccess(okPrimary)
      ? okPrimary
      : resolveExecutableIdentity({ command: "/bin/true" });
    if (Result.isFailure(okIdent))
      return yield* orA("OS sandbox preflight binary unavailable: true");
    const ok = okIdent.success.path;
    const pA =
      p === "linux"
        ? stageExec({
            head: [...BW_HEAD, "--clearenv"],
            command: ok,
            args: [],
          })
        : ["-p", MAC_PRE, "--", ok];
    const pr = yield* execP({ s, c0: raw, a0: pA, o: { env: MIN_ENV } }).pipe(
      Effect.timeout(Duration.millis(800)),
      Effect.mapError(errStr),
      Effect.result
    );
    if (pr._tag === "Success") return [true, raw, p] as const;
    if (p === "linux") {
      const restricted = (appArmorRestricted ?? isAppArmorUsernsRestricted)();
      const kind = classifyBwrapPreflightFailure({
        detail: pr.failure,
        appArmorRestricted: restricted,
      });
      return yield* orA(
        formatSandboxPreflightFailure({
          kind,
          command: raw,
          detail: pr.failure,
        })
      );
    }
    return yield* orA(`OS sandbox preflight failed (strict): ${pr.failure}`);
  });

const readHomeEnv = (src: NodeJS.ProcessEnv): string | undefined => src["HOME"];

export const resolveBins = ({
  c,
  eh,
  ep,
  home,
}: {
  readonly c: Pick<Cfg, "lakeCommand">;
  readonly eh: string;
  readonly ep: string | undefined;
  readonly home?: string | undefined;
}): Pair => {
  const ext = process.platform === "win32" ? ".exe" : "";
  const lc = c.lakeCommand;
  if (lc && !P.isAbsolute(lc)) fail({ msg: "lakeCommand must be absolute" });
  const tc = P.join(eh, KERNEL_PIN.elanBinDir);
  const dirs = lc ? [P.dirname(lc)] : [tc, P.join(eh, "bin")];
  const searchPath = appendFallbackToolPath({
    pathEnv: ep,
    home: home ?? readHomeEnv(process.env),
  });
  const pick = (b: string) => {
    const f = `${b}${ext}`;
    for (const d of dirs) {
      const hit = resolveExecutableIdentity({ command: P.join(d, f) });
      if (Result.isSuccess(hit)) return hit.success.path;
    }
    if (lc) fail({ msg: `Missing ${b} in ${dirs[0]}` });
    const hit = resolveExecutableIdentity({ command: f, searchPath });
    if (Result.isFailure(hit)) fail({ msg: `Missing executable ${b}` });
    return hit.success.path;
  };
  return [pick("lean"), pick("leanchecker")];
};

const PROTOCOL_LINE_RE =
  /[0-9a-f]{16}:(?:META|(?:START|MOD|MODLOC|OLEAN|ROW|PREM|VAC|DEFMETA|FORBID|SEAM|THM|DEF)):[^\n]*(?:\n|$)/uy;
const MODLOC_RE = /^[0-9a-f]{16}:MODLOC:([^:\n]+):/u;
const UNCAUGHT = "uncaught exception: ";

export const splitProtocol = (raw: string) => {
  const built = mkSet();
  let at = 0;
  for (;;) {
    PROTOCOL_LINE_RE.lastIndex = at;
    const line = PROTOCOL_LINE_RE.exec(raw)?.[0];
    if (line === undefined) break;
    const done = MODLOC_RE.exec(line)?.[1];
    if (done !== undefined) built.add(done);
    at += line.length;
  }
  const detail = Str.trim(Str.slice(at)(raw));
  return { built, detail: detail === "" ? "no diagnostic output" : detail };
};
export const readable = (detail: string) =>
  Str.startsWith(UNCAUGHT)(detail)
    ? Str.slice(UNCAUGHT.length)(detail)
    : detail;

export const wrapErr =
  ({
    mod,
    lbl,
    ms,
    closure = [],
  }: {
    readonly mod: string;
    readonly lbl: string;
    readonly ms: number;
    readonly closure?: Args | undefined;
  }) =>
  (raw: unknown) => {
    const { built, detail } = splitProtocol(typeof raw === "string" ? raw : "");
    const c = typeof raw === "string" ? detail : raw;
    if (lbl === "audit" && typeof c === "string") {
      const failure = oleanFailure(c);
      if (failure._tag === "Some")
        return mkErr({ m: mod, msg: readable(c), code: failure.value });
    }
    if (Cause.isTimeoutError(c))
      return mkErr({
        m: mod,
        msg: `${lbl} timed out (${String(ms)}ms)`,
        code: "timeout",
      });
    if (Schema.is(MemCapError)(c))
      return mkErr({
        m: mod,
        msg: `${lbl} failed: ${c.message}`,
        code: "budget-exceeded",
      });
    const isB = typeof c === "string" && lbl === "lean build";
    const failing = isB
      ? Arr.findFirst(closure, (m) => !built.has(m))
      : Option.none<string>();
    const where = Option.isSome(failing) ? ` in ${failing.value}` : "";
    const msg =
      typeof c === "string"
        ? `${lbl} failed${where}: ${Str.slice(-4000)(readable(c))}`
        : errStr(c);
    return mkErr({ m: mod, msg, code: isB ? drvCode(c) : "process-failed" });
  };

export const pickEnv = (src: NodeJS.ProcessEnv): readonly [EnvMap, string] => {
  const e0 = src.ELAN_HOME;
  const eh = e0 !== undefined && e0 !== "" ? e0 : P.join(homedir(), ".elan");
  const env: EnvMap = {};
  for (const k of sp("PATH LANG LC_ALL SYSTEMROOT WINDIR"))
    if (src[k] !== undefined) env[k] = src[k];
  return [{ ...env, ELAN_TOOLCHAIN: TOOLCHAIN, ELAN_HOME: eh }, eh];
};

export const compileCachedLeanBin = ({
  cache,
  sandboxBin,
  s,
  fs,
  lean,
  env,
  name,
  src,
  timeoutMs,
  opts,
}: {
  readonly cache: InternalDriverCache;
  readonly sandboxBin: string;
  readonly s: Spawner;
  readonly fs: Fs;
  readonly lean: string;
  readonly env: EnvMap;
  readonly name: string;
  readonly src: string;
  readonly timeoutMs: number;
  readonly opts?: {
    readonly guard?: MemGuard;
    readonly extraLeanArgs?: ReadonlyArray<string>;
  };
}) => {
  const k = P.isAbsolute(lean) ? canon(lean) : lean;
  const sr = env.LEAN_SYSROOT ?? "";
  const extraArgs = opts?.extraLeanArgs ?? [];
  const key = `${sandboxBin}|${k}|${sr}|${String(LEAN_THREADS)}|${name}|${Arr.join(extraArgs, "\0")}|${C.sha256Digest(src)}`;
  let keySem = cache.keySems.get(key);
  if (keySem === undefined) {
    keySem = Semaphore.makeUnsafe(1);
    cache.keySems.set(key, keySem);
  }
  return keySem.withPermit(
    Effect.gen(function* () {
      const hit = cache.entries.get(key);
      if (hit !== undefined && isExec(hit[1])) return hit;
      const cacheDir = yield* cache.sem.withPermit(
        Effect.gen(function* () {
          if (cache.dir === "") {
            cache.scope ??= yield* Scope.make();
            const root = yield* fs
              .makeTempDirectoryScoped({ prefix: "ps-dc-" })
              .pipe(Scope.provide(cache.scope));
            cache.dir = registerCacheDir(root);
          }
          return cache.dir;
        })
      );
      let unkept = "";
      yield* Effect.addFinalizer(() =>
        Effect.sync(() => {
          if (unkept !== "") rmSync(unkept, { recursive: true, force: true });
        })
      );
      const d = realpathSync(mkdtempSync(P.join(cacheDir, `${name}-`)));
      unkept = d;
      const srcPath = P.join(d, `${name}.lean`);
      writeFileSync(srcPath, src);
      const lc = P.isAbsolute(lean) ? P.join(P.dirname(k), "leanc") : "";
      let bin = "";
      if (
        process.platform !== "win32" &&
        sr !== "" &&
        existsSync(P.join(sr, "lib/lean")) &&
        isExec(lc)
      ) {
        const [cf, out] = [P.join(d, `${name}.c`), P.join(d, name)];
        const o = { cwd: d, env };
        const a1 = [
          ...leanJ,
          "-Dlinter.all=false",
          ...extraArgs,
          "-R",
          d,
          "-c",
          cf,
          srcPath,
        ];
        const rp = `-Wl,-rpath,${P.join(sr, "lib/lean")}`;
        const a2 = ["-O0", cf, "-o", out, "-lleanshared", rp];
        const b = Effect.andThen(
          execP({
            s,
            c0: k,
            a0: a1,
            o,
            ...(opts?.guard ? { g: opts.guard } : {}),
          }),
          execP({
            s,
            c0: lc,
            a0: a2,
            o,
            ...(opts?.guard ? { g: opts.guard } : {}),
          })
        );
        const r = yield* Effect.result(
          Effect.timeout(b, Duration.millis(timeoutMs))
        );
        if (r._tag === "Success" && pinExec(out)) bin = out;
      }
      const pair: Pair = [d, bin];
      if (bin !== "") {
        cache.entries.set(key, pair);
        unkept = "";
      }
      return pair;
    })
  );
};

export const makeGetDrv = ({
  sem,
  scope,
  drvSrc,
  shared,
}: {
  readonly sem: Semaphore.Semaphore;
  readonly scope: Scope.Scope;
  readonly drvSrc: string;
  readonly shared?: InternalDriverCache | undefined;
}) => {
  const cache = new Map<string, Pair>();
  let root = "";
  return ({
    s,
    fs,
    lean,
    env,
    sandbox: [sandboxed, sandboxBin = ""],
  }: {
    readonly s: Spawner;
    readonly fs: Fs;
    readonly lean: string;
    readonly env: EnvMap;
    readonly sandbox: ActiveSandbox;
  }) =>
    shared !== undefined && sandboxed
      ? compileCachedLeanBin({
          cache: shared,
          sandboxBin,
          s,
          fs,
          lean,
          env,
          name: "d",
          src: drvSrc,
          timeoutMs: 30_000,
        })
      : sem.withPermit(
          Effect.gen(function* () {
            const k = P.isAbsolute(lean) ? canon(lean) : lean;
            const key = `${sandboxBin}|${k}`;
            const hit = cache.get(key);
            if (hit !== undefined && isExec(hit[1])) return hit;
            if (root === "") {
              const r0 = yield* fs
                .makeTempDirectoryScoped({ prefix: "ps-d-" })
                .pipe(Scope.provide(scope));
              root = realpathSync(r0);
            }
            let unkeptDrv = "";
            yield* Effect.addFinalizer(() =>
              Effect.sync(() => {
                if (unkeptDrv !== "")
                  rmSync(unkeptDrv, { recursive: true, force: true });
              })
            );
            const d = realpathSync(mkdtempSync(P.join(root, "d-")));
            unkeptDrv = d;
            yield* fs.writeFileString(P.join(d, "d.lean"), drvSrc);
            const sr = env.LEAN_SYSROOT;
            const lc = P.isAbsolute(lean) ? P.join(P.dirname(k), "leanc") : "";
            let bin = "";
            if (
              process.platform !== "win32" &&
              sr !== undefined &&
              isExec(lc)
            ) {
              const [cf, out] = [P.join(d, "d.c"), P.join(d, "drv")];
              const o = { cwd: d, env };
              const a1 = [
                ...leanJ,
                "-Dlinter.all=false",
                "-R",
                d,
                "-c",
                cf,
                P.join(d, "d.lean"),
              ];
              const rp = `-Wl,-rpath,${P.join(sr, "lib/lean")}`;
              const a2 = ["-O0", cf, "-o", out, "-lleanshared", rp];
              const b = Effect.andThen(
                execP({ s, c0: k, a0: a1, o }),
                execP({ s, c0: lc, a0: a2, o })
              );
              const r = yield* Effect.result(
                Effect.timeout(b, Duration.seconds(30))
              );
              if (r._tag === "Success" && pinExec(out)) bin = out;
            }
            const pair: Pair = [d, bin];
            if (bin !== "") {
              cache.set(key, pair);
              unkeptDrv = "";
            }
            return pair;
          })
        );
};
