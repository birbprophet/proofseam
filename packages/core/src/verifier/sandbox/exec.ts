import { createHash } from "node:crypto";
import {
  accessSync,
  closeSync,
  constants,
  existsSync,
  fstatSync,
  lstatSync,
  openSync,
  readFileSync,
  readSync,
  realpathSync,
} from "node:fs";
import * as P from "node:path";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import { ChildProcess } from "effect/process";
import type * as CPS from "effect/process/ChildProcessSpawner";
import * as Result from "effect/Result";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import {
  capKilled,
  guardCommand,
  memCapError,
  type MemGuard,
  watchTree,
} from "../../mem.ts";
import { MIN_ENV, sandboxEnvironment } from "../../sandbox-env.ts";
import { bindAround } from "../../staged-exec.ts";
import {
  type Args,
  canon,
  type EnvMap,
  fail,
  mkErr,
  mkSet,
  type ProcO,
  safe,
  safeKey,
  type SandboxSpec,
  sp,
  type Spawner,
  toErr,
  under,
  type VerifierError,
} from "../types.ts";

const LIN_SYS = sp("/usr /lib /lib64 /bin /sbin");
const BW_F = sp(
  "--unshare-all --unshare-user --disable-userns --cap-drop ALL --die-with-parent --new-session --proc /proc --dev /dev --tmpfs /tmp --ro-bind /usr /usr"
);
const L_RO = sp(
  "/lib /lib64 /bin /sbin /etc/ld.so.cache /etc/ld.so.conf /etc/ld.so.conf.d /etc/localtime /etc/alternatives /sys/devices/system/cpu"
);
export const BW_HEAD = [
  ...BW_F,
  ...Arr.flatMap(L_RO, (p) => ["--ro-bind-try", p, p]),
];
const MAC_RD =
  '(literal "/") (literal "/dev/null") (literal "/dev/urandom") (literal "/dev/random") (literal "/dev/zero") (literal "/dev/dtracehelper") (subpath "/usr/lib") (subpath "/usr/share") (subpath "/System/Library") (subpath "/System/Cryptexes") (subpath "/Library/Apple") (subpath "/private/var/db/dyld") (subpath "/private/etc/localtime")';
const MAC_SYS =
  '(sysctl-name-prefix "hw.") (sysctl-name-prefix "machdep.") (sysctl-name-prefix "kern.os") (sysctl-name "kern.hostname") (sysctl-name "kern.maxproc") (sysctl-name "kern.ngroups") (sysctl-name "kern.usrstack") (sysctl-name "kern.usrstack64") (sysctl-name "kern.secure_kernel") (sysctl-name "vm.pagesize")';
const MAC_ANC = sp(
  "/dev /usr /System /Library /private /private/var /private/var/db /private/etc"
);
export const MAC_PRE = `(version 1)\n(deny default)\n(deny network*)\n(allow sysctl-read)\n(allow file-read-metadata)\n(allow file-read* ${MAC_RD} (literal "/usr/bin/true"))\n(allow process-exec (literal "/usr/bin/true"))`;

interface PinnedExec {
  readonly path: string;
  readonly sha256: C.Sha256Digest | undefined;
}
const EXEC_PINS = new Map<string, C.Sha256Digest>();
const STAGED_EXECS = new WeakMap<Args, PinnedExec>();
const STAGED_FD = 3;
const bindRoot = (i: { readonly root: string; readonly command: string }) => {
  if (i.root === i.command || !under({ r: i.root, t: i.command }))
    return ["--ro-bind", i.root, i.root];
  return bindAround({ ...i, target: i.root, bind: () => "--ro-bind" });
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
export const stageExec = ({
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
    a.push(rw ? "--bind" : "--ro-bind", stg, stg, "--chdir", stg);
    const env = mkSbEnv({ e: e0, s: stg, t: "/tmp", extraLeanPaths: xLp });
    a.push(
      ...sandboxEnvironment({
        env,
        validate: (k, v) => {
          safeKey(k);
          safe({ v });
        },
      })
    );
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

const SILENT_CRASH_SIGNALS = new Set<string>([
  "SIGILL",
  "SIGABRT",
  "SIGBUS",
  "SIGFPE",
  "SIGSEGV",
]);
const SILENT_CRASH_EXIT_CODES = new Set<number>([132, 134, 135, 136, 139]);
export const CHECKER_CRASH_MAX_RETRIES = 3;

const formatExitStatus = (status: CPS.ExitStatus): string =>
  status._tag === "Signaled"
    ? `Signaled (${status.signal})`
    : `Exited (code ${String(Number(status.code))})`;

const isSilentCrashStatus = (status: CPS.ExitStatus): boolean =>
  status._tag === "Signaled"
    ? SILENT_CRASH_SIGNALS.has(status.signal)
    : SILENT_CRASH_EXIT_CODES.has(Number(status.code));

export const execP = (
  input: Parameters<typeof execRaw>[0] & {
    readonly retrySilentCrash?: number | undefined;
  }
) =>
  Effect.gen(function* () {
    const raw = input.retrySilentCrash ?? 0;
    const retries = Number.isSafeInteger(raw) && raw > 0 ? raw : 0;
    for (let attempt = 0; ; attempt += 1) {
      const { out, err, status } = yield* execRaw(input);
      if (status._tag === "Exited" && Number(status.code) === 0)
        return { out, err };
      const text: string = Str.trim(`${out}\n${err}`);
      if (text !== "") return yield* Effect.fail(text);
      if (attempt < retries && isSilentCrashStatus(status)) continue;
      return yield* Effect.fail(formatExitStatus(status));
    }
  });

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
  const reject = (msg: string, code: "invalid-input" | "process-failed") =>
    Result.fail(mkErr({ m: "", msg, code }));
  if (raw === "" || raw === "." || raw === ".." || /[\0\r\n]/.test(raw))
    return reject("Invalid executable command", "invalid-input");
  if (P.isAbsolute(raw)) return verifyExecCandidate(raw);
  if (Str.includes("/")(raw) || Str.includes("\\")(raw))
    return reject(`Executable path must be absolute: ${raw}`, "invalid-input");
  const spVal = i.searchPath;
  if (spVal === undefined || spVal === "")
    return reject(
      `Missing searchPath for executable: ${raw}`,
      "process-failed"
    );
  for (const dir of Str.split(P.delimiter)(spVal)) {
    if (dir === "" || !P.isAbsolute(dir) || /[\0\r\n]/.test(dir)) continue;
    const hit = verifyExecCandidate(P.join(dir, raw));
    if (Result.isSuccess(hit)) return hit;
  }
  return reject(`Executable unavailable: ${raw}`, "process-failed");
};

export const pinExec = (command: string) =>
  Result.isSuccess(resolveExecutableIdentity({ command }));
