import { Buffer } from "node:buffer";
import { randomBytes } from "node:crypto";
import * as fs from "node:fs";
import fsp from "node:fs/promises";
import { homedir } from "node:os";
import {
  basename,
  delimiter,
  dirname,
  isAbsolute,
  join,
  relative,
  resolve,
  sep,
} from "node:path";

import * as NodeChildProcessSpawner from "@effect/platform-node/NodeChildProcessSpawner";
import * as NodeFileSystem from "@effect/platform-node/NodeFileSystem";
import * as NodePath from "@effect/platform-node/NodePath";
import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as Def from "effect/Deferred";
import * as E from "effect/Effect";
import { dual } from "effect/Function";
import * as Layer from "effect/Layer";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import type * as PE from "effect/PlatformError";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as Rec from "effect/Record";
import * as Ref from "effect/Ref";
import * as R from "effect/Result";
import * as Schedule from "effect/Schedule";
import * as S from "effect/Schema";
import * as Scope from "effect/Scope";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import { parseStrictJson } from "../contract/index.ts";
import {
  bindAround,
  fillStage,
  isBelow,
  isFillable,
  packStage,
  pinnedIdentity,
  readStagedExec,
  resolveStagedExec,
  stageArgs,
  type StagedExec,
  type StagedExecError,
  type StagedIdentity,
  stageInput,
  type StagePlan,
  splitAliased,
} from "../staged-exec.ts";
import { toolDirs } from "../tool-path.ts";

export type RecVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | Date
  | ReadonlyArray<RecVal>
  | { readonly [key: string]: RecVal };

export const isRec = (v: unknown): v is Record<string, RecVal> =>
  typeof v === "object" && v !== null && !A.isArray(v);
export const errMsg = (e: unknown): string =>
  e instanceof Error ? e.message : String(e);
export const byKey = <K extends string>(k: K) =>
  Order.mapInput(Order.String, (x: Readonly<Record<K, string>>) => x[k]);
export const sortedUnique = (xs: Iterable<string>) =>
  A.sort(A.dedupe(A.fromIterable(xs)), Order.String);
export const lst = (p: string) => fs.lstatSync(p, { throwIfNoEntry: false });
export const realOf = (p: string) =>
  R.getOrUndefined(R.try(() => fs.realpathSync(p)));

export const within: {
  (p: string): (root: string) => boolean;
  (root: string, p: string): boolean;
} = dual(2, (root: string, p: string) => {
  const rel = relative(root, p);
  if (rel === "") return true;
  return rel !== ".." && !Str.startsWith(`..${sep}`)(rel) && !isAbsolute(rel);
});

export const linkedComponent: {
  (rel: string): (base: string) => string | undefined;
  (base: string, rel: string): string | undefined;
} = dual(2, (base: string, rel: string) => {
  let cur = base;
  const seen: Array<string> = [];
  for (const seg of A.filter(Str.split(sep)(rel), Boolean)) {
    cur = join(cur, seg);
    seen.push(seg);
    if (lst(cur)?.isSymbolicLink() === true) return A.join(seen, "/");
  }
  return undefined;
});

export const OPEN_FLAGS =
  fs.constants.O_RDONLY |
  fs.constants.O_NOFOLLOW |
  ("O_NONBLOCK" in fs.constants ? fs.constants.O_NONBLOCK : 0);

const ENV_ALLOW = [
  "HOME",
  "TMPDIR",
  "ELAN_HOME",
  "RUSTUP_HOME",
  "CARGO_HOME",
  "LANG",
  "LC_ALL",
  "SYSTEMROOT",
  "TEMP",
  "TMP",
] as const;

export const sanitizedEnv = (
  extra: Record<string, string> = {}
): NodeJS.ProcessEnv => {
  const src: NodeJS.ProcessEnv = { ...process.env };
  const out: NodeJS.ProcessEnv = {};
  for (const k of ENV_ALLOW) if (src[k] !== undefined) out[k] = src[k];
  const home = out["HOME"] ?? homedir();
  const elan = join(out["ELAN_HOME"] ?? join(home, ".elan"), "bin");
  const cargo = join(out["CARGO_HOME"] ?? join(home, ".cargo"), "bin");
  out.HOME = home;
  out.PATH =
    `${elan}${delimiter}${cargo}${delimiter}${src["PATH"] ?? "/usr/bin:/bin"}`;
  return { ...out, ...extra };
};

const MAX_BUF = 16 * 1024 * 1024;
const LIVE_CLOCK = Clock.Clock.defaultValue();
const SPAWN_CTX = E.runSync(
  E.cached(
    E.uninterruptible(
      E.suspend(() =>
        Layer.buildWithScope(
          NodeChildProcessSpawner.layer.pipe(
            Layer.provide(Layer.mergeAll(NodeFileSystem.layer, NodePath.layer))
          ),
          Scope.makeUnsafe()
        )
      )
    )
  )
);

export interface EphemeralStagedFile {
  readonly path: string;
  readonly data: string | Uint8Array;
}

class StageIoError extends S.TaggedError<
  StageIoError,
  { readonly brand: unique symbol }
>()("StageIoError", { path: S.String, message: S.String }) {}

const sErr = (path: string) => (c: unknown) =>
  StageIoError.make({ path, message: errMsg(c) });
const noop = () => undefined;
const mkDir = (d: string) =>
  E.tryPromise({
    try: () => fsp.mkdir(d, { recursive: true }),
    catch: sErr(d),
  }).pipe(E.asVoid);
const writeEx = (f: EphemeralStagedFile) =>
  E.acquireUseRelease(
    E.tryPromise({ try: () => fsp.open(f.path, "wx"), catch: sErr(f.path) }),
    (h) =>
      E.tryPromise({ try: () => h.writeFile(f.data), catch: sErr(f.path) }),
    (h) =>
      E.tryPromise({ try: () => h.close(), catch: sErr(f.path) }).pipe(
        E.orElseSucceed(noop)
      )
  );

export const writeStagedFile = (f: EphemeralStagedFile): E.Effect<boolean> =>
  mkDir(dirname(f.path)).pipe(
    E.andThen(writeEx(f)),
    E.as(true),
    E.catchTag("StageIoError", () => E.succeed(false))
  );

export const stageEphemeralFiles = (arg: {
  readonly files: ReadonlyArray<EphemeralStagedFile>;
  readonly concurrency?: number;
}): E.Effect<boolean> => {
  if (arg.files.length === 0) return E.succeed(true);
  const paths = A.map(arg.files, (f) => f.path);
  if (new Set(paths).size !== paths.length) return E.succeed(false);
  const concurrency = arg.concurrency ?? 8;
  const dirs = A.dedupe(A.map(arg.files, (f) => dirname(f.path)));
  return E.forEach(dirs, mkDir, { concurrency, discard: true }).pipe(
    E.andThen(E.forEach(arg.files, writeEx, { concurrency, discard: true })),
    E.as(true),
    E.catchTag("StageIoError", () => E.succeed(false))
  );
};

export const writeAtomicFile = (arg: {
  readonly path: string;
  readonly data: string | Buffer;
}) => {
  const { path, data } = arg;
  const tmp = join(
    dirname(path),
    `.${basename(path)}.${randomBytes(16).toString("hex")}.tmp`
  );
  const buf = typeof data === "string" ? Buffer.from(data) : data;
  return E.gen(function* () {
    yield* E.try(() => fs.mkdirSync(dirname(path), { recursive: true }));
    const fd = yield* E.try(() => fs.openSync(tmp, "wx"));
    yield* E.try(() => {
      for (let off = 0; off < buf.byteLength;) {
        const n = fs.writeSync(fd, buf, off, buf.byteLength - off, null);
        if (n === 0) throw new Error("short write");
        off += n;
      }
      fs.fsyncSync(fd);
    }).pipe(
      E.ensuring(E.try(() => fs.closeSync(fd)).pipe(E.orElseSucceed(noop)))
    );
    yield* E.try(() => fs.renameSync(tmp, path));
    return true;
  }).pipe(
    E.orElseSucceed(() => false),
    E.ensuring(E.sync(() => fs.rmSync(tmp, { force: true })))
  );
};

type ProcEnvMode = "sanitized" | "inherit";
export class ProcExecError extends S.TaggedError<
  ProcExecError,
  { readonly brand: unique symbol }
>()("ProcExecError", {
  message: S.String,
  cause: S.optionalKey(S.Unknown),
  timedOut: S.optionalKey(S.Boolean),
  timeoutKind: S.optionalKey(S.Literals(["none", "stalled", "hard_ceiling"])),
  progressEvents: S.optionalKey(S.Int),
  partialStdout: S.optionalKey(S.String),
  partialStderr: S.optionalKey(S.String),
  truncated: S.optionalKey(S.Boolean),
  overflowStream: S.optionalKey(S.Literals(["stdout", "stderr"])),
  signal: S.optionalKey(S.String),
  leftoverChildren: S.optionalKey(S.Boolean),
}) {}

export class UnstartedError extends S.TaggedError<
  UnstartedError,
  { readonly brand: unique symbol }
>()("UnstartedError", {
  message: S.String,
  cause: S.optionalKey(S.Unknown),
}) {}

export interface ProcInput {
  readonly cmd: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
  readonly env?: Record<string, string>;
  readonly envMode?: ProcEnvMode;
  readonly input?: string;
  readonly timeoutMs?: number;
  readonly stallTimeoutMs?: number | undefined;
  readonly maxTimeoutMs?: number | undefined;
  readonly pollIntervalMs?: number | undefined;
  readonly maxStdoutBytes?: number | undefined;
  readonly maxStderrBytes?: number | undefined;
  readonly rejectLeftoverChildren?: boolean | undefined;
  readonly onProgress?: ((bytes: number) => E.Effect<void>) | undefined;
  readonly onStdoutChunk?: ((chunk: Uint8Array) => void) | undefined;
  readonly onStderrChunk?: ((chunk: Uint8Array) => void) | undefined;
  readonly identity?: "pinned" | "fresh";
}
export interface ProcResult {
  readonly code: number;
  readonly stdout: string;
  readonly stderr: string;
  readonly timedOut?: boolean | undefined;
  readonly timeoutKind?: "none" | "stalled" | "hard_ceiling" | undefined;
  readonly progressEvents?: number | undefined;
}

const fmtSpawn = (cmd: string, err: PE.PlatformError): string => {
  let msg = err.message;
  if (err.cause instanceof Error) msg = err.cause.message;
  else if (typeof err.cause === "string") msg = err.cause;
  const det =
    Str.includes(err.message)(msg) || err.message.length === 0
      ? msg
      : `${err.message}: ${msg}`;
  return `Command failed to spawn: ${cmd}: ${det}`;
};

const readStream = (
  s: Stream.Stream<Uint8Array, PE.PlatformError>,
  label: "stdout" | "stderr",
  cmd: string,
  onProgress?: (bytes: number) => E.Effect<void>,
  onText?: (chunk: string) => void,
  onChunk?: (chunk: Uint8Array) => void,
  maxBytes?: number
) =>
  E.suspend(() => {
    let total = 0;
    const limit = maxBytes ?? MAX_BUF;
    return s.pipe(
      Stream.mapError((err) =>
        ProcExecError.make({ message: err.message, cause: err })
      ),
      Stream.tap((c) => {
        total += c.byteLength;
        if (total > limit)
          return E.fail(
            ProcExecError.make({
              message: `${label} maxBuffer length exceeded: ${cmd}`,
              truncated: true,
              overflowStream: label,
            })
          );
        if (onChunk !== undefined) onChunk(c);
        return onProgress !== undefined ? onProgress(c.byteLength) : E.void;
      }),
      Stream.decodeText(),
      Stream.tap((text) =>
        onText === undefined ? E.void : E.sync(() => onText(text))
      ),
      Stream.mkString
    );
  });

const groupAlive = (pgid: number): boolean =>
  R.match(
    R.try(() => process.kill(-pgid, 0)),
    {
      onSuccess: () => true,
      onFailure: (e) => (isRec(e) ? e["code"] : undefined) === "EPERM",
    }
  );
const stopProcessGroup = (pgid: number) =>
  E.gen(function* () {
    R.try(() => process.kill(-pgid, "SIGTERM"));
    yield* E.sleep(50);
    if (groupAlive(pgid)) R.try(() => process.kill(-pgid, "SIGKILL"));
    yield* E.sleep(20);
  });

const procEnv = (mode?: ProcEnvMode, env?: Record<string, string>) => {
  if (mode !== "inherit") return sanitizedEnv(env);
  return env === undefined ? { ...process.env } : { ...process.env, ...env };
};

const BWRAP = "/usr/bin/bwrap";
const EXEC_FD = 3;
const ARGS_FD = 4;
const INFO_FD = 5;
const STATUS_FD = 6;
const RELAUNCH_LIMIT = 8;
const FILL_POLL_MS = 2;
const DIAGNOSTIC_LIMIT_MS = 1000;
const STAGE_LIMIT_MS = 30_000;
const SETUP_LIMIT_MS = STAGE_LIMIT_MS / 3;
const CROWD_LIMIT = 256;
const HOST_ALIAS = "/.proofseam-host";
const BOUND_DIR = "/.proofseam-bound";
const SYSTEM_ROOTS = ["/usr", "/lib", "/lib64", "/bin", "/sbin"];
const bindHost = (path: string) => (path === "/dev" ? "--dev-bind" : "--bind");

const isStr = (v: string | undefined): v is string => v !== undefined;
const isRunnable = (path: string) =>
  R.isSuccess(R.try(() => fs.accessSync(path, fs.constants.X_OK))) &&
  fs.statSync(path, { throwIfNoEntry: false })?.isFile() === true;
const locateCommand = (i: ProcInput, env: NodeJS.ProcessEnv) => {
  const cwd = resolve(i.cwd);
  if (Str.includes("/")(i.cmd)) return resolve(cwd, i.cmd);
  const dirs = toolDirs({ ...env, PATH: env["PATH"] ?? "/usr/bin:/bin" });
  return Option.getOrElse(
    A.findFirst(
      A.map(dirs, (d) => resolve(cwd, d, i.cmd)),
      isRunnable
    ),
    () => i.cmd
  );
};
const readCommand = (
  i: ProcInput,
  path: string
): R.Result<StagedExec, StagedExecError> =>
  i.identity === "fresh"
    ? resolveStagedExec(path)
    : R.flatMap(pinnedIdentity(path), (known) =>
        known === undefined ? resolveStagedExec(path) : readStagedExec(known)
      );

interface StagePin {
  readonly path: string;
  readonly identity: StagedIdentity;
}
interface StageRequest {
  readonly input: ProcInput;
  readonly env: NodeJS.ProcessEnv;
  readonly pin?: StagePin | undefined;
}
export const stagePlan = ({
  input,
  env,
  path,
  target,
}: StageRequest & {
  readonly path: string;
  readonly target: string;
}): StagePlan => {
  const cwd = resolve(input.cwd);
  const mentions = A.join(
    [cwd, input.cwd, ...input.args, ...A.filter(Rec.values(env), isStr)],
    "\n"
  );
  const system = A.some(SYSTEM_ROOTS, (root) =>
    isBelow({ root, path: target })
  );
  const top = `/${Str.split("/")(target)[1] ?? ""}`;
  const inTmp = isBelow({ root: "/tmp", path: target });
  const above = dirname(target);
  const sealed =
    inTmp && above !== "/tmp"
      ? A.join(A.take(Str.split("/")(above), 3), "/")
      : undefined;
  const host = bindAround({
    root: "/",
    target: "/",
    command: system ? top : target,
    bind: bindHost,
    crowded: { limit: CROWD_LIMIT, alias: HOST_ALIAS, mentions },
  });
  const { kept, links } = splitAliased({ host, alias: HOST_ALIAS });
  return {
    setup: [
      "--die-with-parent",
      "--json-status-fd",
      String(STATUS_FD),
      ...(inTmp ? ["--perms", "1777", "--tmpfs", "/tmp"] : []),
      ...(sealed === undefined ? [] : ["--tmpfs", sealed]),
      ...A.flatten(kept),
      "--dir",
      BOUND_DIR,
      ...(system ? [bindHost(top), top, top] : []),
    ],
    links,
    seal: [
      ...stageArgs({ fd: EXEC_FD, target }),
      ...(sealed === undefined ? [] : ["--remount-ro", sealed]),
      "--chdir",
      cwd,
      ...(path === target ? [] : ["--argv0", input.cmd]),
    ],
    run: [target, ...input.args],
  };
};
export const stageProc = ({ input, env, pin }: StageRequest) => {
  const path = pin?.path ?? locateCommand(input, env);
  const exec =
    pin === undefined ? readCommand(input, path) : readStagedExec(pin.identity);
  return R.flatMap(exec, ({ path: target, sha256, bytes }) =>
    R.map(
      packStage({
        plan: stagePlan({ input, env, path, target }),
        path: target,
        argsFd: ARGS_FD,
        infoFd: INFO_FD,
      }),
      (packed) => ({
        ...packed,
        bytes,
        pin: { path, identity: { path: target, sha256 } },
      })
    )
  );
};

const NamespaceId = S.optionalKey(S.Int);
const ChildInfo = S.Struct({
  "child-pid": S.Int.check(S.isGreaterThanOrEqualTo(1)),
  "cgroup-namespace": NamespaceId,
  "ipc-namespace": NamespaceId,
  "mnt-namespace": NamespaceId,
  "net-namespace": NamespaceId,
  "pid-namespace": NamespaceId,
  "uts-namespace": NamespaceId,
});
const ExitInfo = S.Struct({
  "exit-code": S.Int.check(S.isBetween({ minimum: 0, maximum: 255 })),
});
const RECORD_VALUE = /:\s*(?<value>[^\s,}]*)/gu;
const EXACT_NATURAL = /^(?:0|[1-9][0-9]*)$/u;
const readRecord = <A, I>(schema: S.Codec<A, I>, text: string) =>
  R.mapError(parseStrictJson(text), (e) => `invalid JSON: ${e.message}`).pipe(
    R.flatMap(S.decodeUnknownResult(schema, { onExcessProperty: "error" })),
    R.filterOrFail(
      () =>
        A.every(A.fromIterable(Str.matchAll(RECORD_VALUE)(text)), (found) =>
          EXACT_NATURAL.test(found.groups?.["value"] ?? "")
        ),
      () => "a value is not an exact natural number"
    )
  );
type BwrapStatus =
  | "silent"
  | "forked"
  | "malformed"
  | { readonly code: number };
export const readStatus = (text: string): BwrapStatus => {
  if (text === "") return "silent";
  const [child, exit, ...rest] = Str.split("\n")(text);
  if (exit === undefined || R.isFailure(readRecord(ChildInfo, child)))
    return "malformed";
  if (exit === "" && rest.length === 0) return "forked";
  const code = readRecord(ExitInfo, exit);
  return R.isSuccess(code) && rest.length === 1 && rest[0] === ""
    ? { code: code.success["exit-code"] }
    : "malformed";
};
const fillError = (cmd: string) => (cause: unknown) =>
  ProcExecError.make({
    message: `Command failed to spawn: ${cmd}: cannot fill its staged view: ${errMsg(cause)}`,
    cause,
  });
const LOST_VIEW = {
  unreported: "bwrap did not report its process",
  gone: "bwrap stopped before its view was ready",
  late: "bwrap did not make its view ready in time",
} as const;
export const fillView = (i: {
  readonly cmd: string;
  readonly h: ChildProcessSpawner.ChildProcessHandle;
  readonly links: StagePlan["links"];
  readonly limitMs?: number;
  readonly forked?: E.Effect<string>;
}) =>
  E.gen(function* () {
    const info = yield* (
      i.forked ??
      i.h.getOutputFd(INFO_FD).pipe(Stream.decodeText(), Stream.mkString)
    );
    if (info === "") return yield* E.fail(LOST_VIEW.unreported);
    const { "child-pid": pid } = yield* E.fromResult(
      readRecord(ChildInfo, info)
    );
    const view = `/proc/${String(pid)}/root/newroot`;
    const state = E.gen(function* () {
      if (
        R.getOrElse(
          R.try(() =>
            i.forked === undefined
              ? isFillable(view)
              : lst(`${view}${BOUND_DIR}`)?.isDirectory() === true
          ),
          () => false
        )
      )
        return "held" as const;
      return (yield* i.h.isRunning) ? ("waiting" as const) : ("gone" as const);
    });
    const reached = yield* state.pipe(
      E.repeat({
        until: (now) => now !== "waiting",
        schedule: Schedule.spaced(FILL_POLL_MS),
      })
    );
    if (reached !== "held") return yield* E.fail(LOST_VIEW.gone);
    if (i.forked !== undefined) return;
    yield* E.acquireUseRelease(
      E.try(() => fs.openSync(view, OPEN_FLAGS)),
      (fd) =>
        E.try(() =>
          fillStage({ root: `/proc/self/fd/${String(fd)}`, links: i.links })
        ),
      (fd) => E.sync(() => fs.closeSync(fd))
    );
  }).pipe(
    E.timeoutOrElse({
      duration: i.limitMs ?? SETUP_LIMIT_MS,
      orElse: () => E.fail(LOST_VIEW.late),
    }),
    E.mapError(fillError(i.cmd))
  );

const fmtStage = (cmd: string, err: PE.PlatformError): string =>
  `Command failed to spawn: ${cmd}: cannot start ${BWRAP} to stage it: ${err.cause instanceof Error ? err.cause.message : err.reason._tag}`;

export const relaunchUnstarted = <A, R>(
  launch: E.Effect<A, ProcExecError | UnstartedError, R>
): E.Effect<A, ProcExecError, R> =>
  launch.pipe(
    E.retry({
      times: RELAUNCH_LIMIT,
      while: (e) => e._tag === "UnstartedError",
    }),
    E.catchTag("UnstartedError", (cause) =>
      E.fail(ProcExecError.make({ message: cause.message, cause }))
    )
  );

const spawnProc = (
  i: ProcInput,
  run: {
    readonly staged: Def.Deferred<void>;
    pin?: StagePin;
    readonly partial?: { stdout: string; stderr: string };
  }
) =>
  E.gen(function* () {
    const env = procEnv(i.envMode, i.env);
    const mapErr = E.mapError((e: PE.PlatformError) =>
      ProcExecError.make({
        message: (process.platform === "linux" ? fmtStage : fmtSpawn)(i.cmd, e),
        cause: e,
      })
    );
    const call =
      process.platform === "linux"
        ? yield* E.fromResult(stageProc({ input: i, env, pin: run.pin })).pipe(
            E.mapError((e) =>
              ProcExecError.make({
                message: `Command failed to spawn: ${i.cmd}: ${e.message}`,
                cause: e,
              })
            )
          )
        : undefined;
    if (call !== undefined) run.pin = call.pin;
    const ready = Def.succeed(run.staged, undefined);
    if (call === undefined) yield* ready;
    const sp = yield* ChildProcessSpawner.ChildProcessSpawner;
    const stdin =
      i.input === undefined
        ? ("ignore" as const)
        : {
            stream: Stream.make(Buffer.from(i.input, "utf8")),
            endOnDone: true,
          };
    const [file, args] =
      call === undefined ? [i.cmd, i.args] : [BWRAP, call.args];
    const input = call === undefined ? undefined : stageInput(call.bytes);
    const links = call?.links ?? [];
    const filled = Def.makeUnsafe<void>();
    const cmd = ChildProcess.make(file, [...args], {
      cwd: i.cwd,
      env,
      extendEnv: false,
      detached: process.platform !== "win32",
      windowsHide: true,
      killSignal: "SIGTERM",
      forceKillAfter: "150 millis",
      stdin,
      stdout: "pipe",
      stderr: "pipe",
      ...(call === undefined || input === undefined
        ? {}
        : {
            additionalFds: {
              [`fd${EXEC_FD}`]: {
                ...input,
                stream: Stream.fromEffectDrain(Def.await(filled)).pipe(
                  Stream.concat(input.stream),
                  Stream.onEnd(ready)
                ),
              },
              [`fd${ARGS_FD}`]: stageInput(call.data),
              [`fd${STATUS_FD}`]: { type: "output" as const },
              ...(links.length === 0
                ? {}
                : { [`fd${INFO_FD}`]: { type: "output" as const } }),
            },
          }),
    });
    const h = yield* sp.spawn(cmd).pipe(mapErr);
    const printed = Def.makeUnsafe<string>();
    const forked = Def.makeUnsafe<string>();
    const reported = Def.makeUnsafe<string>();
    const fill =
      call === undefined
        ? E.void
        : fillView({
            cmd: i.cmd,
            h,
            links,
            ...(links.length === 0 ? { forked: Def.await(forked) } : {}),
          }).pipe(
            E.andThen(Def.succeed(filled, undefined)),
            E.catch((e) =>
              E.gen(function* () {
                const settled = (d: Def.Deferred<string>) =>
                  Def.await(d).pipe(E.timeoutOption(DIAGNOSTIC_LIMIT_MS));
                const text = yield* settled(printed);
                const seen = yield* settled(reported).pipe(
                  E.map(Option.map(readStatus))
                );
                const exit = yield* h.exitStatus.pipe(
                  E.timeoutOption(DIAGNOSTIC_LIMIT_MS),
                  E.orElseSucceed(() => Option.none())
                );
                const exited =
                  Option.isSome(exit) &&
                  (e.cause === LOST_VIEW.gone ||
                    e.cause === LOST_VIEW.unreported);
                const unstarted =
                  exited &&
                  Option.isSome(seen) &&
                  (seen.value === "silent" || seen.value === "forked");
                return yield* (unstarted ? UnstartedError : ProcExecError).make(
                  {
                    message: `${e.message}: ${Str.trim(Option.getOrElse(text, () => ""))}`,
                    cause: e,
                  }
                );
              })
            )
          );
    const report =
      call === undefined
        ? E.void
        : E.suspend(() => {
            let text = "";
            return h.getOutputFd(STATUS_FD).pipe(
              Stream.decodeText(),
              Stream.runForEach((part) => {
                text += part;
                const [head, rest] = Str.split("\n")(text);
                return rest === undefined ? E.void : Def.succeed(forked, head);
              }),
              mapErr,
              E.andThen(E.suspend(() => Def.succeed(forked, text))),
              E.andThen(E.suspend(() => Def.succeed(reported, text)))
            );
          });
    const partial = run.partial;
    const [stdout, stderr, status] = yield* E.all(
      [
        readStream(
          h.stdout,
          "stdout",
          i.cmd,
          i.onProgress,
          partial === undefined
            ? undefined
            : (t) => {
                partial.stdout += t;
              },
          i.onStdoutChunk,
          i.maxStdoutBytes
        ),
        readStream(
          h.stderr,
          "stderr",
          i.cmd,
          i.onProgress,
          partial === undefined
            ? undefined
            : (t) => {
                partial.stderr += t;
              },
          i.onStderrChunk,
          i.maxStderrBytes
        ).pipe(E.tap((text) => Def.succeed(printed, text))),
        h.exitStatus.pipe(mapErr),
        report,
        fill,
      ],
      { concurrency: 5 }
    );
    if (status._tag === "Signaled")
      return yield* ProcExecError.make({
        message: `Command terminated by signal ${status.signal}: ${i.cmd}`,
        signal: String(status.signal),
      });
    const code = Number(status.code);
    if (call !== undefined) {
      const seen = yield* E.map(Def.await(reported), readStatus);
      if (typeof seen === "string" || seen.code !== code)
        return yield* ProcExecError.make({
          message: `Command failed to spawn: ${i.cmd}: bwrap did not confirm its exit: ${Str.trim(stderr)}`,
        });
    }
    const pgid = Number(h.pid);
    if (
      i.rejectLeftoverChildren === true &&
      process.platform !== "win32" &&
      Number.isInteger(pgid) &&
      pgid > 1 &&
      groupAlive(pgid)
    ) {
      yield* stopProcessGroup(pgid);
      return yield* ProcExecError.make({
        message: `Command left child process running: ${i.cmd}`,
        leftoverChildren: true,
        partialStdout: stdout,
        partialStderr: stderr,
      });
    }
    return { code, stdout, stderr };
  }).pipe(E.scoped);

const nanosToMs = (delta: bigint): number =>
  delta <= 0n ? 0 : Number(delta / 1_000_000n);

export const launchProc = (i: ProcInput) =>
  E.gen(function* () {
    const ms = i.timeoutMs ?? 90_000;
    if (
      i.stallTimeoutMs !== undefined &&
      i.maxTimeoutMs !== undefined &&
      i.stallTimeoutMs > i.maxTimeoutMs
    )
      return yield* ProcExecError.make({
        message: `Invalid maxTimeoutMs: ${String(i.maxTimeoutMs)} must be >= stallTimeoutMs ${String(i.stallTimeoutMs)}`,
      });
    const useWatchdog =
      i.stallTimeoutMs !== undefined || i.maxTimeoutMs !== undefined;
    const staged = Def.makeUnsafe<void>();
    const partial = { stdout: "", stderr: "" };
    if (!useWatchdog) {
      if (!Number.isFinite(ms) || ms <= 0)
        return yield* ProcExecError.make({
          message: `Invalid timeoutMs: ${String(ms)}`,
        });
      const expired = Def.await(staged).pipe(
        E.timeoutOption(STAGE_LIMIT_MS),
        E.andThen(E.sleep(ms)),
        E.andThen(
          E.failSync(() =>
            ProcExecError.make({
              message: `Command timed out after ${String(ms)}ms: ${i.cmd}`,
              timedOut: true,
              timeoutKind: "hard_ceiling",
              ...(partial.stdout !== ""
                ? { partialStdout: partial.stdout }
                : {}),
              ...(partial.stderr !== ""
                ? { partialStderr: partial.stderr }
                : {}),
            })
          )
        )
      );
      return yield* E.raceFirst(
        relaunchUnstarted(spawnProc(i, { staged, partial })),
        expired
      );
    }
    const maxMs = i.maxTimeoutMs ?? ms;
    const stallMs = Math.min(i.stallTimeoutMs ?? ms, maxMs);
    if (
      !Number.isFinite(maxMs) ||
      maxMs <= 0 ||
      !Number.isFinite(stallMs) ||
      stallMs <= 0
    )
      return yield* ProcExecError.make({
        message: `Invalid timeout limits: stallTimeoutMs=${String(i.stallTimeoutMs)} maxTimeoutMs=${String(maxMs)}`,
      });
    const pollMs = Num.clamp(
      Math.floor(i.pollIntervalMs ?? Math.min(stallMs, maxMs, 25)),
      { minimum: 1, maximum: 250 }
    );
    const startRef = yield* Ref.make<bigint | null>(null);
    const lastRef = yield* Ref.make<bigint | null>(null);
    const countRef = yield* Ref.make(0);
    const recordProgress = (bytes: number) =>
      E.gen(function* () {
        const now = yield* Clock.monotonicTimeNanos;
        yield* Ref.set(lastRef, now);
        yield* Ref.update(countRef, Num.increment);
        if (i.onProgress !== undefined) yield* i.onProgress(bytes);
      });
    const expired = E.gen(function* () {
      yield* Def.await(staged).pipe(E.timeoutOption(STAGE_LIMIT_MS));
      const start = yield* Clock.monotonicTimeNanos;
      yield* Ref.set(startRef, start);
      yield* Ref.update(lastRef, (cur) => cur ?? start);
      const loop = E.suspend((): E.Effect<never, ProcExecError> =>
        E.gen(function* () {
          const now = yield* Clock.monotonicTimeNanos;
          const elapsed = nanosToMs(now - start);
          const last = (yield* Ref.get(lastRef)) ?? start;
          const idle = nanosToMs(now - last);
          const progressEvents = yield* Ref.get(countRef);
          if (elapsed >= maxMs)
            return yield* ProcExecError.make({
              message: `Command timed out (hard_ceiling) after ${String(maxMs)}ms: ${i.cmd}`,
              timedOut: true,
              timeoutKind: "hard_ceiling",
              progressEvents,
              ...(partial.stdout !== ""
                ? { partialStdout: partial.stdout }
                : {}),
              ...(partial.stderr !== ""
                ? { partialStderr: partial.stderr }
                : {}),
            });
          if (idle >= stallMs)
            return yield* ProcExecError.make({
              message: `Command timed out (stalled) after ${String(stallMs)}ms without progress: ${i.cmd}`,
              timedOut: true,
              timeoutKind: "stalled",
              progressEvents,
              ...(partial.stdout !== ""
                ? { partialStdout: partial.stdout }
                : {}),
              ...(partial.stderr !== ""
                ? { partialStderr: partial.stderr }
                : {}),
            });
          const wait = Math.max(
            1,
            Math.min(pollMs, maxMs - elapsed, stallMs - idle)
          );
          yield* E.sleep(wait);
          return yield* loop;
        })
      );
      return yield* loop;
    });
    const res = yield* E.raceFirst(
      relaunchUnstarted(
        spawnProc({ ...i, onProgress: recordProgress }, { staged, partial })
      ),
      expired
    );
    return res;
  });

export const runProcAsync = (
  i: ProcInput
): E.Effect<
  { readonly code: number; readonly stdout: string; readonly stderr: string },
  ProcExecError
> =>
  SPAWN_CTX.pipe(
    E.flatMap((ctx) => E.provideContext(launchProc(i), ctx)),
    E.provideService(Clock.Clock, LIVE_CLOCK)
  );

export const runProcSafe = (i: ProcInput): E.Effect<ProcResult> =>
  runProcAsync(i).pipe(
    E.catch((e) => {
      const timedOut = e.timedOut === true;
      const partialErr = e.partialStderr ?? "";
      return E.succeed({
        code: 1,
        stdout: e.partialStdout ?? "",
        stderr: partialErr !== "" ? `${e.message}\n${partialErr}` : e.message,
        timedOut,
        timeoutKind:
          e.timeoutKind ??
          (timedOut ? ("hard_ceiling" as const) : ("none" as const)),
        ...(e.progressEvents === undefined
          ? {}
          : { progressEvents: e.progressEvents }),
      });
    })
  );
