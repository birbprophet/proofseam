import { Buffer } from "node:buffer";
import * as fs from "node:fs";
import { dirname, resolve } from "node:path";

import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as Def from "effect/Deferred";
import * as E from "effect/Effect";
import * as Option from "effect/Option";
import type * as PE from "effect/PlatformError";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as Schedule from "effect/Schedule";
import * as S from "effect/Schema";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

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
import {
  byKey,
  errMsg,
  ExitInfo,
  isRec,
  linkedComponent,
  lst,
  OPEN_FLAGS,
  ProcExecError,
  procFsOps,
  realOf,
  sanitizedEnv,
  sortedUnique,
  stageEphemeralFiles,
  UnstartedError,
  within,
  writeAtomicFile,
  writeStagedFile,
} from "./proc-fs.ts";
import type {
  BwrapStatus,
  EphemeralStagedFile,
  ProcInput,
  ProcResult,
  RecVal,
} from "./proc-fs.ts";
import {
  LIVE_CLOCK,
  procWatchdogOps,
  relaunchUnstarted,
  SPAWN_CTX,
  STAGE_LIMIT_MS,
} from "./proc-watchdog.ts";

export {
  byKey,
  errMsg,
  isRec,
  linkedComponent,
  lst,
  OPEN_FLAGS,
  ProcExecError,
  realOf,
  relaunchUnstarted,
  sanitizedEnv,
  sortedUnique,
  stageEphemeralFiles,
  UnstartedError,
  within,
  writeAtomicFile,
  writeStagedFile,
};
export type { EphemeralStagedFile, ProcInput, ProcResult, RecVal };

const {
  fmtSpawn,
  groupAlive,
  stopProcessGroup,
  procEnv,
  readRecord,
  resolveElanProxy,
} = procFsOps;
const { diagnoseFillFailure, readStatusFd, runWatchdog } = procWatchdogOps;

const MAX_BUF = 16 * 1024 * 1024;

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

const BWRAP = "/usr/bin/bwrap";
const EXEC_FD = 3;
const ARGS_FD = 4;
const INFO_FD = 5;
const STATUS_FD = 6;
const FILL_POLL_MS = 2;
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
  readonly input?: ProcInput | undefined;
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
const verifyPinnedProxy = (
  input: ProcInput,
  located: string
): R.Result<void, StagedExecError> => {
  if (input.identity === "fresh") return R.succeed(undefined);
  return R.flatMap(pinnedIdentity(located), (known) =>
    known === undefined
      ? R.succeed(undefined)
      : R.map(readStagedExec(known), () => undefined)
  );
};
export const stageProc = ({ input, env, pin }: StageRequest) => {
  const pack = (
    effective: ProcInput,
    path: string,
    exec: R.Result<StagedExec, StagedExecError>
  ) =>
    R.flatMap(exec, ({ path: target, sha256, bytes }) =>
      R.map(
        packStage({
          plan: stagePlan({ input: effective, env, path, target }),
          path: target,
          argsFd: ARGS_FD,
          infoFd: INFO_FD,
        }),
        (packed) => ({
          ...packed,
          bytes,
          pin: { path, input: effective, identity: { path: target, sha256 } },
        })
      )
    );
  if (pin !== undefined)
    return pack(pin.input ?? input, pin.path, readStagedExec(pin.identity));
  const located = locateCommand(input, env);
  const elan = resolveElanProxy({
    path: located,
    args: input.args,
    cwd: input.cwd,
    env,
  });
  const checked = elan.resolved
    ? verifyPinnedProxy(input, located)
    : R.succeed(undefined);
  const effective = elan.resolved
    ? { ...input, cmd: elan.path, args: elan.args }
    : input;
  return R.flatMap(checked, () =>
    pack(effective, elan.path, readCommand(effective, elan.path))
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
              diagnoseFillFailure({
                e,
                h,
                printed,
                reported,
                readStatus,
                lostGone: LOST_VIEW.gone,
                lostUnreported: LOST_VIEW.unreported,
              })
            )
          );
    const report =
      call === undefined
        ? E.void
        : readStatusFd({
            h,
            statusFd: STATUS_FD,
            forked,
            reported,
            mapErr,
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
    return yield* runWatchdog({
      i,
      ms,
      staged,
      partial,
      spawn: (next) => spawnProc(next, { staged, partial }),
    });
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
