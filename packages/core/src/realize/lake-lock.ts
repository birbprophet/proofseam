import { spawnSync } from "node:child_process";
import { randomBytes } from "node:crypto";
import {
  closeSync,
  constants,
  fstatSync,
  ftruncateSync,
  lstatSync,
  mkdirSync,
  openSync,
  readFileSync,
  realpathSync,
  statSync,
  writeSync,
} from "node:fs";
import { join } from "node:path";

import * as Clock from "effect/Clock";
import * as Duration from "effect/Duration";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { decodeStrictUtf8 } from "../strict-utf8.ts";
import { LIVE_CLOCK } from "./proc-watchdog.ts";

export const LAKE_WORKSPACE_LOCK_FILE = ".proofseam-lake.lock";
export const DEFAULT_LAKE_LOCK_TIMEOUT_MS = 180_000;
export const DEFAULT_LAKE_LOCK_POLL_MS = 50;
export const LAKE_GIT_ENV = {
  GIT_OPTIONAL_LOCKS: "0",
} as const;

const MAX_LOCK_FILE_BYTES = 1024;
const MAX_PID = 0xffffffff;
const FLOCK_CONTENDED_EXIT = 75;
const FLOCK_USAGE_EXIT = 64;
const FLOCK_HELPER_TIMEOUT_MS = 5_000;
const RECORD_RE =
  /^pid=([1-9]\d*)\ntoken=([0-9a-f]{16})\nstarted_ms=(\d+)\n?$/u;
const OPEN_LOCK_FLAGS =
  constants.O_RDWR |
  constants.O_CREAT |
  constants.O_NOFOLLOW |
  constants.O_NONBLOCK;
const READ_LOCK_FLAGS =
  constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK;

const PERL_FLOCK_SCRIPT =
  'use Fcntl qw(:flock); use Errno; open my $f, "+<&=", 3 or exit 2; exit 0 if flock($f, LOCK_EX | LOCK_NB); exit($!{EWOULDBLOCK} || $!{EAGAIN} ? 75 : 2);';
const PYTHON_FLOCK_SCRIPT =
  "import errno, fcntl, sys\ntry:\n fcntl.flock(3, fcntl.LOCK_EX | fcntl.LOCK_NB)\nexcept OSError as e:\n sys.exit(75 if e.errno in (errno.EWOULDBLOCK, errno.EAGAIN) else 2)";

interface FlockBackend {
  readonly cmd: string;
  readonly args: ReadonlyArray<string>;
  readonly allowUsageFallback: boolean;
}

const FLOCK_BACKENDS: ReadonlyArray<FlockBackend> = [
  {
    cmd: "/usr/bin/flock",
    args: ["-E", String(FLOCK_CONTENDED_EXIT), "-n", "3"],
    allowUsageFallback: true,
  },
  {
    cmd: "flock",
    args: ["-E", String(FLOCK_CONTENDED_EXIT), "-n", "3"],
    allowUsageFallback: true,
  },
  {
    cmd: "/usr/bin/perl",
    args: ["-e", PERL_FLOCK_SCRIPT],
    allowUsageFallback: false,
  },
  {
    cmd: "perl",
    args: ["-e", PERL_FLOCK_SCRIPT],
    allowUsageFallback: false,
  },
  {
    cmd: "/usr/bin/python3",
    args: ["-c", PYTHON_FLOCK_SCRIPT],
    allowUsageFallback: false,
  },
  {
    cmd: "python3",
    args: ["-c", PYTHON_FLOCK_SCRIPT],
    allowUsageFallback: false,
  },
];

let cachedFlockBackend: FlockBackend | undefined;

export const LakeLockErrorCode = S.Literals([
  "invalid-options",
  "missing-workspace",
  "symlink-rejected",
  "invalid-lock-file",
  "lock-timeout",
  "io-error",
]);
export type LakeLockErrorCode = typeof LakeLockErrorCode.Type;

export class LakeLockError extends S.TaggedError<
  LakeLockError,
  { readonly brand: unique symbol }
>()("LakeLockError", {
  code: LakeLockErrorCode,
  message: S.String,
  lockPath: S.optionalKey(S.String),
}) {}

export interface LakeLockRecord {
  readonly pid: number;
  readonly token: string;
  readonly startedMs: number;
}

export interface LakeLockOptions {
  readonly workspaceDir: string;
  readonly timeoutMs?: number | undefined;
  readonly pollMs?: number | undefined;
  readonly nowMs?: (() => number) | undefined;
}

export interface LakeLockPaths {
  readonly workspaceDir: string;
  readonly lakeDir: string;
  readonly lockPath: string;
}

interface ResolvedLakeLockOptions {
  readonly workspaceDir: string;
  readonly timeoutMs: number;
  readonly pollMs: number;
  readonly nowMs: (() => number) | undefined;
}

interface LockHandle {
  readonly fd: number;
  readonly lockPath: string;
  closed: boolean;
}

type AcquireAttempt =
  | { readonly kind: "acquired"; readonly handle: LockHandle }
  | { readonly kind: "busy" }
  | { readonly kind: "retry" }
  | { readonly kind: "error"; readonly error: LakeLockError };

type FlockOutcome =
  | { readonly kind: "acquired" }
  | { readonly kind: "busy" }
  | { readonly kind: "unavailable" }
  | { readonly kind: "error"; readonly message: string };

const errCodeOf = (error: unknown): string | undefined =>
  typeof error === "object" &&
  error !== null &&
  "code" in error &&
  typeof error.code === "string"
    ? error.code
    : undefined;

const errMsgOf = (error: unknown): string =>
  error instanceof Error ? error.message : String(error);

const makeError = (
  code: LakeLockErrorCode,
  message: string,
  lockPath?: string
): LakeLockError =>
  LakeLockError.make({
    code,
    message,
    ...(lockPath === undefined ? {} : { lockPath }),
  });

const readNowMs = (nowMs: (() => number) | undefined): E.Effect<number> =>
  nowMs === undefined
    ? E.map(Clock.monotonicTimeNanos, (nanos) => Number(nanos / 1_000_000n))
    : E.sync(nowMs);

const closeFdQuietly = (fd: number): void => {
  R.try(() => {
    closeSync(fd);
  });
};

export const formatLakeLockRecord = (record: LakeLockRecord): string =>
  `pid=${String(record.pid)}\ntoken=${record.token}\nstarted_ms=${String(record.startedMs)}\n`;

export const parseLakeLockRecord = (
  raw: string
): R.Result<LakeLockRecord, string> => {
  if (raw.length === 0 || raw.length > MAX_LOCK_FILE_BYTES)
    return R.fail("Lake lock record has invalid length");
  if (Str.includes("\0")(raw))
    return R.fail("Lake lock record contains NUL byte");
  const normalized = Str.replace(/\r\n/gu, "\n")(raw);
  const match = RECORD_RE.exec(normalized);
  if (match === null) return R.fail("Lake lock record is malformed");
  const pid = Number(match[1]);
  const token = match[2] ?? "";
  const startedMs = Number(match[3]);
  if (!Number.isSafeInteger(pid) || pid < 1 || pid > MAX_PID)
    return R.fail("Lake lock record pid out of range");
  if (!Number.isSafeInteger(startedMs) || startedMs < 0)
    return R.fail("Lake lock record started_ms out of range");
  return R.succeed({ pid, token, startedMs });
};

const validatePositiveInt = (
  name: string,
  value: number,
  min: number
): R.Result<number, LakeLockError> =>
  Number.isSafeInteger(value) && value >= min
    ? R.succeed(value)
    : R.fail(
        makeError(
          "invalid-options",
          `Lake lock option ${name} must be an integer >= ${String(min)}`
        )
      );

const resolveOptions = (
  options: LakeLockOptions
): R.Result<ResolvedLakeLockOptions, LakeLockError> => {
  if (
    Str.trim(options.workspaceDir) === "" ||
    Str.includes("\0")(options.workspaceDir)
  )
    return R.fail(
      makeError("missing-workspace", "Lake workspace directory is invalid")
    );
  const timeoutMs = validatePositiveInt(
    "timeoutMs",
    options.timeoutMs ?? DEFAULT_LAKE_LOCK_TIMEOUT_MS,
    0
  );
  if (R.isFailure(timeoutMs)) return R.fail(timeoutMs.failure);
  const pollMs = validatePositiveInt(
    "pollMs",
    options.pollMs ?? DEFAULT_LAKE_LOCK_POLL_MS,
    1
  );
  if (R.isFailure(pollMs)) return R.fail(pollMs.failure);
  return R.succeed({
    workspaceDir: options.workspaceDir,
    timeoutMs: timeoutMs.success,
    pollMs: pollMs.success,
    nowMs: options.nowMs,
  });
};

export const resolveLakeLockPaths = (
  workspaceDir: string
): R.Result<LakeLockPaths, LakeLockError> => {
  if (Str.trim(workspaceDir) === "" || Str.includes("\0")(workspaceDir))
    return R.fail(
      makeError("missing-workspace", "Lake workspace directory is invalid")
    );
  const rawStat = R.try({
    try: () => lstatSync(workspaceDir),
    catch: (error) => error,
  });
  if (R.isFailure(rawStat))
    return R.fail(
      makeError(
        "missing-workspace",
        `Missing Lake workspace directory: ${workspaceDir}`
      )
    );
  if (rawStat.success.isSymbolicLink())
    return R.fail(
      makeError(
        "symlink-rejected",
        `Symlink rejected for Lake workspace directory: ${workspaceDir}`,
        workspaceDir
      )
    );
  if (!rawStat.success.isDirectory())
    return R.fail(
      makeError(
        "missing-workspace",
        `Lake workspace path is not a directory: ${workspaceDir}`
      )
    );
  const canonical = R.try({
    try: () => realpathSync(workspaceDir),
    catch: (error) => error,
  });
  if (R.isFailure(canonical))
    return R.fail(
      makeError(
        "missing-workspace",
        `Unable to resolve Lake workspace directory: ${errMsgOf(canonical.failure)}`
      )
    );
  const canonicalStat = R.try({
    try: () => statSync(canonical.success),
    catch: (error) => error,
  });
  if (R.isFailure(canonicalStat) || !canonicalStat.success.isDirectory())
    return R.fail(
      makeError(
        "missing-workspace",
        `Resolved Lake workspace path is not a directory: ${canonical.success}`
      )
    );
  const lakeDir = join(canonical.success, ".lake");
  const existingLake = lstatSync(lakeDir, { throwIfNoEntry: false });
  if (existingLake !== undefined) {
    if (existingLake.isSymbolicLink())
      return R.fail(
        makeError(
          "symlink-rejected",
          `Symlink rejected for Lake state directory: ${lakeDir}`,
          lakeDir
        )
      );
    if (!existingLake.isDirectory())
      return R.fail(
        makeError(
          "invalid-lock-file",
          `Lake state path is not a directory: ${lakeDir}`,
          lakeDir
        )
      );
  } else {
    const made = R.try({
      try: () => mkdirSync(lakeDir, { mode: 0o755 }),
      catch: (error) => error,
    });
    if (R.isFailure(made) && errCodeOf(made.failure) !== "EEXIST")
      return R.fail(
        makeError(
          "io-error",
          `Unable to create Lake state directory ${lakeDir}: ${errMsgOf(made.failure)}`,
          lakeDir
        )
      );
    const verified = lstatSync(lakeDir, { throwIfNoEntry: false });
    if (verified === undefined || verified.isSymbolicLink())
      return R.fail(
        makeError(
          "symlink-rejected",
          `Symlink rejected for Lake state directory: ${lakeDir}`,
          lakeDir
        )
      );
    if (!verified.isDirectory())
      return R.fail(
        makeError(
          "invalid-lock-file",
          `Lake state path is not a directory: ${lakeDir}`,
          lakeDir
        )
      );
  }
  return R.succeed({
    workspaceDir: canonical.success,
    lakeDir,
    lockPath: join(lakeDir, LAKE_WORKSPACE_LOCK_FILE),
  });
};

const runFlockBackend = (backend: FlockBackend, fd: number): FlockOutcome => {
  const result = spawnSync(backend.cmd, [...backend.args], {
    stdio: ["ignore", "ignore", "ignore", fd],
    timeout: FLOCK_HELPER_TIMEOUT_MS,
  });
  if (result.error !== undefined) {
    const code = errCodeOf(result.error);
    if (code === "ENOENT" || code === "EACCES") return { kind: "unavailable" };
    return {
      kind: "error",
      message: `${backend.cmd} failed: ${errMsgOf(result.error)}`,
    };
  }
  if (result.signal !== null)
    return {
      kind: "error",
      message: `${backend.cmd} terminated by signal ${result.signal}`,
    };
  if (result.status === 0) return { kind: "acquired" };
  if (result.status === FLOCK_CONTENDED_EXIT) return { kind: "busy" };
  if (backend.allowUsageFallback && result.status === FLOCK_USAGE_EXIT)
    return { kind: "unavailable" };
  return {
    kind: "error",
    message: `${backend.cmd} exited with status ${String(result.status)}`,
  };
};

const tryFlockDescriptor = (
  fd: number,
  lockPath: string
): R.Result<"acquired" | "busy", LakeLockError> => {
  if (cachedFlockBackend !== undefined) {
    const outcome = runFlockBackend(cachedFlockBackend, fd);
    if (outcome.kind === "acquired" || outcome.kind === "busy")
      return R.succeed(outcome.kind);
    if (outcome.kind === "error")
      return R.fail(
        makeError(
          "io-error",
          `Unable to acquire OS flock for ${lockPath}: ${outcome.message}`,
          lockPath
        )
      );
    cachedFlockBackend = undefined;
  }
  for (const backend of FLOCK_BACKENDS) {
    const outcome = runFlockBackend(backend, fd);
    if (outcome.kind === "acquired" || outcome.kind === "busy") {
      cachedFlockBackend = backend;
      return R.succeed(outcome.kind);
    }
    if (outcome.kind === "error")
      return R.fail(
        makeError(
          "io-error",
          `Unable to acquire OS flock for ${lockPath}: ${outcome.message}`,
          lockPath
        )
      );
  }
  return R.fail(
    makeError(
      "io-error",
      `No OS flock backend available to lock ${lockPath}`,
      lockPath
    )
  );
};

const describeLockHolder = (lockPath: string): string => {
  const opened = R.try({
    try: () => openSync(lockPath, READ_LOCK_FLAGS),
    catch: (error) => error,
  });
  if (R.isFailure(opened)) return "active holder";
  const fd = opened.success;
  try {
    const fst = fstatSync(fd);
    if (!fst.isFile() || fst.size === 0 || fst.size > MAX_LOCK_FILE_BYTES)
      return "active holder";
    const bytes = readFileSync(fd);
    const decoded = R.try({
      try: () => decodeStrictUtf8(bytes),
      catch: () => "",
    });
    if (R.isFailure(decoded)) return "active holder";
    const parsed = parseLakeLockRecord(decoded.success);
    return R.isSuccess(parsed)
      ? `pid ${String(parsed.success.pid)}`
      : "active holder";
  } catch {
    return "active holder";
  } finally {
    closeFdQuietly(fd);
  }
};

const tryAcquireOnce = (
  lockPath: string,
  token: string,
  startedMs: number
): AcquireAttempt => {
  const preStat = R.try({
    try: () => lstatSync(lockPath, { throwIfNoEntry: false }),
    catch: (error) => error,
  });
  if (R.isFailure(preStat))
    return {
      kind: "error",
      error: makeError(
        "io-error",
        `Unable to inspect Lake workspace lock ${lockPath}: ${errMsgOf(preStat.failure)}`,
        lockPath
      ),
    };
  if (preStat.success !== undefined) {
    if (preStat.success.isSymbolicLink())
      return {
        kind: "error",
        error: makeError(
          "symlink-rejected",
          `Symlink rejected for Lake workspace lock: ${lockPath}`,
          lockPath
        ),
      };
    if (!preStat.success.isFile())
      return {
        kind: "error",
        error: makeError(
          "invalid-lock-file",
          `Lake workspace lock path is not a regular file: ${lockPath}`,
          lockPath
        ),
      };
  }
  const opened = R.try({
    try: () => openSync(lockPath, OPEN_LOCK_FLAGS, 0o600),
    catch: (error) => error,
  });
  if (R.isFailure(opened)) {
    const code = errCodeOf(opened.failure);
    if (code === "ELOOP")
      return {
        kind: "error",
        error: makeError(
          "symlink-rejected",
          `Symlink rejected for Lake workspace lock: ${lockPath}`,
          lockPath
        ),
      };
    if (code === "EISDIR")
      return {
        kind: "error",
        error: makeError(
          "invalid-lock-file",
          `Lake workspace lock path is not a regular file: ${lockPath}`,
          lockPath
        ),
      };
    return {
      kind: "error",
      error: makeError(
        "io-error",
        `Unable to open Lake workspace lock ${lockPath}: ${errMsgOf(opened.failure)}`,
        lockPath
      ),
    };
  }
  const fd = opened.success;
  let keepFd = false;
  try {
    const fst = fstatSync(fd);
    if (!fst.isFile())
      return {
        kind: "error",
        error: makeError(
          "invalid-lock-file",
          `Lake workspace lock descriptor is not a regular file: ${lockPath}`,
          lockPath
        ),
      };
    const locked = tryFlockDescriptor(fd, lockPath);
    if (R.isFailure(locked)) return { kind: "error", error: locked.failure };
    if (locked.success === "busy") return { kind: "busy" };
    const pathStat = lstatSync(lockPath, { throwIfNoEntry: false });
    if (pathStat === undefined) return { kind: "retry" };
    if (pathStat.isSymbolicLink())
      return {
        kind: "error",
        error: makeError(
          "symlink-rejected",
          `Symlink rejected for Lake workspace lock: ${lockPath}`,
          lockPath
        ),
      };
    if (!pathStat.isFile())
      return {
        kind: "error",
        error: makeError(
          "invalid-lock-file",
          `Lake workspace lock path is not a regular file: ${lockPath}`,
          lockPath
        ),
      };
    if (pathStat.dev !== fst.dev || pathStat.ino !== fst.ino)
      return { kind: "retry" };
    const payload = Buffer.from(
      formatLakeLockRecord({
        pid: process.pid,
        token,
        startedMs,
      }),
      "utf8"
    );
    ftruncateSync(fd, 0);
    let written = 0;
    while (written < payload.length) {
      const count = writeSync(
        fd,
        payload,
        written,
        payload.length - written,
        written
      );
      if (count <= 0)
        return {
          kind: "error",
          error: makeError(
            "io-error",
            `Short write while initializing Lake workspace lock ${lockPath}`,
            lockPath
          ),
        };
      written += count;
    }
    keepFd = true;
    return { kind: "acquired", handle: { fd, lockPath, closed: false } };
  } catch (error) {
    return {
      kind: "error",
      error: makeError(
        "io-error",
        `Unable to initialize Lake workspace lock ${lockPath}: ${errMsgOf(error)}`,
        lockPath
      ),
    };
  } finally {
    if (!keepFd) closeFdQuietly(fd);
  }
};

const releaseLockHandle = (handle: LockHandle): void => {
  if (handle.closed) return;
  handle.closed = true;
  R.try(() => {
    ftruncateSync(handle.fd, 0);
  });
  closeFdQuietly(handle.fd);
};

const makeTimeoutError = (lockPath: string, timeoutMs: number): LakeLockError =>
  makeError(
    "lock-timeout",
    `Timed out after ${String(timeoutMs)}ms waiting for Lake workspace lock ${lockPath} held by ${describeLockHolder(lockPath)}`,
    lockPath
  );

const acquireLakeLock = (
  options: LakeLockOptions
): E.Effect<LockHandle, LakeLockError> =>
  E.gen(function* () {
    const cfg = yield* E.fromResult(resolveOptions(options));
    const paths = yield* E.fromResult(resolveLakeLockPaths(cfg.workspaceDir));
    const token = randomBytes(8).toString("hex");
    const startedAt = yield* readNowMs(cfg.nowMs);
    for (;;) {
      const wallNow = yield* Clock.currentTimeMillis;
      const attempt = tryAcquireOnce(paths.lockPath, token, wallNow);
      if (attempt.kind === "acquired") return attempt.handle;
      if (attempt.kind === "error") return yield* attempt.error;
      const elapsed = Math.max(0, (yield* readNowMs(cfg.nowMs)) - startedAt);
      if (elapsed >= cfg.timeoutMs)
        return yield* makeTimeoutError(paths.lockPath, cfg.timeoutMs);
      const remaining = cfg.timeoutMs - elapsed;
      yield* E.sleep(Duration.millis(Math.min(cfg.pollMs, remaining)));
      const afterSleep = Math.max(0, (yield* readNowMs(cfg.nowMs)) - startedAt);
      if (afterSleep >= cfg.timeoutMs)
        return yield* makeTimeoutError(paths.lockPath, cfg.timeoutMs);
    }
  }).pipe(E.provideService(Clock.Clock, LIVE_CLOCK));

export const withLakeWorkspaceLock = <A, Err, R>(
  input: LakeLockOptions & { readonly effect: E.Effect<A, Err, R> }
): E.Effect<A, Err | LakeLockError, R> =>
  E.scoped(
    E.acquireRelease(acquireLakeLock(input), (handle) =>
      E.sync(() => {
        releaseLockHandle(handle);
      })
    ).pipe(E.andThen(input.effect))
  );

export const withLakeWorkspaceLockPromise = async <A>(
  input: LakeLockOptions & { readonly run: () => Promise<A> }
): Promise<A> => {
  const handle = await E.runPromise(acquireLakeLock(input));
  try {
    return await input.run();
  } finally {
    releaseLockHandle(handle);
  }
};
