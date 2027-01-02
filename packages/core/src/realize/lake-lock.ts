import { randomBytes } from "node:crypto";
import {
  closeSync,
  constants,
  fstatSync,
  lstatSync,
  mkdirSync,
  openSync,
  readFileSync,
  realpathSync,
  statSync,
  unlinkSync,
  writeFileSync,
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
export const LAKE_WORKSPACE_RECLAIM_FILE = ".proofseam-lake.reclaim.lock";
export const DEFAULT_LAKE_LOCK_TIMEOUT_MS = 180_000;
export const DEFAULT_LAKE_LOCK_POLL_MS = 50;
export const DEFAULT_LAKE_LOCK_STALE_MS = 300_000;
export const DEFAULT_LAKE_RECLAIM_STALE_MS = 30_000;
export const LAKE_GIT_ENV = {
  GIT_OPTIONAL_LOCKS: "0",
} as const;

const MAX_LOCK_FILE_BYTES = 1024;
const MAX_PID = 0xffffffff;
const RECORD_RE =
  /^pid=([1-9]\d*)\ntoken=([0-9a-f]{16})\nstarted_ms=(\d+)\n?$/u;
const CREATE_FLAGS =
  constants.O_WRONLY |
  constants.O_CREAT |
  constants.O_EXCL |
  constants.O_NOFOLLOW;
const READ_FLAGS =
  constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK;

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

export type LakeLockState = "busy" | "stale-dead-pid" | "stale-expired";

export interface LakeLockOptions {
  readonly workspaceDir: string;
  readonly timeoutMs?: number | undefined;
  readonly pollMs?: number | undefined;
  readonly staleMs?: number | undefined;
  readonly reclaimStaleMs?: number | undefined;
  readonly isPidAlive?: ((pid: number) => boolean) | undefined;
  readonly nowMs?: (() => number) | undefined;
}

export interface LakeLockPaths {
  readonly workspaceDir: string;
  readonly lakeDir: string;
  readonly lockPath: string;
  readonly reclaimPath: string;
}

interface ResolvedLakeLockOptions {
  readonly workspaceDir: string;
  readonly timeoutMs: number;
  readonly pollMs: number;
  readonly staleMs: number;
  readonly reclaimStaleMs: number;
  readonly isPidAlive: (pid: number) => boolean;
  readonly nowMs: () => number;
}

interface LockFileSnapshot {
  readonly kind: "file";
  readonly raw: string;
  readonly mtimeMs: number;
  readonly ino: number;
  readonly dev: number;
}

type ReadLockResult =
  | { readonly kind: "missing" }
  | LockFileSnapshot
  | { readonly kind: "error"; readonly error: LakeLockError };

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

export const defaultIsPidAlive = (pid: number): boolean => {
  if (!Number.isSafeInteger(pid) || pid < 1 || pid > MAX_PID) return false;
  try {
    process.kill(pid, 0);
    return true;
  } catch (error) {
    return errCodeOf(error) !== "ESRCH";
  }
};

export const classifyLakeLockState = (input: {
  readonly record: LakeLockRecord | undefined;
  readonly nowMs: number;
  readonly mtimeMs: number;
  readonly staleMs: number;
  readonly isPidAlive: (pid: number) => boolean;
}): LakeLockState => {
  if (input.record !== undefined)
    return input.isPidAlive(input.record.pid) ? "busy" : "stale-dead-pid";
  return input.nowMs - input.mtimeMs >= input.staleMs
    ? "stale-expired"
    : "busy";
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
  const staleMs = validatePositiveInt(
    "staleMs",
    options.staleMs ?? DEFAULT_LAKE_LOCK_STALE_MS,
    1
  );
  if (R.isFailure(staleMs)) return R.fail(staleMs.failure);
  const reclaimStaleMs = validatePositiveInt(
    "reclaimStaleMs",
    options.reclaimStaleMs ?? DEFAULT_LAKE_RECLAIM_STALE_MS,
    1
  );
  if (R.isFailure(reclaimStaleMs)) return R.fail(reclaimStaleMs.failure);
  return R.succeed({
    workspaceDir: options.workspaceDir,
    timeoutMs: timeoutMs.success,
    pollMs: pollMs.success,
    staleMs: staleMs.success,
    reclaimStaleMs: reclaimStaleMs.success,
    isPidAlive: options.isPidAlive ?? defaultIsPidAlive,
    nowMs: options.nowMs ?? (() => Date.now()),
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
    reclaimPath: join(lakeDir, LAKE_WORKSPACE_RECLAIM_FILE),
  });
};

const readRegularLockFile = (lockPath: string): ReadLockResult => {
  const st = lstatSync(lockPath, { throwIfNoEntry: false });
  if (st === undefined) return { kind: "missing" };
  if (st.isSymbolicLink())
    return {
      kind: "error",
      error: makeError(
        "symlink-rejected",
        `Symlink rejected for Lake workspace lock: ${lockPath}`,
        lockPath
      ),
    };
  if (!st.isFile())
    return {
      kind: "error",
      error: makeError(
        "invalid-lock-file",
        `Lake workspace lock path is not a regular file: ${lockPath}`,
        lockPath
      ),
    };
  const opened = R.try({
    try: () => openSync(lockPath, READ_FLAGS),
    catch: (error) => error,
  });
  if (R.isFailure(opened)) {
    const code = errCodeOf(opened.failure);
    if (code === "ENOENT") return { kind: "missing" };
    if (code === "ELOOP")
      return {
        kind: "error",
        error: makeError(
          "symlink-rejected",
          `Symlink rejected for Lake workspace lock: ${lockPath}`,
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
    if (fst.size > MAX_LOCK_FILE_BYTES)
      return {
        kind: "file",
        raw: "",
        mtimeMs: fst.mtimeMs,
        ino: fst.ino,
        dev: fst.dev,
      };
    const bytes = readFileSync(fd);
    const decoded = R.try({
      try: () => decodeStrictUtf8(bytes),
      catch: () => "",
    });
    return {
      kind: "file",
      raw: R.isSuccess(decoded) ? decoded.success : "",
      mtimeMs: fst.mtimeMs,
      ino: fst.ino,
      dev: fst.dev,
    };
  } catch (error) {
    return {
      kind: "error",
      error: makeError(
        "io-error",
        `Unable to read Lake workspace lock ${lockPath}: ${errMsgOf(error)}`,
        lockPath
      ),
    };
  } finally {
    closeSync(fd);
  }
};

const tryCreateLockFile = (
  lockPath: string,
  payload: string
): R.Result<"created" | "exists", LakeLockError> => {
  const opened = R.try({
    try: () => openSync(lockPath, CREATE_FLAGS, 0o600),
    catch: (error) => error,
  });
  if (R.isFailure(opened)) {
    const code = errCodeOf(opened.failure);
    if (code === "EEXIST") return R.succeed("exists");
    if (code === "ELOOP")
      return R.fail(
        makeError(
          "symlink-rejected",
          `Symlink rejected for Lake workspace lock: ${lockPath}`,
          lockPath
        )
      );
    return R.fail(
      makeError(
        "io-error",
        `Unable to create Lake workspace lock ${lockPath}: ${errMsgOf(opened.failure)}`,
        lockPath
      )
    );
  }
  const fd = opened.success;
  try {
    writeFileSync(fd, payload, "utf8");
  } catch (error) {
    R.try(() => unlinkSync(lockPath));
    return R.fail(
      makeError(
        "io-error",
        `Unable to write Lake workspace lock ${lockPath}: ${errMsgOf(error)}`,
        lockPath
      )
    );
  } finally {
    closeSync(fd);
  }
  return R.succeed("created");
};

const unlinkIfRegular = (filePath: string): void => {
  const st = lstatSync(filePath, { throwIfNoEntry: false });
  if (st === undefined || st.isSymbolicLink() || !st.isFile()) return;
  try {
    unlinkSync(filePath);
  } catch (error) {
    if (errCodeOf(error) !== "ENOENT") throw error;
  }
};

const tryReclaimStaleLock = (input: {
  readonly lockPath: string;
  readonly reclaimPath: string;
  readonly snapshot: LockFileSnapshot;
  readonly nowMs: number;
  readonly reclaimStaleMs: number;
  readonly token: string;
}): R.Result<boolean, LakeLockError> => {
  const reclaimExisting = lstatSync(input.reclaimPath, {
    throwIfNoEntry: false,
  });
  if (reclaimExisting !== undefined) {
    if (reclaimExisting.isSymbolicLink())
      return R.fail(
        makeError(
          "symlink-rejected",
          `Symlink rejected for Lake reclaim lock: ${input.reclaimPath}`,
          input.reclaimPath
        )
      );
    if (!reclaimExisting.isFile())
      return R.fail(
        makeError(
          "invalid-lock-file",
          `Lake reclaim lock path is not a regular file: ${input.reclaimPath}`,
          input.reclaimPath
        )
      );
    if (input.nowMs - reclaimExisting.mtimeMs >= input.reclaimStaleMs)
      unlinkIfRegular(input.reclaimPath);
  }
  const reclaimPayload = formatLakeLockRecord({
    pid: process.pid,
    token: input.token,
    startedMs: input.nowMs,
  });
  const claim = tryCreateLockFile(input.reclaimPath, reclaimPayload);
  if (R.isFailure(claim)) return R.fail(claim.failure);
  if (claim.success === "exists") return R.succeed(false);
  try {
    const current = readRegularLockFile(input.lockPath);
    if (current.kind === "missing") return R.succeed(true);
    if (current.kind === "error") return R.fail(current.error);
    if (
      current.raw === input.snapshot.raw &&
      current.ino === input.snapshot.ino &&
      current.dev === input.snapshot.dev
    ) {
      unlinkIfRegular(input.lockPath);
      return R.succeed(true);
    }
    return R.succeed(false);
  } finally {
    const owned = readRegularLockFile(input.reclaimPath);
    if (owned.kind === "file") {
      const parsed = parseLakeLockRecord(owned.raw);
      if (R.isSuccess(parsed) && parsed.success.token === input.token)
        unlinkIfRegular(input.reclaimPath);
    }
  }
};

const releaseOwnedLock = (lockPath: string, token: string): void => {
  const current = readRegularLockFile(lockPath);
  if (current.kind !== "file") return;
  const parsed = parseLakeLockRecord(current.raw);
  if (R.isSuccess(parsed) && parsed.success.token === token)
    unlinkIfRegular(lockPath);
};

interface LockHandle {
  readonly lockPath: string;
  readonly token: string;
}

const acquireLakeLock = (
  options: LakeLockOptions
): E.Effect<LockHandle, LakeLockError> =>
  E.gen(function* () {
    const cfg = yield* E.fromResult(resolveOptions(options));
    const paths = yield* E.fromResult(resolveLakeLockPaths(cfg.workspaceDir));
    const token = randomBytes(8).toString("hex");
    const startedAt = cfg.nowMs();
    for (;;) {
      const now = cfg.nowMs();
      const payload = formatLakeLockRecord({
        pid: process.pid,
        token,
        startedMs: now,
      });
      const created = yield* E.fromResult(
        tryCreateLockFile(paths.lockPath, payload)
      );
      if (created === "created") return { lockPath: paths.lockPath, token };
      const existing = readRegularLockFile(paths.lockPath);
      if (existing.kind === "missing") continue;
      if (existing.kind === "error") return yield* existing.error;
      const parsed = parseLakeLockRecord(existing.raw);
      const record = R.isSuccess(parsed) ? parsed.success : undefined;
      const state = classifyLakeLockState({
        record,
        nowMs: now,
        mtimeMs: existing.mtimeMs,
        staleMs: cfg.staleMs,
        isPidAlive: cfg.isPidAlive,
      });
      if (state !== "busy") {
        const reclaimed = yield* E.fromResult(
          tryReclaimStaleLock({
            lockPath: paths.lockPath,
            reclaimPath: paths.reclaimPath,
            snapshot: existing,
            nowMs: now,
            reclaimStaleMs: cfg.reclaimStaleMs,
            token: randomBytes(8).toString("hex"),
          })
        );
        if (reclaimed) continue;
      }
      if (now - startedAt >= cfg.timeoutMs) {
        const holder =
          record === undefined
            ? "uninitialized holder"
            : `pid ${String(record.pid)}`;
        return yield* makeError(
          "lock-timeout",
          `Timed out after ${String(cfg.timeoutMs)}ms waiting for Lake workspace lock ${paths.lockPath} held by ${holder}`,
          paths.lockPath
        );
      }
      yield* E.sleep(Duration.millis(cfg.pollMs));
    }
  }).pipe(E.provideService(Clock.Clock, LIVE_CLOCK));

export const withLakeWorkspaceLock = <A, Err, R>(
  input: LakeLockOptions & { readonly effect: E.Effect<A, Err, R> }
): E.Effect<A, Err | LakeLockError, R> =>
  E.scoped(
    E.acquireRelease(acquireLakeLock(input), (handle) =>
      E.sync(() => {
        releaseOwnedLock(handle.lockPath, handle.token);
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
    releaseOwnedLock(handle.lockPath, handle.token);
  }
};
