import { Buffer } from "node:buffer";
import { randomUUID } from "node:crypto";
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
  sep,
} from "node:path";

import * as NodeChildProcessSpawner from "@effect/platform-node/NodeChildProcessSpawner";
import * as NodeFileSystem from "@effect/platform-node/NodeFileSystem";
import * as NodePath from "@effect/platform-node/NodePath";
import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as E from "effect/Effect";
import { dual } from "effect/Function";
import * as Layer from "effect/Layer";
import * as Order from "effect/Order";
import type * as PE from "effect/PlatformError";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Scope from "effect/Scope";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

export const isRec = (v: unknown): v is Record<string, unknown> =>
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
  out["HOME"] = home;
  out["PATH"] =
    `${elan}${delimiter}${cargo}${delimiter}${src["PATH"] ?? "/usr/bin:/bin"}`;
  return { ...out, ...extra };
};

const MAX_BUF = 16 * 1024 * 1024;
const LIVE_CLOCK = Clock.Clock.defaultValue();
const SPAWN_CTX = E.runSync(
  Layer.buildWithScope(
    NodeChildProcessSpawner.layer.pipe(
      Layer.provide(Layer.mergeAll(NodeFileSystem.layer, NodePath.layer))
    ),
    Scope.makeUnsafe()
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
  const tmp = join(dirname(path), `.${basename(path)}.${randomUUID()}.tmp`);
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
}) {}

export interface ProcInput {
  readonly cmd: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
  readonly env?: Record<string, string>;
  readonly envMode?: ProcEnvMode;
  readonly input?: string;
  readonly timeoutMs?: number;
}
export interface ProcResult {
  readonly code: number;
  readonly stdout: string;
  readonly stderr: string;
  readonly timedOut?: boolean | undefined;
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
  cmd: string
) =>
  E.suspend(() => {
    let total = 0;
    return s.pipe(
      Stream.mapError((err) =>
        ProcExecError.make({ message: err.message, cause: err })
      ),
      Stream.tap((c) => {
        total += c.byteLength;
        return total > MAX_BUF
          ? E.fail(
              ProcExecError.make({
                message: `${label} maxBuffer length exceeded: ${cmd}`,
              })
            )
          : E.void;
      }),
      Stream.decodeText(),
      Stream.mkString
    );
  });

const procEnv = (mode?: ProcEnvMode, env?: Record<string, string>) => {
  if (mode !== "inherit") return sanitizedEnv(env);
  return env === undefined ? { ...process.env } : { ...process.env, ...env };
};

const spawnProc = (i: ProcInput) =>
  E.gen(function* () {
    const sp = yield* ChildProcessSpawner.ChildProcessSpawner;
    const stdin =
      i.input === undefined
        ? ("ignore" as const)
        : {
            stream: Stream.make(Buffer.from(i.input, "utf8")),
            endOnDone: true,
          };
    const cmd = ChildProcess.make(i.cmd, [...i.args], {
      cwd: i.cwd,
      env: procEnv(i.envMode, i.env),
      extendEnv: false,
      detached: process.platform !== "win32",
      windowsHide: true,
      killSignal: "SIGTERM",
      forceKillAfter: "150 millis",
      stdin,
      stdout: "pipe",
      stderr: "pipe",
    });
    const mapErr = E.mapError((e: PE.PlatformError) =>
      ProcExecError.make({ message: fmtSpawn(i.cmd, e), cause: e })
    );
    const h = yield* sp.spawn(cmd).pipe(mapErr);
    const [stdout, stderr, status] = yield* E.all(
      [
        readStream(h.stdout, "stdout", i.cmd),
        readStream(h.stderr, "stderr", i.cmd),
        h.exitStatus.pipe(mapErr),
      ],
      { concurrency: 3 }
    );
    if (status._tag === "Signaled")
      return yield* ProcExecError.make({
        message: `Command terminated by signal ${status.signal}: ${i.cmd}`,
      });
    return { code: Number(status.code), stdout, stderr };
  }).pipe(E.scoped);

export const runProcAsync = (
  i: ProcInput
): E.Effect<
  { readonly code: number; readonly stdout: string; readonly stderr: string },
  ProcExecError
> => {
  const ms = i.timeoutMs ?? 90_000;
  return spawnProc(i).pipe(
    E.timeoutOrElse({
      duration: ms,
      orElse: () =>
        E.fail(
          ProcExecError.make({
            message: `Command timed out after ${String(ms)}ms: ${i.cmd}`,
          })
        ),
    }),
    E.provideContext(SPAWN_CTX),
    E.provideService(Clock.Clock, LIVE_CLOCK)
  );
};

export const runProcSafe = (i: ProcInput): E.Effect<ProcResult> =>
  runProcAsync(i).pipe(
    E.catch((e) =>
      E.succeed({
        code: 1,
        stdout: "",
        stderr: e.message,
        timedOut: Str.includes("timed out")(Str.toLowerCase(e.message)),
      })
    )
  );
