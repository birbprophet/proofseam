import { Buffer } from "node:buffer";
import { homedir } from "node:os";
import { delimiter, join } from "node:path";

import {
  NodeChildProcessSpawner,
  NodeFileSystem,
  NodePath,
} from "@effect/platform-node";
import * as Clock from "effect/Clock";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import type * as PlatformError from "effect/PlatformError";
import { ChildProcess, ChildProcessSpawner } from "effect/process";
import * as Schema from "effect/Schema";
import * as Scope from "effect/Scope";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

const ENV_ALLOWLIST = [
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

const pickEnv = (
  src: Record<string, string | undefined>,
  extra: Record<string, string>
): NodeJS.ProcessEnv => {
  const out: NodeJS.ProcessEnv = {};
  for (const k of ENV_ALLOWLIST) {
    const v = src[k];
    if (v !== undefined) out[k] = v;
  }
  const home = out["HOME"] ?? homedir();
  const elanDir = join(out["ELAN_HOME"] ?? join(home, ".elan"), "bin");
  const cargoDir = join(out["CARGO_HOME"] ?? join(home, ".cargo"), "bin");
  const basePath = src["PATH"] ?? "/usr/bin:/bin";
  out["HOME"] = home;
  out["PATH"] = `${elanDir}${delimiter}${cargoDir}${delimiter}${basePath}`;
  return { ...out, ...extra };
};

export const sanitizedEnv = (
  extra: Record<string, string> = {}
): NodeJS.ProcessEnv => pickEnv({ ...process.env }, extra);

const MAX_PROC_BUFFER = 16 * 1024 * 1024;
const DEFAULT_PROC_TIMEOUT_MS = 90_000;
const FORCE_KILL_AFTER = "150 millis";
const LIVE_CLOCK = Clock.Clock.defaultValue();

const SPAWNER_LAYER = NodeChildProcessSpawner.layer.pipe(
  Layer.provide(Layer.mergeAll(NodeFileSystem.layer, NodePath.layer))
);
const SPAWNER_CONTEXT = Effect.runSync(
  Layer.buildWithScope(SPAWNER_LAYER, Scope.makeUnsafe())
);

export type ProcEnvMode = "sanitized" | "inherit";

export class ProcExecError extends Schema.TaggedError<
  ProcExecError,
  { readonly brand: unique symbol }
>()("ProcExecError", {
  message: Schema.String,
  cause: Schema.optionalKey(Schema.Unknown),
}) {}

const resolveProcEnv = (
  envMode: ProcEnvMode | undefined,
  env: Record<string, string> | undefined
): Record<string, string | undefined> => {
  if (envMode === "inherit") {
    return env === undefined ? { ...process.env } : { ...process.env, ...env };
  }
  return sanitizedEnv(env);
};

const formatSpawnError = (
  cmd: string,
  err: PlatformError.PlatformError
): string => {
  let causeMsg = err.message;
  if (err.cause instanceof Error) causeMsg = err.cause.message;
  else if (typeof err.cause === "string") causeMsg = err.cause;
  const detail =
    Str.includes(err.message)(causeMsg) || err.message.length === 0
      ? causeMsg
      : `${err.message}: ${causeMsg}`;
  return `Command failed to spawn: ${cmd}: ${detail}`;
};

const collectBounded = (
  stream: Stream.Stream<Uint8Array, PlatformError.PlatformError>,
  label: "stdout" | "stderr",
  cmd: string
): Effect.Effect<string, ProcExecError> =>
  Effect.suspend(() => {
    let total = 0;
    return stream.pipe(
      Stream.mapError((err) =>
        ProcExecError.make({ message: err.message, cause: err })
      ),
      Stream.tap((chunk) => {
        total += chunk.byteLength;
        return total > MAX_PROC_BUFFER
          ? Effect.fail(
              ProcExecError.make({
                message: `${label} maxBuffer length exceeded: ${cmd}`,
              })
            )
          : Effect.void;
      }),
      Stream.decodeText(),
      Stream.mkString
    );
  });

const spawnProcAsync = (i: {
  readonly cmd: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
  readonly env?: Record<string, string>;
  readonly envMode?: ProcEnvMode;
  readonly input?: string;
}): Effect.Effect<
  { readonly code: number; readonly stdout: string; readonly stderr: string },
  ProcExecError,
  ChildProcessSpawner.ChildProcessSpawner
> =>
  Effect.gen(function* () {
    const spawner = yield* ChildProcessSpawner.ChildProcessSpawner;
    const command = ChildProcess.make(i.cmd, [...i.args], {
      cwd: i.cwd,
      env: resolveProcEnv(i.envMode, i.env),
      extendEnv: false,
      detached: process.platform !== "win32",
      windowsHide: true,
      killSignal: "SIGTERM",
      forceKillAfter: FORCE_KILL_AFTER,
      stdin:
        i.input === undefined
          ? "ignore"
          : {
              stream: Stream.make(Buffer.from(i.input, "utf8")),
              endOnDone: true,
            },
      stdout: "pipe",
      stderr: "pipe",
    });
    const handle = yield* spawner.spawn(command).pipe(
      Effect.mapError((err) =>
        ProcExecError.make({
          message: formatSpawnError(i.cmd, err),
          cause: err,
        })
      )
    );
    const [stdout, stderr, status] = yield* Effect.all(
      [
        collectBounded(handle.stdout, "stdout", i.cmd),
        collectBounded(handle.stderr, "stderr", i.cmd),
        handle.exitStatus.pipe(
          Effect.mapError((err) =>
            ProcExecError.make({
              message: formatSpawnError(i.cmd, err),
              cause: err,
            })
          )
        ),
      ],
      { concurrency: 3 }
    );
    if (status._tag === "Signaled") {
      return yield* ProcExecError.make({
        message: `Command terminated by signal ${status.signal}: ${i.cmd}`,
      });
    }
    return {
      code: Number(status.code),
      stdout,
      stderr,
    };
  }).pipe(Effect.scoped);

export const runProcAsync = (i: {
  readonly cmd: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
  readonly env?: Record<string, string>;
  readonly envMode?: ProcEnvMode;
  readonly input?: string;
  readonly timeoutMs?: number;
}): Effect.Effect<
  { readonly code: number; readonly stdout: string; readonly stderr: string },
  ProcExecError
> => {
  const timeoutMs = i.timeoutMs ?? DEFAULT_PROC_TIMEOUT_MS;
  return spawnProcAsync(i).pipe(
    Effect.timeoutOrElse({
      duration: timeoutMs,
      orElse: () =>
        Effect.fail(
          ProcExecError.make({
            message: `Command timed out after ${String(timeoutMs)}ms: ${i.cmd}`,
          })
        ),
    }),
    Effect.provideContext(SPAWNER_CONTEXT),
    Effect.provideService(Clock.Clock, LIVE_CLOCK)
  );
};
