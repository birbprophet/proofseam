import { type spawn, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  accessSync,
  constants,
  createReadStream,
  readFileSync,
  statSync,
} from "node:fs";
import { delimiter, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Clock from "effect/Clock";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { type ChildTracker, HOST_PATTERN } from "./types.ts";

export const ROOT = fileURLToPath(new URL("../../../../", import.meta.url));

const UTF8_DECODER = new TextDecoder("utf-8", { fatal: true });

const readUtf8Strict = (filePath: string): string =>
  UTF8_DECODER.decode(readFileSync(filePath));

const decodeUtf8Strict = (bytes: Uint8Array): string =>
  UTF8_DECODER.decode(bytes);

const readEnv = (key: string, fallback = ""): string =>
  Effect.runSync(Config.String(key).pipe(Config.withDefault(fallback)));

const fail = (message: string, code = 1): never => {
  process.stderr.write(`error: ${message}\n`);
  process.exit(code);
};

const isExecutable = (filePath: string): boolean => {
  try {
    accessSync(filePath, constants.X_OK);
    return statSync(filePath).isFile();
  } catch {
    return false;
  }
};

const isReadableNonEmptyFile = (filePath: string): boolean => {
  try {
    accessSync(filePath, constants.R_OK);
    const info = statSync(filePath);
    return info.isFile() && info.size > 0;
  } catch {
    return false;
  }
};

const isReadableFile = (filePath: string): boolean => {
  try {
    accessSync(filePath, constants.R_OK);
    return statSync(filePath).isFile();
  } catch {
    return false;
  }
};

const isReadableDir = (dirPath: string): boolean => {
  try {
    accessSync(dirPath, constants.R_OK | constants.X_OK);
    return statSync(dirPath).isDirectory();
  } catch {
    return false;
  }
};

const findOnPath = (binary: string): string | undefined => {
  const pathEnv = readEnv("PATH");
  for (const dir of Str.split(delimiter)(pathEnv)) {
    if (dir === "") continue;
    const candidate = join(dir, binary);
    if (isExecutable(candidate)) return candidate;
  }
  return undefined;
};

class HashError extends Schema.TaggedError<
  HashError,
  { readonly brand: unique symbol }
>()("HashError", {
  cause: Schema.Unknown,
}) {}

export class CorpusError extends Schema.TaggedError<
  CorpusError,
  { readonly brand: unique symbol }
>()("CorpusError", {
  message: Schema.String,
}) {}

const sha256File = (filePath: string): Promise<string> =>
  Effect.runPromise(
    Effect.callback<string, HashError>((resume) => {
      const hash = createHash("sha256");
      const stream = createReadStream(filePath);
      stream.on("data", (chunk) => {
        hash.update(chunk);
      });
      stream.on("error", (cause) => {
        resume(Effect.fail(HashError.make({ cause })));
      });
      stream.on("end", () => {
        resume(Effect.succeed(hash.digest("hex")));
      });
    })
  );

const sha256Text = (content: string): string =>
  createHash("sha256").update(content, "utf8").digest("hex");

const filesEqual = (left: string, right: string): boolean => {
  const leftSize = statSync(left).size;
  const rightSize = statSync(right).size;
  if (leftSize !== rightSize) return false;
  const leftBuf = readFileSync(left);
  const rightBuf = readFileSync(right);
  return leftBuf.equals(rightBuf);
};

const encodeJsonPretty = Schema.encodeSync(
  Schema.fromJsonString(Schema.Unknown, { space: 2 })
);

export const resolveBuildPaths = (options: {
  readonly repoFlag: string;
  readonly outDirFlag: string;
  readonly defaultRoot?: string;
}): {
  readonly repoDir: string;
  readonly rustDir: string;
  readonly outDir: string;
} => {
  const baseRoot = options.defaultRoot ?? ROOT;
  const repoDir = resolve(
    options.repoFlag === "" ? baseRoot : options.repoFlag
  );
  const rustDir = join(repoDir, "rust");
  const outDir =
    options.outDirFlag === ""
      ? join(rustDir, "target", "arena")
      : resolve(options.outDirFlag);
  return { repoDir, rustDir, outDir };
};

const requireValue = (
  args: ReadonlyArray<string>,
  index: number,
  flag: string
): string => {
  const value = args[index + 1];
  if (value === undefined || value === "")
    return fail(`${flag} requires a value`, 2);
  return value;
};

const readArgValue = (
  args: ReadonlyArray<string>,
  index: number,
  flag: string
):
  | { readonly ok: true; readonly value: string }
  | { readonly ok: false; readonly error: string } => {
  const value = args[index + 1];
  if (value === undefined || value === "") {
    return { ok: false, error: `${flag} requires a value` };
  }
  return { ok: true, value };
};

const readHostFromArena = (arenaDir: string): string => {
  const hostFile = join(arenaDir, "host");
  if (!isReadableNonEmptyFile(hostFile))
    return fail(`missing arena host file: ${hostFile}`);
  const host = Str.trim(
    Option.getOrElse(
      Arr.head(Str.split("\n")(readUtf8Strict(hostFile))),
      () => ""
    )
  );
  if (host === "" || !HOST_PATTERN.test(host))
    return fail(`invalid arena host value in ${hostFile}`);
  return host;
};

const capture = (
  cmd: string,
  args: ReadonlyArray<string>,
  cwd = ROOT,
  env?: NodeJS.ProcessEnv
): {
  readonly status: number;
  readonly stdout: string;
  readonly stderr: string;
} => {
  const res = spawnSync(cmd, [...args], {
    cwd,
    env: env ?? process.env,
    encoding: "utf8",
    stdio: ["ignore", "pipe", "pipe"],
    maxBuffer: 64 * 1024 * 1024,
  });
  if (res.error) return fail(`failed to execute ${cmd}: ${res.error.message}`);
  return {
    status: res.status ?? 1,
    stdout: res.stdout,
    stderr: res.stderr,
  };
};

const LIVE_CLOCK = Clock.Clock.defaultValue();
const readMonotonicNanos = (): bigint => LIVE_CLOCK.monotonicTimeNanosUnsafe();

const elapsedMs = (startNanos: bigint, endNanos: bigint): number =>
  Math.round(Number(endNanos - startNanos) / 1e6);

const killChildProcess = (
  child: ReturnType<typeof spawn>,
  signal: NodeJS.Signals = "SIGKILL",
  detached = false
): void => {
  const pid = child.pid;
  if (
    detached &&
    process.platform !== "win32" &&
    pid !== undefined &&
    pid > 0
  ) {
    try {
      process.kill(-pid, signal);
      return;
    } catch {
      try {
        child.kill(signal);
      } catch {
        return;
      }
      return;
    }
  }
  try {
    child.kill(signal);
  } catch {
    return;
  }
};

const createChildTracker = (): ChildTracker => {
  const active = new Map<ReturnType<typeof spawn>, boolean>();
  const listeners = new Set<() => void>();
  let aborted = false;
  let abortReason: string | null = null;
  return {
    register: (child, detached = false) => {
      active.set(child, detached);
      if (aborted) {
        killChildProcess(child, "SIGKILL", detached);
      }
    },
    unregister: (child) => {
      active.delete(child);
    },
    onAbort: (fn) => {
      if (aborted) {
        fn();
        return () => undefined;
      }
      listeners.add(fn);
      return () => {
        listeners.delete(fn);
      };
    },
    isAborted: () => aborted,
    reason: () => abortReason,
    abort: (reason) => {
      if (aborted) return;
      aborted = true;
      abortReason = reason;
      for (const [child, detached] of active) {
        killChildProcess(child, "SIGKILL", detached);
      }
      for (const fn of listeners) {
        fn();
      }
      listeners.clear();
    },
  };
};

const formatSigned = (value: number, digits: number): string => {
  const fixed = value.toFixed(digits);
  return value > 0 ? `+${fixed}` : fixed;
};

export const runtimeOps = {
  readUtf8Strict,
  decodeUtf8Strict,
  readEnv,
  fail,
  isExecutable,
  isReadableNonEmptyFile,
  isReadableFile,
  isReadableDir,
  findOnPath,
  sha256File,
  sha256Text,
  filesEqual,
  encodeJsonPretty,
  requireValue,
  readArgValue,
  readHostFromArena,
  capture,
  readMonotonicNanos,
  elapsedMs,
  killChildProcess,
  createChildTracker,
  formatSigned,
};
