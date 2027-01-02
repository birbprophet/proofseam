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

import * as A from "effect/Array";
import * as E from "effect/Effect";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import type * as PE from "effect/PlatformError";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";
import * as Toml from "smol-toml";

import { parseStrictJson } from "../contract/index.ts";
import { readUtf8Strict } from "../strict-utf8.ts";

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
  out.PATH = `${elan}${delimiter}${cargo}${delimiter}${src["PATH"] ?? "/usr/bin:/bin"}`;
  return { ...out, ...extra };
};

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

export type BwrapStatus =
  | "silent"
  | "forked"
  | "malformed"
  | { readonly code: number };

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

export const ExitInfo = S.Struct({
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

const MAX_ELAN_PROXY_BYTES = 64 * 1024 * 1024;

const safeStat = (p: string) =>
  R.try(() => fs.statSync(p, { throwIfNoEntry: false }));

const safeLstat = (p: string) =>
  R.try(() => fs.lstatSync(p, { throwIfNoEntry: false }));

const readElanSettings = (
  elanHome: string
): {
  readonly defaultToolchain?: string | undefined;
  readonly overrides: ReadonlyMap<string, string>;
} => {
  const realFile = realOf(join(elanHome, "settings.toml"));
  if (realFile === undefined) return { overrides: new Map() };
  const st = R.getOrUndefined(safeStat(realFile));
  if (st?.isFile() !== true) return { overrides: new Map() };
  const parsed = R.try(() => Toml.parse(readUtf8Strict(realFile)));
  if (R.isFailure(parsed) || !isRec(parsed.success))
    return { overrides: new Map() };
  const root = parsed.success;
  const defRaw = root["default_toolchain"];
  const defaultToolchain =
    typeof defRaw === "string" && Str.trim(defRaw) !== ""
      ? Str.trim(defRaw)
      : undefined;
  const overrides = new Map<string, string>();
  const rawOv = root["overrides"];
  if (isRec(rawOv)) {
    for (const [k, v] of Rec.toEntries(rawOv)) {
      if (typeof v !== "string") continue;
      const tc = Str.trim(v);
      if (tc === "") continue;
      const norm = resolve(k);
      overrides.set(norm, tc);
      const realKey = realOf(norm);
      if (realKey !== undefined) overrides.set(realKey, tc);
    }
  }
  return { defaultToolchain, overrides };
};

const readLeanToolchainFile = (
  dir: string
):
  | { readonly found: true; readonly value: string | undefined }
  | { readonly found: false } => {
  const file = join(dir, "lean-toolchain");
  const st = safeStat(file);
  if (R.isFailure(st)) return { found: true, value: undefined };
  const stat = st.success;
  if (stat === undefined) {
    const ls = safeLstat(file);
    return R.isFailure(ls) || ls.success !== undefined
      ? { found: true, value: undefined }
      : { found: false };
  }
  if (!stat.isFile()) return { found: false };
  const realFile = realOf(file);
  if (realFile === undefined) return { found: true, value: undefined };
  const text = R.getOrUndefined(R.try(() => readUtf8Strict(realFile)));
  if (text === undefined) return { found: true, value: undefined };
  const trimmed = Str.trim(text);
  return { found: true, value: trimmed === "" ? undefined : trimmed };
};

const findDirToolchain = (
  cwd: string,
  overrides: ReadonlyMap<string, string>
):
  | { readonly found: true; readonly value: string | undefined }
  | { readonly found: false } => {
  const realCwd = realOf(cwd);
  let cur = realCwd ?? resolve(cwd);
  for (;;) {
    if (overrides.size > 0) {
      const direct = overrides.get(cur);
      if (direct !== undefined) return { found: true, value: direct };
      if (realCwd === undefined) {
        const realDir = realOf(cur);
        if (realDir !== undefined) {
          const hit = overrides.get(realDir);
          if (hit !== undefined) return { found: true, value: hit };
        }
      }
    }
    const fileTc = readLeanToolchainFile(cur);
    if (fileTc.found) return fileTc;
    const parent = dirname(cur);
    if (parent === cur) return { found: false };
    cur = parent;
  }
};

const elanToolchainDirs = (toolchain: string): ReadonlyArray<string> => {
  if (
    toolchain === "" ||
    /[\0\r\n\\]/u.test(toolchain) ||
    Str.startsWith("/")(toolchain) ||
    Str.startsWith(".")(toolchain) ||
    Str.includes("..")(toolchain)
  )
    return [];
  const encoded = Str.replaceAll(":", "---")(
    Str.replaceAll("/", "--")(toolchain)
  );
  const candidates: Array<string> = [encoded];
  if (!Str.includes("/")(toolchain) && !Str.includes(":")(toolchain)) {
    candidates.push(`leanprover--lean4---${toolchain}`);
    if (/^\d+\.\d+\.\d+/u.test(toolchain))
      candidates.push(`leanprover--lean4---v${toolchain}`);
  }
  return A.filter(
    A.dedupe(candidates),
    (dir) =>
      dir !== "" &&
      dir !== "." &&
      dir !== ".." &&
      basename(dir) === dir &&
      !/[/\\\0\r\n]/u.test(dir)
  );
};

const isProxyCandidate = (tool: string): boolean =>
  tool !== "" &&
  tool !== "." &&
  tool !== ".." &&
  tool !== "elan" &&
  tool !== "elan-init" &&
  !Str.startsWith("elan-setup")(tool) &&
  !Str.startsWith("elan-gc-")(tool) &&
  !/[/\\\0\r\n]/u.test(tool);

const sameBytes = (a: string, b: string): boolean =>
  R.getOrElse(
    R.try(() => Buffer.compare(fs.readFileSync(a), fs.readFileSync(b)) === 0),
    () => false
  );

const resolveElanProxy = (i: {
  readonly path: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
  readonly env: NodeJS.ProcessEnv;
}): {
  readonly path: string;
  readonly args: ReadonlyArray<string>;
  readonly resolved: boolean;
} => {
  const passthrough = { path: i.path, args: i.args, resolved: false };
  if (!isAbsolute(i.path)) return passthrough;
  const tool = basename(i.path);
  if (!isProxyCandidate(tool)) return passthrough;
  const realCmd = realOf(i.path);
  if (realCmd === undefined) return passthrough;
  const binDir = dirname(realCmd);
  if (basename(binDir) !== "bin") return passthrough;
  const realElan = realOf(join(binDir, "elan"));
  if (realElan === undefined) return passthrough;
  const cmdStat = R.getOrUndefined(safeStat(realCmd));
  const elanStat = R.getOrUndefined(safeStat(realElan));
  if (
    cmdStat?.isFile() !== true ||
    elanStat?.isFile() !== true ||
    (cmdStat.mode & 0o111) === 0 ||
    R.isFailure(R.try(() => fs.accessSync(realCmd, fs.constants.X_OK)))
  )
    return passthrough;
  const sameBinary =
    realCmd === realElan ||
    (cmdStat.dev === elanStat.dev && cmdStat.ino === elanStat.ino) ||
    (cmdStat.size === elanStat.size &&
      cmdStat.size > 0 &&
      cmdStat.size <= MAX_ELAN_PROXY_BYTES &&
      sameBytes(realCmd, realElan));
  if (!sameBinary) return passthrough;
  const envElanHome = i.env["ELAN_HOME"];
  const envHome = i.env["HOME"];
  let elanHome = dirname(binDir);
  if (envElanHome !== undefined && Str.trim(envElanHome) !== "")
    elanHome = resolve(i.cwd, envElanHome);
  else if (envHome !== undefined && Str.trim(envHome) !== "")
    elanHome = join(envHome, ".elan");
  const firstArg = i.args[0];
  let toolchain: string | undefined;
  let forwardedArgs = i.args;
  if (
    firstArg !== undefined &&
    Str.startsWith("+")(firstArg) &&
    firstArg.length > 1
  ) {
    toolchain = Str.trim(Str.slice(1)(firstArg));
    forwardedArgs = A.drop(i.args, 1);
  } else {
    const envTc = i.env["ELAN_TOOLCHAIN"];
    if (envTc !== undefined && Str.trim(envTc) !== "") {
      toolchain = Str.trim(envTc);
    } else {
      const settings = readElanSettings(elanHome);
      const dirTc = findDirToolchain(i.cwd, settings.overrides);
      toolchain = dirTc.found ? dirTc.value : settings.defaultToolchain;
    }
  }
  if (toolchain === undefined || toolchain === "") return passthrough;
  const toolchainsDir = join(elanHome, "toolchains");
  for (const dir of elanToolchainDirs(toolchain)) {
    const candidate = join(toolchainsDir, dir, "bin", tool);
    const st = R.getOrUndefined(safeStat(candidate));
    if (
      st?.isFile() !== true ||
      (st.mode & 0o111) === 0 ||
      R.isFailure(R.try(() => fs.accessSync(candidate, fs.constants.X_OK)))
    )
      continue;
    const realCandidate = realOf(candidate);
    if (realCandidate === undefined || realCandidate === realElan) continue;
    const candStat = R.getOrUndefined(safeStat(realCandidate));
    if (
      candStat === undefined ||
      (candStat.dev === elanStat.dev && candStat.ino === elanStat.ino)
    )
      continue;
    return { path: candidate, args: forwardedArgs, resolved: true };
  }
  return passthrough;
};

export const procFsOps = {
  fmtSpawn,
  groupAlive,
  stopProcessGroup,
  procEnv,
  readRecord,
  resolveElanProxy,
};
