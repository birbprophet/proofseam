import { execFile } from "node:child_process";
import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";

import * as NodeServices from "@effect/platform-node/NodeServices";
import * as Arr from "effect/Array";
import * as Clock from "effect/Clock";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Predicate from "effect/Predicate";
import * as ChildProcess from "effect/process/ChildProcess";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { readUtf8Strict } from "../strict-utf8.ts";

const DONE = "/usr/bin/true";
const REUSE_MS = 6 * 60 * 60 * 1000;
const EXPIRE_MS = 2 * REUSE_MS;
const CLAIM_MS = 45_000;
const POLL_MS = 50;

const sha256 = (bytes: string | Uint8Array) =>
  createHash("sha256").update(bytes).digest("hex");
const SELF = sha256(fs.readFileSync(fileURLToPath(import.meta.url)));

const contents = new Map<string, string>();
const identityOf = (file: string): ReadonlyArray<string> => {
  const info = fs.statSync(file, { bigint: true, throwIfNoEntry: false });
  if (info === undefined) return [];
  const seen = Arr.join(
    [
      file,
      ...Arr.map(
        [info.dev, info.ino, info.size, info.mtimeNs, info.ctimeNs],
        String
      ),
    ],
    "\0"
  );
  const digest = contents.get(seen) ?? sha256(fs.readFileSync(file));
  contents.set(seen, digest);
  return [digest];
};
const toolIdentity = (command: string) => {
  const real = fs.realpathSync(command);
  const shared = path.join(
    path.dirname(path.dirname(real)),
    "lib/lean/libleanshared.so"
  );
  return [real, Arr.map([real, shared], identityOf)] as const;
};

const isPlain = (value: unknown) =>
  value === undefined || Predicate.isString(value);
const SCRATCH: ReadonlyArray<string> = [
  "HOME",
  "LEAN_PATH",
  "TEMP",
  "TMP",
  "TMPDIR",
];
const isEmptyDir = (value: unknown): boolean =>
  Predicate.isString(value) &&
  path.isAbsolute(value) &&
  Result.getOrElse(
    Result.try(() => fs.readdirSync(value).length === 0),
    () => false
  );

export interface LeanCompile {
  readonly key: string;
  readonly output: string;
}

export const leanCompile = ({
  command,
  args,
  cwd,
  env,
  extendEnv,
}: {
  readonly command: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd: string;
  readonly env: Readonly<Record<string, unknown>> | undefined;
  readonly extendEnv: boolean | undefined;
}): LeanCompile | undefined => {
  const words = [command, ...args];
  const tool = Arr.findFirst(
    words,
    (word) => path.isAbsolute(word) && /\/bin\/leanc?$/u.test(word)
  );
  if (Option.isNone(tool)) return undefined;
  const isLean = Str.endsWith("/lean")(tool.value);
  const rest = Arr.drop(words, words.indexOf(tool.value) + 1);
  const after = Arr.dropWhile(rest, (word) => word !== (isLean ? "-c" : "-o"));
  const [, output] = after;
  const input = Arr.findLast(rest, Str.endsWith(isLean ? ".lean" : ".c"));
  if (
    env === undefined ||
    extendEnv !== false ||
    !Arr.every(R.values(env), isPlain) ||
    output === undefined ||
    Option.isNone(input) ||
    output === input.value ||
    path.dirname(output) !== cwd ||
    path.dirname(input.value) !== cwd
  )
    return undefined;
  const start = words.length - rest.length;
  const paths = new Set([
    start + rest.indexOf(output),
    start + rest.lastIndexOf(input.value),
    ...(rest.includes("-R") ? [start + rest.indexOf("-R") + 1] : []),
  ]);
  const relocated = (file: string) =>
    path.resolve(file) === file &&
    (file === cwd || Str.startsWith(`${cwd}/`)(file))
      ? { inside: path.relative(cwd, file) }
      : file;
  const unnamed = (value: unknown, name: string) =>
    SCRATCH.includes(name) && isEmptyDir(value) ? { empty: true } : value;
  return {
    output,
    key: sha256(
      JSON.stringify([
        SELF,
        ...toolIdentity(tool.value),
        Arr.map(words, (word, at) => (paths.has(at) ? relocated(word) : word)),
        Arr.map(
          Arr.sortWith(
            R.toEntries(R.map(env, unnamed)),
            ([name]) => name,
            Order.String
          ),
          ([name, value]) => [
            name,
            name === "LEAN_PATH" && Predicate.isString(value)
              ? Arr.map(Str.split(path.delimiter)(value), relocated)
              : value,
          ]
        ),
        sha256(fs.readFileSync(input.value)),
      ])
    ),
  };
};

const ownedDir = (dir: string): boolean => {
  fs.mkdirSync(dir, { mode: 0o700, recursive: true });
  const info = fs.lstatSync(dir);
  return (
    info.isDirectory() &&
    info.uid === process.getuid?.() &&
    (info.mode & 0o077) === 0
  );
};

const isOlder = (file: string, limitMs: number, now: number): boolean =>
  now - (fs.statSync(file, { throwIfNoEntry: false })?.mtimeMs ?? 0) > limitMs;

export const snapshot = ({
  entry,
  scratch,
}: {
  readonly entry: string;
  readonly scratch: string;
}): string => {
  const fd = fs.openSync(
    entry,
    fs.constants.O_RDONLY | fs.constants.O_NOFOLLOW | fs.constants.O_NONBLOCK
  );
  try {
    const info = fs.fstatSync(fd);
    if (!info.isFile())
      throw new Error(`stored output is not a file: ${entry}`);
    const bytes = fs.readFileSync(fd);
    if (bytes.length === 0) throw new Error(`stored output is empty: ${entry}`);
    const file = path.join(fs.mkdtempSync(path.join(scratch, "copy-")), "file");
    fs.writeFileSync(file, bytes, { flag: "wx" });
    fs.chmodSync(file, info.mode & 0o777);
    return file;
  } finally {
    fs.closeSync(fd);
  }
};

const stored = ({
  dir,
  key,
  now,
  scratch,
}: {
  readonly dir: string;
  readonly key: string;
  readonly now: number;
  readonly scratch: string;
}): string | undefined => {
  if (!ownedDir(dir)) return undefined;
  const found = Arr.findFirst(
    fs.readdirSync(dir),
    (entry) =>
      Str.startsWith(`${key}-`)(entry) &&
      !isOlder(path.join(dir, entry), REUSE_MS, now)
  );
  if (Option.isNone(found)) return undefined;
  const file = snapshot({ entry: path.join(dir, found.value), scratch });
  return `${key}-${sha256(fs.readFileSync(file))}` === found.value
    ? file
    : undefined;
};

const restore = (file: string, output: string): void => {
  fs.copyFileSync(file, output, fs.constants.COPYFILE_EXCL);
};

const claim = (lock: string, now: number): boolean => {
  if (isOlder(lock, CLAIM_MS, now))
    fs.rmSync(lock, { force: true, recursive: true });
  return Result.isSuccess(
    Result.try(() => {
      fs.mkdirSync(lock);
    })
  );
};

const storedOrClaimed = (dir: string, key: string) =>
  Effect.gen(function* () {
    if (!ownedDir(dir)) return undefined;
    const lock = path.join(dir, `${key}.lock`);
    const scratch = yield* Effect.acquireRelease(
      Effect.sync(() =>
        fs.mkdtempSync(path.join(os.tmpdir(), "lean-snapshot-"))
      ),
      (made) =>
        Effect.sync(() => {
          fs.rmSync(made, { force: true, recursive: true });
        })
    );
    const claimed = yield* Effect.acquireRelease(
      Effect.sync(() => ({ held: false })),
      ({ held }) =>
        Effect.sync(() => {
          if (held) fs.rmSync(lock, { force: true, recursive: true });
        })
    );
    for (let waited = 0; waited < CLAIM_MS; waited += POLL_MS) {
      const now = yield* Clock.currentTimeMillis;
      const hit = stored({ dir, key, now, scratch });
      if (hit !== undefined) return hit;
      claimed.held = claim(lock, now);
      if (claimed.held) return stored({ dir, key, now, scratch });
      yield* Effect.sleep(POLL_MS);
    }
    return undefined;
  });

const store = ({
  dir,
  compile,
  now,
}: {
  readonly dir: string;
  readonly compile: LeanCompile;
  readonly now: number;
}): void => {
  if (!ownedDir(dir)) return;
  const bytes = fs.readFileSync(compile.output);
  if (bytes.length === 0) return;
  if (bytes.includes(path.dirname(compile.output))) return;
  for (const entry of fs.readdirSync(dir)) {
    const file = path.join(dir, entry);
    if (isOlder(file, EXPIRE_MS, now))
      fs.rmSync(file, { force: true, recursive: true });
  }
  const drafts = fs.mkdtempSync(path.join(dir, "draft-"));
  const draft = path.join(drafts, "output");
  fs.writeFileSync(draft, bytes, { flag: "wx" });
  fs.chmodSync(draft, fs.statSync(compile.output).mode & 0o777);
  const digest = sha256(bytes);
  fs.renameSync(draft, path.join(dir, `${compile.key}-${digest}`));
  fs.rmdirSync(drafts);
};

const storing = (dir: string, compile: LeanCompile) =>
  Effect.map(Clock.currentTimeMillis, (now) => {
    store({ dir, compile, now });
  });

export const reusingCompiles = (dir: string) =>
  Layer.effect(
    CPS.ChildProcessSpawner,
    Effect.map(CPS.ChildProcessSpawner, (real) =>
      CPS.make((command) =>
        Effect.suspend(() => {
          if (command._tag !== "StandardCommand") return real.spawn(command);
          const { cwd } = command.options;
          const compile =
            cwd === undefined
              ? undefined
              : leanCompile({
                  command: command.command,
                  args: Arr.filter(command.args, Predicate.isString),
                  cwd,
                  env: command.options.env,
                  extendEnv: command.options.extendEnv,
                });
          if (compile === undefined) return real.spawn(command);
          return Effect.flatMap(storedOrClaimed(dir, compile.key), (hit) =>
            hit === undefined
              ? Effect.map(real.spawn(command), (handle) =>
                  CPS.makeHandle({
                    ...handle,
                    exitStatus: Effect.tap(handle.exitStatus, (status) =>
                      status._tag === "Exited" && Number(status.code) === 0
                        ? storing(dir, compile)
                        : Effect.void
                    ),
                  })
                )
              : Effect.suspend(() => {
                  restore(hit, compile.output);
                  return real.spawn(
                    ChildProcess.make(DONE, [], { ...command.options })
                  );
                })
          );
        })
      )
    )
  );

export const resolveCompilesDir = (configured: string | undefined): string => {
  if (configured === undefined)
    return path.join(
      os.tmpdir(),
      `proofseam-lean-compiles-${String(process.getuid?.() ?? "")}`
    );
  if (
    !path.isAbsolute(configured) ||
    path.resolve(configured) !== configured ||
    Str.includes("\0")(configured)
  )
    throw new Error(
      "PROOFSEAM_LEAN_COMPILES_DIR must be a canonical absolute path"
    );
  return configured;
};

const COMPILES = resolveCompilesDir(process.env["PROOFSEAM_LEAN_COMPILES_DIR"]);

export const reusingCompile = <A, E, R>({
  run,
  ...command
}: Parameters<typeof leanCompile>[0] & {
  readonly run: Effect.Effect<A, E, R>;
}): Effect.Effect<void, E, R> =>
  Effect.suspend(() => {
    const compile = leanCompile(command);
    if (compile === undefined) return Effect.asVoid(run);
    return Effect.scoped(
      Effect.flatMap(storedOrClaimed(COMPILES, compile.key), (hit) =>
        hit === undefined
          ? Effect.asVoid(Effect.tap(run, () => storing(COMPILES, compile)))
          : Effect.sync(() => {
              restore(hit, compile.output);
            })
      )
    );
  });

export const layer = Layer.provideMerge(
  reusingCompiles(COMPILES),
  NodeServices.layer
);

const exec = promisify(execFile);
export const Archive = Schema.Struct({
  key: Schema.String,
  entries: Schema.Array(
    Schema.Struct({
      name: Schema.String,
      mode: Schema.Int.check(Schema.isBetween({ minimum: 0, maximum: 0o777 })),
      body: Schema.NullOr(Schema.String),
    })
  ),
});
export type Archive = typeof Archive.Type;
type Workspace = ReadonlyMap<string, string>;

const workspaceOf = (dir: string): Workspace =>
  new Map(
    Arr.sortWith(
      Arr.map(
        fs.readdirSync(dir, { recursive: true, withFileTypes: true }),
        (entry) => {
          const file = path.join(entry.parentPath, entry.name);
          if (!entry.isDirectory() && !entry.isFile())
            throw new Error(`not a regular file: ${file}`);
          const mode = String(fs.lstatSync(file).mode & 0o777);
          return [
            path.relative(dir, file),
            entry.isDirectory()
              ? `directory ${mode}`
              : `file ${mode} ${sha256(fs.readFileSync(file))}`,
          ] as const;
        }
      ),
      ([name]) => name,
      Order.String
    )
  );

const outputsOf = (
  steps: ReadonlyArray<ReadonlyArray<string>>
): ReadonlyArray<string> =>
  Arr.flatMap(steps, (step) =>
    Arr.flatMap(step, (word, at) =>
      step[at - 1] === "-o" ? [path.normalize(word)] : []
    )
  );

interface Expected {
  readonly cwd: string;
  readonly key: string;
  readonly before: Workspace;
  readonly outputs: ReadonlyArray<string>;
}

interface Restored {
  readonly name: string;
  readonly mode: number;
  readonly bytes: Uint8Array | undefined;
}

const MAX_NAME_BYTES = 255;
const MAX_PATH_BYTES = 1024;
const isConfined = (name: string): boolean =>
  Arr.every(
    Str.split("/")(name),
    (part) =>
      part !== "" &&
      part !== "." &&
      part !== ".." &&
      !Str.includes("\0")(part) &&
      Buffer.byteLength(part) <= MAX_NAME_BYTES
  );

const checkedEntries = ({
  archive: { key, entries },
  expected,
}: {
  readonly archive: Archive;
  readonly expected: Expected;
}): ReadonlyArray<Restored> => {
  const refuse = (why: string): never => {
    throw new Error(`refused a fixture archive: ${why}`);
  };
  if (key !== expected.key) refuse("it belongs to another build");
  if (entries.length === 0) refuse("it is empty");
  const seen = new Map<string, Restored>();
  const isDirectory = (name: string): boolean => {
    if (name === ".") return true;
    const made = seen.get(name);
    return made === undefined
      ? Str.startsWith("directory ")(expected.before.get(name) ?? "")
      : made.bytes === undefined;
  };
  for (const { name, mode, body } of entries) {
    if (!isConfined(name)) refuse(`${name} leaves the directory`);
    if (Buffer.byteLength(path.join(expected.cwd, name)) >= MAX_PATH_BYTES)
      refuse(`${name} is too long a path`);
    if (expected.before.has(name)) refuse(`${name} replaces an input`);
    if (seen.has(name)) refuse(`${name} appears twice`);
    if (!isDirectory(path.dirname(name)))
      refuse(`${name} has no parent directory`);
    const bytes = body === null ? undefined : Buffer.from(body, "base64");
    if (bytes !== undefined && bytes.toString("base64") !== body)
      refuse(`${name} is not base64`);
    seen.set(name, { name, mode, bytes });
  }
  for (const name of expected.outputs) {
    const output = seen.get(name);
    if (output === undefined) refuse(`it lacks ${name}`);
    else if (output.bytes === undefined) refuse(`${name} is not a file`);
    else if (output.bytes.length === 0) refuse(`${name} has no content`);
  }
  return [...seen.values()];
};

const unpack = (file: string, expected: Expected): void => {
  const entries = checkedEntries({
    archive: Schema.decodeSync(Schema.fromJsonString(Archive))(
      readUtf8Strict(file)
    ),
    expected,
  });
  for (const { name, bytes } of entries) {
    const target = path.join(expected.cwd, name);
    if (bytes === undefined) fs.mkdirSync(target);
    else fs.writeFileSync(target, bytes, { flag: "wx" });
  }
  for (const { name, mode } of Arr.reverse(entries))
    fs.chmodSync(path.join(expected.cwd, name), mode);
};

const pack = (expected: Expected): string | undefined => {
  const { cwd } = expected;
  const after = workspaceOf(cwd);
  for (const [name, digest] of expected.before)
    if (after.get(name) !== digest)
      throw new Error(`the fixture build changed its input ${name}`);
  const archive: Archive = {
    key: expected.key,
    entries: Arr.map(
      Arr.filter([...after.keys()], (name) => !expected.before.has(name)),
      (name) => {
        const file = path.join(cwd, name);
        const info = fs.lstatSync(file);
        return {
          name,
          mode: info.mode & 0o777,
          body: info.isDirectory() ? null : fs.readFileSync(file, "base64"),
        };
      }
    ),
  };
  return Arr.some(
    checkedEntries({ archive, expected }),
    ({ bytes }) => bytes !== undefined && Buffer.from(bytes).includes(cwd)
  )
    ? undefined
    : JSON.stringify(archive);
};

export const buildFixture = ({
  lean,
  cwd,
  steps,
  dir = COMPILES,
}: {
  readonly lean: string;
  readonly cwd: string;
  readonly steps: ReadonlyArray<ReadonlyArray<string>>;
  readonly dir?: string;
}) =>
  Effect.scoped(
    Effect.gen(function* () {
      const env = { PATH: path.dirname(lean), LEAN_PATH: "." };
      const before = workspaceOf(cwd);
      const key = sha256(
        JSON.stringify([SELF, ...toolIdentity(lean), env, steps, [...before]])
      );
      const expected = { cwd, key, before, outputs: outputsOf(steps) };
      const hit = yield* storedOrClaimed(dir, key);
      if (hit !== undefined) {
        unpack(hit, expected);
        return;
      }
      yield* Effect.forEach(
        steps,
        (args) =>
          Effect.tryPromise(() => exec(lean, ["-j1", ...args], { cwd, env })),
        { concurrency: 1, discard: true }
      );
      const archive = pack(expected);
      if (archive === undefined) return;
      const drafts = yield* Effect.acquireRelease(
        Effect.sync(() => fs.mkdtempSync(path.join(os.tmpdir(), "fixture-"))),
        (made) =>
          Effect.sync(() => {
            fs.rmSync(made, { force: true, recursive: true });
          })
      );
      const output = path.join(drafts, "archive.json");
      fs.writeFileSync(output, archive);
      yield* storing(dir, { key, output });
    })
  );
