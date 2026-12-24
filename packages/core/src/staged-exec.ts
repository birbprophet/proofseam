import {
  closeSync,
  constants,
  fstatSync,
  lstatSync,
  openSync,
  readdirSync,
  readFileSync,
  readlinkSync,
  realpathSync,
} from "node:fs";
import * as P from "node:path";

import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import * as C from "./contract/index.ts";

export class StagedExecError extends Schema.TaggedError<
  StagedExecError,
  { readonly brand: unique symbol }
>()("StagedExecError", {
  code: Schema.Literals([
    "unresolved",
    "unreadable",
    "not-executable",
    "changed",
    "unverified",
    "exposed",
  ]),
  path: Schema.String,
  message: Schema.String,
}) {}

export interface StagedIdentity {
  readonly path: string;
  readonly sha256: C.Sha256Digest;
}
export interface StagedExec extends StagedIdentity {
  readonly bytes: Uint8Array;
}
type Staged<A> = Result.Result<A, StagedExecError>;

const OPEN_FLAGS =
  constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK;
const CHUNK_BYTES = 1_048_576;
const PINS = new Map<string, StagedIdentity>();

const REASONS = {
  unresolved: "Executable is not an absolute path that resolves",
  unreadable: "Executable cannot be read without following links",
  "not-executable": "Staged executable is not an executable file",
  changed: "Executable changed after verification",
  unverified: "Executable has no verified private identity",
  exposed: "Executable is inside the writable stage",
} as const;
export const refuseExec = (i: {
  readonly code: keyof typeof REASONS;
  readonly path: string;
}) => StagedExecError.make({ ...i, message: `${REASONS[i.code]}: ${i.path}` });

const readOnce = (path: string): Staged<StagedExec> =>
  Result.flatMap(
    Result.try({
      try: () => openSync(path, OPEN_FLAGS),
      catch: () => refuseExec({ code: "unreadable", path }),
    }),
    (fd) => {
      const read = Result.try({
        try: () => {
          const st = fstatSync(fd);
          return st.isFile() && (st.mode & 0o111) !== 0
            ? readFileSync(fd)
            : undefined;
        },
        catch: () => refuseExec({ code: "unreadable", path }),
      });
      Result.try(() => closeSync(fd));
      return Result.flatMap(read, (bytes) =>
        bytes === undefined
          ? Result.fail(refuseExec({ code: "not-executable", path }))
          : Result.succeed({ path, sha256: C.sha256Digest(bytes), bytes })
      );
    }
  );
const canonical = (command: string): Staged<string> =>
  P.isAbsolute(command)
    ? Result.try({
        try: () => realpathSync(command),
        catch: () => refuseExec({ code: "unresolved", path: command }),
      })
    : Result.fail(refuseExec({ code: "unresolved", path: command }));

export const resolveStagedExec = (command: string): Staged<StagedExec> =>
  Result.map(Result.flatMap(canonical(command), readOnce), (exec) => {
    const identity = { path: exec.path, sha256: exec.sha256 };
    PINS.set(command, identity).set(exec.path, identity);
    return exec;
  });

export const readStagedExec = (identity: StagedIdentity): Staged<StagedExec> =>
  Result.flatMap(readOnce(identity.path), (exec) =>
    exec.sha256 === identity.sha256
      ? Result.succeed(exec)
      : Result.fail(refuseExec({ code: "changed", path: identity.path }))
  );

export const pinnedIdentity = (
  command: string
): Staged<StagedIdentity | undefined> =>
  Result.flatMap(canonical(command), (path) => {
    const known = PINS.get(command) ?? PINS.get(path);
    return known === undefined || known.path === path
      ? Result.succeed(known)
      : Result.fail(refuseExec({ code: "changed", path: command }));
  });

export const readPinnedExec = (command: string): Staged<StagedExec> =>
  Result.flatMap(pinnedIdentity(command), (identity) =>
    identity === undefined
      ? Result.fail(refuseExec({ code: "unverified", path: command }))
      : readStagedExec(identity)
  );

export const isBelow = (i: { readonly root: string; readonly path: string }) =>
  Str.startsWith(i.root === P.sep ? P.sep : `${i.root}${P.sep}`)(i.path);

type BindOf = (path: string) => string;
const bindEntry = (i: {
  readonly from: string;
  readonly to: string;
  readonly bind: BindOf;
}) => {
  const st = lstatSync(i.from, { throwIfNoEntry: false });
  if (st?.isSymbolicLink() === true)
    return ["--symlink", readlinkSync(i.from), i.to];
  return st?.isDirectory() === true || st?.isFile() === true
    ? [`${i.bind(i.from)}-try`, i.from, i.to]
    : [];
};

export const bindAround = (i: {
  readonly root: string;
  readonly target: string;
  readonly command: string;
  readonly bind: BindOf;
  readonly crowded?: {
    readonly limit: number;
    readonly alias: string;
    readonly mentions: string;
  };
}): ReadonlyArray<string> => {
  if (!isBelow({ root: i.root, path: i.command }))
    return [i.bind(i.root), i.root, i.target];
  const out: Array<string> = [];
  let [from, to] = [i.root, i.target];
  for (const next of Str.split(P.sep)(P.relative(i.root, i.command))) {
    const names = Result.getOrElse(
      Result.try(() => readdirSync(from)),
      (): Array<string> => []
    );
    const crowd =
      i.crowded !== undefined && names.length > i.crowded.limit
        ? { ...i.crowded, alias: P.join(i.crowded.alias, from) }
        : undefined;
    if (crowd !== undefined) out.push(i.bind(from), from, crowd.alias);
    for (const name of names) {
      if (name === next) continue;
      if (
        crowd !== undefined &&
        !Str.includes(P.join(from, name))(crowd.mentions)
      ) {
        out.push("--symlink", P.join(crowd.alias, name), P.join(to, name));
        continue;
      }
      const entry = Result.try(() =>
        bindEntry({
          from: P.join(from, name),
          to: P.join(to, name),
          bind: i.bind,
        })
      );
      if (Result.isSuccess(entry)) out.push(...entry.success);
    }
    from = P.join(from, next);
    to = P.join(to, next);
  }
  return out;
};

export const stageArgs = (i: {
  readonly fd: number;
  readonly target: string;
}): ReadonlyArray<string> => [
  "--perms",
  "0555",
  "--ro-bind-data",
  String(i.fd),
  i.target,
  "--remount-ro",
  "/",
];

export const stageInput = (bytes: Uint8Array) => ({
  type: "input" as const,
  stream: Stream.fromIterable(
    Arr.makeBy(Math.ceil(bytes.byteLength / CHUNK_BYTES), (n) =>
      bytes.subarray(n * CHUNK_BYTES, (n + 1) * CHUNK_BYTES)
    )
  ),
});
