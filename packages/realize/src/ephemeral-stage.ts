import fsPromises from "node:fs/promises";
import { dirname } from "node:path";

import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Schema from "effect/Schema";

export interface EphemeralStagedFile {
  readonly path: string;
  readonly data: string | Uint8Array;
}

class StageIoError extends Schema.TaggedError<
  StageIoError,
  { readonly brand: unique symbol }
>()("StageIoError", {
  path: Schema.String,
  message: Schema.String,
}) {}

const DEFAULT_STAGE_CONCURRENCY = 8;

const toStageError = (path: string) => (cause: unknown) =>
  StageIoError.make({
    path,
    message: cause instanceof Error ? cause.message : String(cause),
  });

const ensureDir = (dir: string): E.Effect<void, StageIoError> =>
  E.tryPromise({
    try: () => fsPromises.mkdir(dir, { recursive: true }),
    catch: toStageError(dir),
  }).pipe(E.asVoid);

const writeExclusive = (
  file: EphemeralStagedFile
): E.Effect<void, StageIoError> =>
  E.acquireUseRelease(
    E.tryPromise({
      try: () => fsPromises.open(file.path, "wx"),
      catch: toStageError(file.path),
    }),
    (handle) =>
      E.tryPromise({
        try: () => handle.writeFile(file.data),
        catch: toStageError(file.path),
      }),
    (handle) =>
      E.tryPromise({
        try: () => handle.close(),
        catch: toStageError(file.path),
      }).pipe(E.catchTag("StageIoError", () => E.void))
  );

export const writeStagedFile = (file: EphemeralStagedFile): E.Effect<boolean> =>
  ensureDir(dirname(file.path)).pipe(
    E.andThen(writeExclusive(file)),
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
  const concurrency = arg.concurrency ?? DEFAULT_STAGE_CONCURRENCY;
  const dirs = A.dedupe(A.map(arg.files, (f) => dirname(f.path)));
  return E.forEach(dirs, ensureDir, { concurrency, discard: true }).pipe(
    E.andThen(
      E.forEach(arg.files, writeExclusive, { concurrency, discard: true })
    ),
    E.as(true),
    E.catchTag("StageIoError", () => E.succeed(false))
  );
};
