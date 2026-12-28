import { readFileSync } from "node:fs";
import { join } from "node:path";

import { writeFileAtomic } from "@milkenjoyer/lint/fs-atomic";
import { runCli } from "@proofseam/cli";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as FileSystem from "effect/FileSystem";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  LOCK_PATH,
  LOCK_SOURCES,
  observeLock,
  relock,
} from "./workflow-observer.ts";

class ContractLockError extends Schema.TaggedError<
  ContractLockError,
  { readonly brand: unique symbol }
>()("ContractLockError", {
  code: Schema.Literals(["lock-refused", "lock-weakened", "source-unreadable"]),
  message: Schema.String,
}) {}

export interface Relock {
  readonly base: string;
  readonly head: string;
}
const APPROVED_RELOCK: Relock = {
  base: "sha256:49b8861f465b2a4145d42ff6f5b28defc37ccfb41b2d2e785a552256d6770b16",
  head: "sha256:d96cc438e2213876cbe5abb7c65d775e615dcc3ccd969f2429dc58321e9b867d",
};

const isApprovedRelock = (input: {
  readonly base: string | undefined;
  readonly head: C.ContractLockManifest;
  readonly approved: Relock;
}): boolean => {
  if (input.base === undefined) return false;
  const base = C.decodeContractLockManifestJson(input.base);
  return (
    Result.isSuccess(base) &&
    base.success.manifestDigest === input.approved.base &&
    input.head.manifestDigest === input.approved.head
  );
};

export const lockResult = <A>(result: Result.Result<A, string>) =>
  Result.isFailure(result)
    ? Effect.fail(
        ContractLockError.make({
          code: "lock-refused",
          message: result.failure,
        })
      )
    : Effect.succeed(result.success);

const encodeObserved = Schema.encodeEffect(
  Schema.fromJsonString(Schema.Array(C.ObservedInvariant))
);
const encodeManifest = Schema.encodeEffect(
  Schema.fromJsonString(C.ContractLockManifest, { space: 2 })
);

const load = (root: string) =>
  Effect.gen(function* () {
    const read = (file: string) =>
      Effect.try({
        try: () =>
          new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(
            readFileSync(join(root, file))
          ),
        catch: () =>
          ContractLockError.make({
            code: "source-unreadable",
            message: `cannot read ${file}`,
          }),
      });
    const rawLock = yield* read(LOCK_PATH);
    const manifest = yield* lockResult(
      C.decodeContractLockManifestJson(rawLock)
    );
    const raw = {
      workflow: yield* read(LOCK_SOURCES.workflow),
      checks: yield* read(LOCK_SOURCES.checks),
      scripts: yield* read(LOCK_SOURCES.scripts),
      tasks: yield* read(LOCK_SOURCES.tasks),
    };
    return { manifest, raw };
  });

const enforceAgainst = (input: {
  readonly root: string;
  readonly loaded: Effect.Success<ReturnType<typeof load>>;
  readonly base: string | undefined;
  readonly relocked: boolean;
}) =>
  Effect.gen(function* () {
    const { root, loaded, base, relocked } = input;
    const observed = yield* lockResult(observeLock(loaded));
    const fs = yield* FileSystem.FileSystem;
    const temp = yield* fs.makeTempDirectoryScoped({
      prefix: "contract-lock-",
    });
    const dir = yield* fs.realPath(temp);
    const files = {
      observed: join(dir, "observed.json"),
      base: join(dir, "base.json"),
    };
    const observedJson = yield* encodeObserved(observed);
    yield* writeFileAtomic(files.observed, observedJson);
    if (base !== undefined) yield* writeFileAtomic(files.base, base);
    const gate = yield* runCli([
      "gate",
      "contract-lock",
      "--manifest",
      join(root, LOCK_PATH),
      ...(base === undefined ? [] : ["--base-manifest", files.base]),
      "--observed",
      files.observed,
      "--cwd",
      root,
      "--json",
    ]);
    const verdict = yield* Schema.decodeUnknownEffect(C.ContractLockVerdict)(
      gate.gate?.verdict
    );
    if (gate.exitCode !== 0 || !verdict.accepted)
      return yield* ContractLockError.make({
        code: "lock-weakened",
        message: `the CI contract is weaker than ${LOCK_PATH}: ${Arr.join(
          Arr.map(verdict.violations, (v) => `[${v.code}] ${v.message}`),
          "; "
        )}. Restore it. New checks, scripts, and tasks can be locked with \`vp run contract:lock --write ID...\`.`,
      });
    return { ...verdict, relocked };
  }).pipe(Effect.scoped);

export const enforceLock = (input: {
  readonly root: string;
  readonly base: string | undefined;
  readonly approved?: Relock;
}) =>
  Effect.gen(function* () {
    const { root, base } = input;
    const approved = input.approved ?? APPROVED_RELOCK;
    const loaded = yield* load(root);
    const relocked = isApprovedRelock({
      base,
      head: loaded.manifest,
      approved,
    });
    return yield* enforceAgainst({
      root,
      loaded,
      base: relocked ? undefined : base,
      relocked,
    });
  });

export interface LockEdit {
  readonly add: ReadonlyArray<string>;
  readonly replace: ReadonlyArray<string>;
}
export const parseLockArgs = (
  args: ReadonlyArray<string>
): Result.Result<LockEdit | undefined, string> => {
  const [mode, ...ids] = args;
  if (mode === undefined) return Result.succeed(undefined);
  const [add, replace] = Arr.span(ids, (id) => id !== "--replace");
  const edit = { add, replace: Arr.drop(replace, 1) };
  const valid =
    mode === "--write" &&
    !Arr.some([...edit.add, ...edit.replace], Str.startsWith("-")) &&
    (replace.length === 0 || edit.replace.length > 0);
  return valid
    ? Result.succeed(edit)
    : Result.fail(
        "usage: vp run contract:lock [--write [ID...] [--replace ID...]]"
      );
};

export const writeLock = ({
  root,
  add,
  replace,
}: LockEdit & { readonly root: string }) =>
  Effect.gen(function* () {
    const next = yield* lockResult(
      relock({ ...(yield* load(root)), add, replace })
    );
    const nextJson = yield* encodeManifest(next);
    yield* writeFileAtomic(join(root, LOCK_PATH), `${nextJson}\n`);
  });
