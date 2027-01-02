import { readFileSync } from "node:fs";
import { join } from "node:path";

import { writeFileAtomic } from "@milkenjoyer/lint/fs-atomic";
import { readGovernanceFileStatus, runCli } from "@proofseam/cli";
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

const isApprovedRelock = (input: {
  readonly base: string | undefined;
  readonly head: C.ContractLockManifest;
  readonly approved: Relock | undefined;
}): boolean => {
  if (input.base === undefined || input.approved === undefined) return false;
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
    const loaded = yield* load(root);
    const relocked = isApprovedRelock({
      base,
      head: loaded.manifest,
      approved: input.approved,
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
        "usage: vp run contract:lock [--write [ID...] [--replace ID...]] (use governance:PATH for a locked governance file)"
      );
};

const refreshGovernance = (
  root: string,
  manifest: C.ContractLockManifest,
  replace: ReadonlyArray<string>
) =>
  Result.gen(function* () {
    const requested = Arr.filter(replace, Str.startsWith("governance:"));
    const pending = new Set(requested);
    if (pending.size !== requested.length)
      return yield* Result.fail("duplicate governance replacement");
    const governanceFiles: Array<C.GovernanceFileLock> = [];
    for (const entry of manifest.governanceFiles ?? []) {
      const id = `governance:${entry.path}`;
      if (entry.path === LOCK_PATH)
        return yield* Result.fail(`cannot lock ${LOCK_PATH} as governance`);
      const current = readGovernanceFileStatus({ cwd: root, file: entry.path });
      if (current.status !== "present")
        return yield* Result.fail(
          `Cannot lock ${entry.path}: ${current.status}`
        );
      if (pending.delete(id))
        governanceFiles.push({ ...entry, sha256: current.sha256 });
      else if (current.sha256 !== entry.sha256)
        return yield* Result.fail(
          `Stale governance digest for ${entry.path}. Restore it or run \`vp run contract:lock --write --replace ${id}\``
        );
      else governanceFiles.push(entry);
    }
    if (pending.size > 0)
      return yield* Result.fail(
        `unknown governance file: ${Arr.join([...pending], ", ")}`
      );
    if (requested.length === 0) return manifest;
    const next = { ...manifest, governanceFiles };
    return { ...next, manifestDigest: C.computeContractLockDigest(next) };
  });

export const writeLock = ({
  root,
  add,
  replace,
}: LockEdit & { readonly root: string }) =>
  Effect.gen(function* () {
    const loaded = yield* load(root);
    const locked = new Set(
      Arr.map(loaded.manifest.invariants, (entry) => entry.id)
    );
    const unknown = Arr.filter(
      replace,
      (id) => !Str.startsWith("governance:")(id) && !locked.has(id)
    );
    if (unknown.length > 0)
      return yield* ContractLockError.make({
        code: "lock-refused",
        message: `--replace names no locked invariant or governance file: ${Arr.join(unknown, ", ")}`,
      });
    const next = yield* lockResult(relock({ ...loaded, add, replace }));
    const updated = yield* lockResult(refreshGovernance(root, next, replace));
    const nextJson = yield* encodeManifest(updated);
    yield* writeFileAtomic(join(root, LOCK_PATH), `${nextJson}\n`);
  });
