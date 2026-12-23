import { readFileSync } from "node:fs";
import { join } from "node:path";

import { writeFileAtomic } from "@milkenjoyer/lint/fs-atomic";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as FileSystem from "effect/FileSystem";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

import { runCli } from "../src/index.ts";
import {
  LOCK_PATH,
  LOCK_SOURCES,
  observeLock,
  relock,
} from "./workflow-observer.ts";

class ContractLockError extends Schema.TaggedError<
  ContractLockError,
  { readonly brand: unique symbol }
>()("ContractLockError", { message: Schema.String }) {}

export const lockResult = <A>(result: Result.Result<A, string>) =>
  Result.isFailure(result)
    ? Effect.fail(ContractLockError.make({ message: result.failure }))
    : Effect.succeed(result.success);

const load = (root: string) =>
  Effect.gen(function* () {
    const read = (file: string) =>
      Effect.try({
        try: () => readFileSync(join(root, file), "utf8"),
        catch: () => ContractLockError.make({ message: `cannot read ${file}` }),
      });
    const manifest = yield* lockResult(
      C.decodeContractLockManifestJson(yield* read(LOCK_PATH))
    );
    const raw = {
      workflow: yield* read(LOCK_SOURCES.workflow),
      checks: yield* read(LOCK_SOURCES.checks),
      scripts: yield* read(LOCK_SOURCES.scripts),
      tasks: yield* read(LOCK_SOURCES.tasks),
    };
    return { manifest, raw };
  });

export const enforceLock = (input: {
  readonly root: string;
  readonly base: string | undefined;
}) =>
  Effect.gen(function* () {
    const { root, base } = input;
    const observed = yield* lockResult(observeLock(yield* load(root)));
    const fs = yield* FileSystem.FileSystem;
    const dir = yield* fs.makeTempDirectoryScoped({ prefix: "contract-lock-" });
    const files = {
      observed: join(dir, "observed.json"),
      base: join(dir, "base.json"),
    };
    yield* writeFileAtomic(files.observed, JSON.stringify(observed));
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
        message: `the CI contract is weaker than ${LOCK_PATH}: ${Arr.join(
          Arr.map(verdict.violations, (v) => `[${v.code}] ${v.message}`),
          "; "
        )}. Restore it. New jobs, steps, checks, scripts, and tasks can be locked with \`vp run contract:lock --write ID...\`.`,
      });
    return verdict;
  }).pipe(Effect.scoped);

export const writeLock = ({
  root,
  add,
}: {
  readonly root: string;
  readonly add: ReadonlyArray<string>;
}) =>
  Effect.gen(function* () {
    const next = yield* lockResult(relock({ ...(yield* load(root)), add }));
    yield* writeFileAtomic(
      join(root, LOCK_PATH),
      `${JSON.stringify(next, null, 2)}\n`
    );
  });
