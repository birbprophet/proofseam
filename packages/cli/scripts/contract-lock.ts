import { readFileSync, realpathSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import { writeFileAtomic } from "@milkenjoyer/lint/fs-atomic";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as FileSystem from "effect/FileSystem";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

import { runCli } from "../src/index.ts";
import {
  LOCK_PATH,
  observeWorkflow,
  relock,
  WORKFLOW_PATH,
} from "./workflow-observer.ts";

const ROOT = realpathSync(fileURLToPath(new URL("../../../", import.meta.url)));

class ContractLockError extends Schema.TaggedError<
  ContractLockError,
  { readonly brand: unique symbol }
>()("ContractLockError", { message: Schema.String }) {}

const orFail = <A>(result: Result.Result<A, string>) =>
  Result.isFailure(result)
    ? Effect.fail(ContractLockError.make({ message: result.failure }))
    : Effect.succeed(result.success);

const observe = Effect.suspend(() =>
  orFail(observeWorkflow(readFileSync(join(ROOT, WORKFLOW_PATH), "utf8")))
);

const check = Effect.gen(function* () {
  const observed = yield* observe;
  const fs = yield* FileSystem.FileSystem;
  const dir = yield* fs.makeTempDirectoryScoped({ prefix: "contract-lock-" });
  const file = join(dir, "observed.json");
  yield* writeFileAtomic(file, JSON.stringify([observed]));
  const gate = yield* runCli([
    "gate",
    "contract-lock",
    "--manifest",
    join(ROOT, LOCK_PATH),
    "--observed",
    file,
    "--cwd",
    ROOT,
    "--json",
  ]);
  if (gate.exitCode !== 0 || gate.gate?.ok !== true)
    return yield* ContractLockError.make({
      message: `${WORKFLOW_PATH} breaks ${LOCK_PATH}: ${gate.output}\nRestore it, or run \`vp run contract:lock --write\` to disclose the change in the diff.`,
    });
  process.stdout.write(`${gate.output}\n`);
}).pipe(Effect.scoped);

const write = Effect.gen(function* () {
  const observed = yield* observe;
  const file = join(ROOT, LOCK_PATH);
  const manifest = yield* orFail(
    C.decodeContractLockManifestJson(readFileSync(file, "utf8"))
  );
  const next = yield* orFail(relock({ manifest, observed }));
  yield* writeFileAtomic(file, `${JSON.stringify(next, null, 2)}\n`);
});

await Effect.runPromise(
  (process.argv.includes("--write") ? write : check).pipe(
    Effect.provide(NodeServices.layer)
  )
);
