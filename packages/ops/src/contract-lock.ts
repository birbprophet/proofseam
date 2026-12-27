import { realpathSync } from "node:fs";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { baseFile } from "./merge-base.ts";
import {
  enforceLock,
  lockResult,
  parseLockArgs,
  writeLock,
} from "./workflow-lock.ts";
import { LOCK_PATH } from "./workflow-observer.ts";

const ROOT = realpathSync(fileURLToPath(new URL("../../../", import.meta.url)));

const check = Effect.gen(function* () {
  const rawBase = yield* baseFile({ root: ROOT, file: LOCK_PATH });
  const base = yield* lockResult(rawBase);
  const verdict = yield* enforceLock({ root: ROOT, base });
  const unchanged =
    base === undefined
      ? "no lock at the merge base"
      : "not weaker than the merge base";
  const against = verdict.relocked
    ? "re-locked from the merge base with owner approval"
    : unchanged;
  process.stdout.write(
    `contract lock: ${String(verdict.checkedInvariants.length)} invariants hold; ${against}\n`
  );
});

const main = Effect.gen(function* () {
  const edit = yield* lockResult(parseLockArgs(Arr.drop(process.argv, 2)));
  yield* edit === undefined ? check : writeLock({ root: ROOT, ...edit });
});

await Effect.runPromise(main.pipe(Effect.provide(NodeServices.layer)));
