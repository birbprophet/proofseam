import { realpathSync } from "node:fs";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import {
  enforceLock,
  lockResult,
  parseLockArgs,
  writeLock,
} from "./workflow-lock.ts";

const ROOT = realpathSync(fileURLToPath(new URL("../../../", import.meta.url)));

const check = Effect.gen(function* () {
  const verdict = yield* enforceLock({ root: ROOT, base: undefined });
  process.stdout.write(
    `contract lock: ${String(verdict.checkedInvariants.length)} invariants hold\n`
  );
});

const main = Effect.gen(function* () {
  const edit = yield* lockResult(parseLockArgs(Arr.drop(process.argv, 2)));
  yield* edit === undefined ? check : writeLock({ root: ROOT, ...edit });
});

await Effect.runPromise(main.pipe(Effect.provide(NodeServices.layer)));
