import { realpathSync } from "node:fs";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { baseFile } from "./merge-base.ts";
import { enforceLock, lockResult, writeLock } from "./workflow-lock.ts";
import { LOCK_PATH } from "./workflow-observer.ts";

const ROOT = realpathSync(fileURLToPath(new URL("../../../", import.meta.url)));

const check = Effect.gen(function* () {
  const base = yield* lockResult(
    yield* baseFile({ root: ROOT, file: LOCK_PATH })
  );
  const verdict = yield* enforceLock({ root: ROOT, base });
  process.stdout.write(
    `contract lock: ${String(verdict.checkedInvariants.length)} invariants hold; ${base === undefined ? "no lock at the merge base" : "not weaker than the merge base"}\n`
  );
});

const [mode, ...add] = Arr.drop(process.argv, 2);
await Effect.runPromise(
  (mode === "--write" ? writeLock({ root: ROOT, add }) : check).pipe(
    Effect.provide(NodeServices.layer)
  )
);
