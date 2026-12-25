import { realpathSync } from "node:fs";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";

import { checkSpecs, configuredRefs } from "./specs-anchors.ts";
import moves from "./specs-moves.json" with { type: "json" };

const root = realpathSync(
  process.argv[2] ?? fileURLToPath(new URL("../../../", import.meta.url))
);
const setting = (name: string) =>
  Effect.map(Config.option(Config.String(name)), Option.getOrUndefined);
const verdict = configuredRefs(
  await Effect.runPromise(
    Effect.all(
      {
        base: setting("BASE"),
        eventName: setting("GITHUB_EVENT_NAME"),
        eventPath: setting("GITHUB_EVENT_PATH"),
      },
      { concurrency: 1 }
    )
  )
).pipe(
  Result.mapError((problem): ReadonlyArray<string> => [problem]),
  Result.flatMap((configured) => checkSpecs({ root, configured, moves }))
);
const lines = Result.isSuccess(verdict) ? [verdict.success] : verdict.failure;
process.stdout.write(
  Arr.join(
    Arr.map(lines, (line) => `specs anchors: ${line}\n`),
    ""
  )
);
process.exitCode = Result.isSuccess(verdict) ? 0 : 1;
