import { realpathSync } from "node:fs";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { checkSpecs } from "./specs-anchors.ts";

const root = realpathSync(
  process.argv[2] ?? fileURLToPath(new URL("../../../", import.meta.url))
);
const before = await Effect.runPromise(Config.option(Config.String("BASE")));
const verdict = checkSpecs({
  root,
  before: Option.getOrUndefined(Option.filter(before, Str.isNonEmpty)),
});
const lines = Result.isSuccess(verdict) ? [verdict.success] : verdict.failure;
process.stdout.write(
  Arr.join(
    Arr.map(lines, (line) => `specs anchors: ${line}\n`),
    ""
  )
);
process.exitCode = Result.isSuccess(verdict) ? 0 : 1;
