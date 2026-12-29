import { lstatSync, realpathSync } from "node:fs";
import { fileURLToPath } from "node:url";

import * as Result from "effect/Result";

import { checkTcbManifest } from "./tcb-manifest-guard/check.ts";

const rawRoot =
  process.argv[2] ?? fileURLToPath(new URL("../../../", import.meta.url));
const rootResult = Result.try({
  try: () => {
    const stat = lstatSync(rawRoot);
    if (!stat.isDirectory()) {
      return Result.fail(`repository root is not a directory: ${rawRoot}`);
    }
    return Result.succeed(realpathSync.native(rawRoot));
  },
  catch: (error) =>
    `cannot inspect repository root: ${error instanceof Error ? error.message : String(error)}`,
});
const resolved = Result.flatMap(rootResult, (inner) => inner);
if (Result.isFailure(resolved)) {
  process.stdout.write(`tcb manifest guard: ${resolved.failure}\n`);
  process.exitCode = 1;
} else {
  const { exitCode, text } = checkTcbManifest(resolved.success);
  process.stdout.write(text);
  process.exitCode = exitCode;
}
