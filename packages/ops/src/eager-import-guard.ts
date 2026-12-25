import { fileURLToPath } from "node:url";

import { checkEagerImports } from "./eager-import-guard/check.ts";

const { exitCode, text } = checkEagerImports(
  process.argv[2] ?? fileURLToPath(new URL("../../../", import.meta.url))
);
process.stdout.write(text);
process.exitCode = exitCode;
