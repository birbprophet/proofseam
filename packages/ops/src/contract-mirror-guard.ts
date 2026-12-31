import { fileURLToPath } from "node:url";

import { checkContractMirror } from "./contract-mirror-guard/check.ts";

const { exitCode, text } = checkContractMirror(
  process.argv[2] ?? fileURLToPath(new URL("../../../", import.meta.url))
);
process.stdout.write(text);
process.exitCode = exitCode;
