import { realpathSync } from "node:fs";
import { fileURLToPath } from "node:url";

import { checkWorkflowHygiene } from "./workflow-hygiene-guard/check.ts";

const root = realpathSync(
  process.argv[2] ?? fileURLToPath(new URL("../../../", import.meta.url))
);
const { exitCode, text } = checkWorkflowHygiene(root);
process.stdout.write(text);
process.exitCode = exitCode;
