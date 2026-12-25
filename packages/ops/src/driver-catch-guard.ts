import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

import * as driver from "../../core/src/verifier/lean-driver.ts";
import {
  DRIVER_PATH,
  auditDriver,
  guardVerdict,
} from "./driver-catch-guard/source.ts";

const root = new URL("../../../", import.meta.url);
const { exitCode, text } = guardVerdict(
  auditDriver({
    source: readFileSync(fileURLToPath(new URL(DRIVER_PATH, root)), "utf8"),
    composed: driver,
  })
);
process.stdout.write(text);
process.exitCode = exitCode;
