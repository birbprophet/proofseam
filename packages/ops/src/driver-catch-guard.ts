import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";

import * as driver from "../../core/src/verifier/lean-driver.ts";
import {
  auditDriver,
  DRIVER_PATH,
  DRIVER_PATHS,
  guardVerdict,
} from "./driver-catch-guard/source.ts";

const root = new URL("../../../", import.meta.url);
const readDriver = (rel: string): string =>
  readFileSync(fileURLToPath(new URL(rel, root)), "utf8");
const { exitCode, text } = guardVerdict(
  auditDriver({
    source: readDriver(DRIVER_PATH),
    sources: Arr.map(
      Arr.filter(DRIVER_PATHS, (rel) => rel !== DRIVER_PATH),
      (rel) => ({ path: rel, source: readDriver(rel) })
    ),
    composed: driver,
  })
);
process.stdout.write(text);
process.exitCode = exitCode;
