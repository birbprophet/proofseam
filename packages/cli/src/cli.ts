#!/usr/bin/env node
import { isMainThread } from "node:worker_threads";

import { main } from "./index.ts";

if (import.meta.main && isMainThread) {
  process.exitCode = await main(process.argv.slice(2));
}
