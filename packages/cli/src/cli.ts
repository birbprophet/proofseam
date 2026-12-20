#!/usr/bin/env node
import { main } from "./index.ts";

if (import.meta.main) {
  process.exitCode = await main(process.argv.slice(2));
}
