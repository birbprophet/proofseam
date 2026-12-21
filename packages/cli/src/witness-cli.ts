#!/usr/bin/env node
import { runCli } from "@proofseam/core/witness";
import * as Cause from "effect/Cause";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";

if (import.meta.main) {
  const ex = await E.runPromiseExit(runCli(process.argv.slice(2)));
  const ok = Exit.isSuccess(ex);
  const em = ok ? "" : String(Cause.squash(ex.cause));
  const out = ok ? `${ex.value.output}\n` : `witness: ${em}\n`;
  (ok ? process.stdout : process.stderr).write(out);
  process.exitCode = ok ? ex.value.exitCode : 1;
}
