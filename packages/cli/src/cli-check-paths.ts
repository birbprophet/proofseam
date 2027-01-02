import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as T from "effect/String";

import { cliCheckChecksOps } from "./cli-check-checks.ts";
import { cliCheckSupportOps } from "./cli-check-support.ts";
import * as Sh from "./cli-shared.ts";

const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });
const verifyOutputPath = (cwd: string, rel: string) => {
  const abs = path.resolve(cwd, rel);
  if (Sh.insideCwd({ cwd, file: abs }) === undefined)
    return E.fail(cf("config", `Output path escapes repo root: ${rel}`));
  const parts = T.split(path.sep)(path.relative(cwd, abs));
  let cur = cwd;
  for (let i = 0; i < parts.length; i += 1) {
    cur = path.join(cur, parts[i] ?? "");
    const stRes = R.try({
      try: () => fs.lstatSync(cur, { throwIfNoEntry: false }),
      catch: () => `Unable to inspect output path: ${rel}`,
    });
    if (R.isFailure(stRes)) return E.fail(cf("io", stRes.failure));
    const st = stRes.success;
    if (st === undefined) return E.succeed(abs);
    if (st.isSymbolicLink())
      return E.fail(
        cf("config", `Output path must not traverse a symlink: ${rel}`)
      );
    const statErr = cliCheckSupportOps.checkOutputStat(
      st,
      i === parts.length - 1,
      rel
    );
    if (statErr !== undefined) return E.fail(cf("config", statErr));
  }
  return E.succeed(abs);
};

const runBoundaryGateCheck = (cwd: string, rel: string) =>
  cliCheckChecksOps.isolateDeclaredCheck(
    "gate:boundary",
    rel,
    E.gen(function* () {
      const decoded = yield* cliCheckChecksOps.decodeBoundaryGateFile(cwd, rel);
      if (R.isFailure(decoded))
        return cliCheckChecksOps.checkOut(
          "gate:boundary",
          rel,
          false,
          1,
          decoded.failure
        );
      const targetCwd = path.resolve(cwd, decoded.success.cwd);
      if (
        targetCwd !== cwd &&
        Sh.insideCwd({ cwd, file: targetCwd }) === undefined
      )
        return cliCheckChecksOps.checkOut(
          "gate:boundary",
          rel,
          false,
          1,
          `Boundary gate cwd escapes repo root: ${decoded.success.cwd}`
        );
      return cliCheckChecksOps.finishBoundaryGate(
        rel,
        targetCwd,
        decoded.success
      );
    })
  );

const traceDiffArgs = E.fnUntraced(function* (
  cwd: string,
  diff: C.TraceDiffCheckConfig,
  auditTimeoutMs: number | undefined
) {
  yield* cliCheckChecksOps.validateTraceDiffInputs(cwd, diff, verifyOutputPath);
  const timeoutMs = auditTimeoutMs ?? diff.auditTimeoutMs;
  return cliCheckChecksOps.formatTraceDiffArgs(cwd, diff, timeoutMs);
});

const checkTraceAuditEntrypoints = (cwd: string, raw: string) =>
  E.gen(function* () {
    const parsed = C.parseStrictJson(raw);
    if (R.isFailure(parsed) || !Sh.isRec(parsed.success)) return;
    const seams = parsed.success["seams"];
    if (!A.isArray(seams)) return;
    for (const seam of seams) {
      if (!Sh.isRec(seam)) continue;
      for (const key of ["referenceEntrypoint", "portEntrypoint"] as const) {
        const entry = seam[key];
        if (typeof entry !== "string") continue;
        const abs = path.resolve(cwd, entry);
        if (Sh.insideCwd({ cwd, file: abs }) === undefined)
          return yield* cf(
            "config",
            `Trace audit entrypoint escapes repo root: ${entry}`
          );
        yield* cliCheckSupportOps.checkUnlinkedEntrypoint(abs, entry);
      }
    }
  });

export const cliCheckPathOps = {
  cf,
  runBoundaryGateCheck,
  traceDiffArgs,
  checkTraceAuditEntrypoints,
};
