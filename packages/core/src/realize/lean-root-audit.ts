import { randomBytes } from "node:crypto";
import { homedir } from "node:os";
import { join } from "node:path";

import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as Str from "effect/String";

import { readUtf8Strict } from "../strict-utf8.ts";
import { LAKE_GIT_ENV, withLakeWorkspaceLock } from "./lake-lock.ts";
import {
  buildLakeWfailArgs,
  checkLakeWfailOutput,
  parsePrintAxiomsOutput,
  renderPrintAxiomsScript,
} from "./lean-root-audit/axioms.ts";
import { runToolchainProc } from "./lean-root-audit/proc.ts";
import { scanLeanRootZeroSorry } from "./lean-root-audit/scan.ts";
import type {
  LeanProofRootAuditReport,
  LeanRootAuditErrorCode,
  LeanSourceFinding,
} from "./lean-root-audit/types.ts";
import { lst, sanitizedEnv } from "./proc.ts";
import { STRICT_LEAN_FLAGS } from "./rust-crate-lean.ts";

export {
  buildLakeWfailArgs,
  checkLakeWfailOutput,
  parsePrintAxiomsOutput,
  renderPrintAxiomsScript,
} from "./lean-root-audit/axioms.ts";
export { runToolchainProc } from "./lean-root-audit/proc.ts";
export {
  type LeanSourceScanResult,
  scanLeanRootZeroSorry,
  scanLeanSourceStrict,
} from "./lean-root-audit/scan.ts";
export {
  DEFAULT_ALLOWED_AXIOMS,
  LeanProofRootAuditReport,
  LeanRootAuditErrorCode,
  LeanSourceFinding,
  TheoremAxiomsEntry,
} from "./lean-root-audit/types.ts";

export const auditLeanProofRoot = (i: {
  readonly rootDir: string;
  readonly buildTargets?: ReadonlyArray<string> | undefined;
  readonly imports: ReadonlyArray<string>;
  readonly theorems: ReadonlyArray<string>;
  readonly allowedAxioms?: ReadonlyArray<string> | undefined;
  readonly lakeBin?: string | undefined;
  readonly timeoutMs?: number | undefined;
}): E.Effect<LeanProofRootAuditReport> =>
  E.gen(function* () {
    const buildArgsRes = buildLakeWfailArgs(i.buildTargets ?? []);
    const makeFail = (args: {
      readonly code: LeanRootAuditErrorCode;
      readonly error: string;
      readonly aeneasImports?: ReadonlyArray<string>;
      readonly scannedFiles?: number;
      readonly buildArgs?: ReadonlyArray<string>;
      readonly findings?: ReadonlyArray<LeanSourceFinding>;
    }): LeanProofRootAuditReport => ({
      ok: false,
      rootDir: i.rootDir,
      aeneasImports: [...(args.aeneasImports ?? [])],
      scannedFiles: args.scannedFiles ?? 0,
      buildArgs: [...(args.buildArgs ?? [])],
      theoremAxioms: [],
      findings: [...(args.findings ?? [])],
      errorCode: args.code,
      error: args.error,
    });
    if (R.isFailure(buildArgsRes))
      return makeFail({ code: "protocol-error", error: buildArgsRes.failure });
    const buildArgs = buildArgsRes.success;
    const rootSt = lst(i.rootDir);
    if (rootSt === undefined)
      return makeFail({
        code: "missing-proof-root",
        error: `Missing Lean proof root: ${i.rootDir}`,
        buildArgs,
      });
    if (rootSt.isSymbolicLink())
      return makeFail({
        code: "symlink-rejected",
        error: `Symlink rejected at Lean proof root: ${i.rootDir}`,
        buildArgs,
      });
    if (!rootSt.isDirectory())
      return makeFail({
        code: "missing-proof-root",
        error: `Lean proof root is not a directory: ${i.rootDir}`,
        buildArgs,
      });
    const tomlSt = lst(join(i.rootDir, "lakefile.toml"));
    const leanSt = lst(join(i.rootDir, "lakefile.lean"));
    if (tomlSt?.isSymbolicLink() === true || leanSt?.isSymbolicLink() === true)
      return makeFail({
        code: "symlink-rejected",
        error: `Symlink rejected for lakefile in ${i.rootDir}`,
        buildArgs,
      });
    const hasLakefile =
      (tomlSt !== undefined && tomlSt.isFile()) ||
      (leanSt !== undefined && leanSt.isFile());
    if (!hasLakefile)
      return makeFail({
        code: "missing-lakefile",
        error: `Missing lakefile.toml or lakefile.lean in ${i.rootDir}`,
        buildArgs,
      });
    const scan = scanLeanRootZeroSorry(i.rootDir);
    if (R.isFailure(scan))
      return makeFail({
        code: scan.failure.code,
        error: scan.failure.message,
        buildArgs,
      });
    if (
      scan.success.scannedFiles === 0 ||
      scan.success.scannedModules.length === 0
    )
      return makeFail({
        code: "empty-proof-root",
        error: `No local .lean source files found in Lean proof root: ${i.rootDir}`,
        aeneasImports: scan.success.aeneasImports,
        scannedFiles: scan.success.scannedFiles,
        buildArgs,
      });
    if (scan.success.findings.length > 0) {
      const first = scan.success.findings[0];
      return makeFail({
        code: "forbidden-token",
        error: `Forbidden Lean token "${first?.token ?? ""}" in ${first?.path ?? ""}:${String(first?.line ?? 1)}`,
        aeneasImports: scan.success.aeneasImports,
        scannedFiles: scan.success.scannedFiles,
        buildArgs,
        findings: scan.success.findings,
      });
    }
    const nonce = randomBytes(8).toString("hex");
    const scriptRes = renderPrintAxiomsScript({
      imports: i.imports,
      theorems: i.theorems,
      localModules: scan.success.scannedModules,
      nonce,
    });
    if (R.isFailure(scriptRes))
      return makeFail({
        code: "protocol-error",
        error: scriptRes.failure,
        aeneasImports: scan.success.aeneasImports,
        scannedFiles: scan.success.scannedFiles,
        buildArgs,
      });
    const elanHome = sanitizedEnv()["ELAN_HOME"] ?? join(homedir(), ".elan");
    const lakeBin = i.lakeBin ?? join(elanHome, "bin", "lake");
    const timeoutMs = i.timeoutMs ?? 90_000;
    const tcPath = join(i.rootDir, "lean-toolchain");
    const tcRes = R.try(() => Str.trim(readUtf8Strict(tcPath)));
    const env = {
      ...LAKE_GIT_ENV,
      ...(R.isSuccess(tcRes) && tcRes.success !== ""
        ? { ELAN_TOOLCHAIN: tcRes.success }
        : {}),
    };
    const locked = yield* withLakeWorkspaceLock({
      workspaceDir: i.rootDir,
      timeoutMs,
      effect: E.gen(function* () {
        const buildRes = yield* runToolchainProc({
          cmd: lakeBin,
          args: buildArgs,
          cwd: i.rootDir,
          env,
          timeoutMs,
        });
        const buildCheck = checkLakeWfailOutput(buildRes);
        if (R.isFailure(buildCheck))
          return makeFail({
            code: buildCheck.failure.code,
            error: buildCheck.failure.message,
            aeneasImports: scan.success.aeneasImports,
            scannedFiles: scan.success.scannedFiles,
            buildArgs,
          });
        const axiomsRes = yield* runToolchainProc({
          cmd: lakeBin,
          args: ["env", "lean", ...STRICT_LEAN_FLAGS, "--stdin"],
          cwd: i.rootDir,
          env,
          input: scriptRes.success,
          timeoutMs,
        });
        const parsed = parsePrintAxiomsOutput({
          result: axiomsRes,
          nonce,
          theorems: i.theorems,
          localModules: scan.success.scannedModules,
          allowedAxioms: i.allowedAxioms,
        });
        if (R.isFailure(parsed))
          return makeFail({
            code: parsed.failure.code,
            error: parsed.failure.message,
            aeneasImports: scan.success.aeneasImports,
            scannedFiles: scan.success.scannedFiles,
            buildArgs,
          });
        return {
          ok: true,
          rootDir: i.rootDir,
          aeneasImports: [...scan.success.aeneasImports],
          scannedFiles: scan.success.scannedFiles,
          buildArgs: [...buildArgs],
          theoremAxioms: [...parsed.success],
          findings: [],
        } satisfies LeanProofRootAuditReport;
      }),
    }).pipe(
      E.catch((lockErr) => {
        let code: LeanRootAuditErrorCode = "lake-build-failed";
        if (lockErr.code === "symlink-rejected") code = "symlink-rejected";
        else if (lockErr.code === "lock-timeout") code = "timeout";
        return E.succeed(
          makeFail({
            code,
            error: lockErr.message,
            aeneasImports: scan.success.aeneasImports,
            scannedFiles: scan.success.scannedFiles,
            buildArgs,
          })
        );
      })
    );
    return locked;
  });
