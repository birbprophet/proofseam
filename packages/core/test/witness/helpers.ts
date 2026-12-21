import * as fs from "node:fs";
import { homedir, tmpdir } from "node:os";
import { dirname, join } from "node:path";

import { assert } from "@effect/vitest";
import { sha256Digest } from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

export const TC = "leanprover/lean4:v4.36.0";
export const TC_FILE = `${TC}\n`;
export const TC_DIR = "leanprover--lean4---v4.36.0";
export type Files = ReadonlyArray<readonly [string, string]>;

const wf = (file: string, content: string) => {
  fs.mkdirSync(dirname(file), { recursive: true });
  fs.writeFileSync(file, content);
};
const writeTree = (root: string, files: Files) => {
  for (const [rel, src] of files) wf(join(root, rel), src);
};
const writeLakeProject = (root: string, config: string, files: Files = []) =>
  writeTree(root, [
    ["lakefile.toml", config],
    ["lean-toolchain", TC_FILE],
    ...files,
  ]);
const makeLakeDir = (prefix: string, config: string, files: Files = []) => {
  const dir = fs.mkdtempSync(join(tmpdir(), prefix));
  writeLakeProject(dir, config, files);
  return dir;
};
const finding = (report: W.WitnessReport, name: string) =>
  A.filter(report.findings, (x) => x.name === name)[0];
const reportFixture = (
  findings: ReadonlyArray<W.DeclFinding>,
  over: Partial<W.WitnessReport> = {}
): W.WitnessReport => ({
  verdict: "SPEC_CHANGED",
  blocking: false,
  mode: "standalone",
  toolchain: "test",
  baseHash: sha256Digest("base"),
  headHash: sha256Digest("head"),
  durationMs: 1,
  findings,
  unmentionedSymbols: [],
  ...over,
});
const withLakePair = <A, X, R>(
  prefix: string,
  config: string,
  run: (baseDir: string, headDir: string) => E.Effect<A, X, R>
) =>
  E.gen(function* () {
    const baseDir = makeLakeDir(`${prefix}b-`, config);
    const headDir = makeLakeDir(`${prefix}h-`, config);
    try {
      return yield* run(baseDir, headDir);
    } finally {
      for (const dir of [baseDir, headDir])
        fs.rmSync(dir, { recursive: true, force: true });
    }
  });

const withTempDir = <A, X, R>(
  prefix: string,
  run: (dir: string) => E.Effect<A, X, R>
) =>
  E.gen(function* () {
    const dir = fs.mkdtempSync(join(tmpdir(), prefix));
    try {
      return yield* run(dir);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

export const sum = (report: W.WitnessReport) =>
  `${report.verdict}/${String(report.blocking)}`;
const witnessErr = (x: Exit.Exit<unknown, unknown>, stripError = false) => {
  if (!Exit.isFailure(x)) assert.fail("expected failure");
  const error = Cause.squash(x.cause);
  if (!Schema.is(W.WitnessError)(error)) assert.fail(String(error));
  return stripError
    ? Str.replace(/^Error: /, "")(error.message)
    : error.message;
};
export const witnessErrMsg = (x: Exit.Exit<unknown, unknown>) => witnessErr(x);
export const toolchainBin = (name: string) =>
  join(
    process.env.ELAN_HOME ?? join(homedir(), ".elan"),
    "toolchains",
    TC_DIR,
    "bin",
    name
  );
const check = (report: W.WitnessReport, block: boolean) => {
  assert.strictEqual(report.blocking, block);
  assert.strictEqual(W.effectiveBlocking(report), block);
  assert.include(W.renderPrReport(report), block ? "(BLOCK)" : "(PASS)");
};
export const F = {
  check,
  finding,
  reportFixture,
  wf,
  withLakePair,
  withTempDir,
  witnessErr,
  writeLakeProject,
  writeTree,
} as const;
