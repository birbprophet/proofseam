import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import { homedir, tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert } from "@effect/vitest";
import { sha256Digest } from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

export const TC = "leanprover/lean4:v4.36.0";
export const TC_FILE = `${TC}\n`;
export const TC_DIR = "leanprover--lean4---v4.36.0";
export const REPO_ROOT = fileURLToPath(new URL("../../../..", import.meta.url));
export const LEAN_DIR = join(REPO_ROOT, "lean");
export const F_INC = "def f (x : Nat) : Nat := x + 1\n";
export type Files = ReadonlyArray<readonly [string, string]>;
export const LR_DECOYS = [
  `def s:=r#"a "\nrequire esc from "../e"\n""#`,
  `def s6 : String := r#"\nrequire "scope" / "esc" from "../e"\n"#`,
  `/- require "scope" / "esc" from "../e" -/`,
  `def s := ""++r#"a "\nrequire esc from "../e"\n""#`,
  `def q:='"'\ndef s := "\nrequire esc from "../e"\n"`,
  `def q2 := 'a'=='"'\ndef s := "\nrequire esc from "../e"\n"`,
  `def s := s!"{r#"a"b"#}\nrequire esc from "../e"\n"`,
  `def s := f!"{r#"\nrequire esc from "../e"\n"#}"`,
  `def x' := 1\nstructure Box where a : String; b : Char\ndef g : String :=\n  let _ : Box := { a := s!"{x'}'", b := '"' }\n  r#"}\nrequire esc from "../e"\n"#`,
  `def «"» := r#"\nrequire esc from "../e"\n"#\ndef s := s!"{«}» r#"\nrequire esc from "../e"\n"#}"`,
  `def cs : List Char := ['😀','"']\ndef t := "]"\ndef s := r#"\nrequire esc from "../e"\n"#\n'a'r#"a "\nrequire esc from "../e"\n""#\n'a''"'\ndef s2 := r#"\nrequire esc from "../e"\n"#`,
  `def s := s!"{let _ := ('😀','}'); "}" ++ r#"\nrequire esc from "../e"\n"#}"\n'a's!"{r#"a "b"#}\nrequire esc from "../e"\n"\n"require" "esc" "from" "../e"\n"require" "s" "/" "a" "from" "../e"\nr#"require"# "esc" "from" "../e"\ndef x := f 0r#"a "\nrequire esc from "../e"\n""#\ndef x := f 0'"'\ndef s := "\nrequire esc from "../e"\n"\ndef x := f 0s!"{r#"a"b"#}\nrequire esc from "../e"\n"\ndef s := s!"{f 0'}'; "}" ++ r#"\nrequire esc from "../e"\n"#}"`,
] as const;

function eq<X>(a: X, b: X, m?: string): void;
function eq(a: boolean): void;
function eq(a: unknown, b?: unknown, m?: string) {
  assert.strictEqual(a, b ?? true, m);
}
export const must = <T>(v: T | undefined): T => v ?? assert.fail("missing");
export const sp = Str.split(" ");
export const sum = (r: W.WitnessReport) => `${r.verdict}/${r.blocking}`;
export const noCan = (x: unknown) => !Str.includes("CANARY")(String(x));
export const stop = <A extends { readonly blocking: boolean }, X>(
  x: Exit.Exit<A, X>
) => noCan(x) && (Exit.isFailure(x) || x.value.blocking);
export const decodeReport = S.decodeEffect(S.fromJsonString(W.WitnessReport));
export const dirSnap = (d: string) =>
  fs.existsSync(d)
    ? A.join(A.sort(Order.String)(fs.readdirSync(d)), ",")
    : "<absent>";
export const toolchainBin = (n: string) =>
  join(
    process.env.ELAN_HOME ?? join(homedir(), ".elan"),
    "toolchains",
    TC_DIR,
    "bin",
    n
  );
export const lakeEnv = (cwd: string) =>
  execFileSync(toolchainBin("lake"), ["--offline", "env", "sh", "-c", ":"], {
    cwd,
  });
const rows = (xs: ReadonlyArray<string>, sep = " | ") =>
  A.map(xs, (r) => Str.split(sep)(r));
const wf = (file: string, content: string) => {
  fs.mkdirSync(dirname(file), { recursive: true });
  fs.writeFileSync(file, content);
};
const writeTree = (root: string, files: Files) => {
  for (const [rel, src] of files) wf(join(root, rel), src);
};
const writePair = (dir: string, b: string, h: string) => {
  const [bp, hp] = [join(dir, "base.lean"), join(dir, "head.lean")];
  wf(bp, b);
  wf(hp, h);
  return [bp, hp] as const;
};
const writeLakeProject = (root: string, cfg: string, files: Files = []) =>
  writeTree(root, [
    ["lakefile.toml", cfg],
    ["lean-toolchain", TC_FILE],
    ...files,
  ]);
const rmAll = (ds: ReadonlyArray<string>) =>
  E.sync(() => {
    for (const d of ds) fs.rmSync(d, { recursive: true, force: true });
  });
const withTempDir = <A, X, R>(
  p: string,
  run: (d: string) => E.Effect<A, X, R>
) =>
  E.acquireUseRelease(
    E.sync(() => fs.mkdtempSync(join(tmpdir(), p))),
    run,
    (d) => rmAll([d])
  );
const mkLake = (p: string, cfg: string) => {
  const d = fs.mkdtempSync(join(tmpdir(), p));
  writeLakeProject(d, cfg);
  return d;
};
const withLakePair = <A, X, R>(
  p: string,
  cfg: string,
  run: (b: string, h: string) => E.Effect<A, X, R>
) =>
  E.acquireUseRelease(
    E.sync(() => [mkLake(`${p}b-`, cfg), mkLake(`${p}h-`, cfg)] as const),
    ([b, h]) => run(b, h),
    rmAll
  );
const withElanHome = <A, X, R>(home: string, eff: E.Effect<A, X, R>) =>
  E.acquireUseRelease(
    E.sync(() => {
      const prev = process.env.ELAN_HOME;
      process.env.ELAN_HOME = home;
      return prev;
    }),
    () => eff,
    (prev) =>
      E.sync(() => {
        if (prev === undefined) delete process.env.ELAN_HOME;
        else process.env.ELAN_HOME = prev;
      })
  );
const installFakeElan = (dir: string, name = "sentinel") => {
  const [elan, sentinel] = [join(dir, "elan"), join(dir, name)];
  for (const n of ["lean", "leanc", "lake"]) {
    const p = join(elan, "toolchains", TC_DIR, "bin", n);
    wf(p, `#!/bin/sh\nprintf x >> ${sentinel}\nexit 99\n`);
    fs.chmodSync(p, 0o755);
  }
  return { elan, sentinel } as const;
};
const mkOlean = (pkg: string, mod: string, src: string) => {
  const [lf, of] = [
    join(pkg, `${mod}.lean`),
    join(pkg, ".lake/build/lib/lean", `${mod}.olean`),
  ];
  wf(lf, src);
  fs.mkdirSync(dirname(of), { recursive: true });
  execFileSync(toolchainBin("lean"), ["-j", "1", "-R", pkg, "-o", of, lf]);
};
const diff = (b: string, h: string, projectDir?: string, prTitle?: string) =>
  W.diffLeanSpecs({ baseSource: b, headSource: h, projectDir, prTitle });
const diffPaths = (
  b: string,
  h: string,
  projectDir?: string,
  leanPaths?: ReadonlyArray<string>
) => W.diffLeanSpecs({ basePath: b, headPath: h, projectDir, leanPaths });
const immSrc = (baseSource: string, headSource: string) =>
  W.verifyStatementImmutability({ baseSource, headSource });
const finding = (r: W.WitnessReport, n: string) =>
  A.filter(r.findings, (x) => x.name === n)[0];
const dirOf = (r: W.WitnessReport, n: string) => finding(r, n)?.direction;
const fw = <A, X>(x: Exit.Exit<A, X>, m: string) =>
  Exit.isFailure(x) && Str.includes(m)(String(x));
const witnessErr = (x: Exit.Exit<unknown, unknown>, strip = false) => {
  if (!Exit.isFailure(x)) assert.fail("expected failure");
  const err = Cause.squash(x.cause);
  if (!S.is(W.WitnessError)(err)) assert.fail(String(err));
  return strip ? Str.replace(/^Error: /, "")(err.message) : err.message;
};
const check = (r: W.WitnessReport, block: boolean) => {
  eq(r.blocking, block);
  eq(W.effectiveBlocking(r), block);
  assert.include(W.renderPrReport(r), block ? "(BLOCK)" : "(PASS)");
};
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
export const H = {
  check,
  diff,
  diffPaths,
  dirOf,
  eq,
  finding,
  fw,
  immSrc,
  installFakeElan,
  mkOlean,
  reportFixture,
  rows,
  wf,
  withElanHome,
  withLakePair,
  withTempDir,
  witnessErr,
  writeLakeProject,
  writePair,
  writeTree,
} as const;
