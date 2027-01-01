import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as Ord from "effect/Order";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import {
  type AnyRec,
  insideCwd,
  inspectUnlinkedPath,
  isRec,
} from "./cli-shared.ts";

export const DEFAULT_BASELINE_FILE = "proofseam-baseline.json";

export const STRICT_ZERO_ACCEPTED_COMMANDS = new Set(["analyze", "check"]);

export const extractStrictZeroFlag = (
  av: ReadonlyArray<string>
): R.Result<
  { readonly args: ReadonlyArray<string>; readonly enabled: boolean },
  string
> => {
  const out: Array<string> = [];
  let enabled = false;
  let afterEnd = false;
  for (const a of av) {
    if (a === "--") {
      afterEnd = true;
      out.push(a);
      continue;
    }
    if (!afterEnd && T.startsWith("--strict-zero=")(a))
      return R.fail(`Unknown option: ${a}`);
    if (!afterEnd && a === "--strict-zero") {
      enabled = true;
      continue;
    }
    out.push(a);
  }
  return R.succeed({ args: out, enabled });
};

export const findWitnessStrictZeroConflict = (
  rest: ReadonlyArray<string>
): string | undefined => {
  if (rest[0] !== "analyze")
    return "--strict-zero is only supported on analyze, check, and witness analyze";
  for (let i = 1; i < rest.length; i += 1) {
    const a = rest[i] ?? "";
    if (a === "--cwd" || a === "--lang") {
      const arg = rest[i + 1];
      if (arg === undefined || arg === "" || T.startsWith("-")(arg))
        return `Expected a value for ${a}`;
      i += 1;
      continue;
    }
    if (a === "--") return "--strict-zero does not accept trailing arguments";
    if (
      !A.contains(["--help", "-h", "--version", "--json"], a) &&
      !T.startsWith("--cwd=")(a) &&
      !T.startsWith("--lang=")(a)
    )
      return `--strict-zero cannot be combined with ${a}`;
  }
  return undefined;
};

export const ConfigIdentity = S.Struct({
  configDigest: S.NullOr(C.Sha256Digest),
  configMode: S.NullOr(C.ProofseamMode),
});

export const describeConfig = (identity: typeof ConfigIdentity.Type) =>
  `Config: ${identity.configMode ?? "missing"} ${identity.configDigest ?? "none"}`;

export const StrictBaseline = S.Struct({
  path: S.String,
  action: S.Literal("none"),
  existed: S.Boolean,
  read: S.Literal(false),
  wrote: S.Literal(false),
});
export type StrictBaseline = typeof StrictBaseline.Type;

const observeBaseline = (
  root: string,
  name = DEFAULT_BASELINE_FILE
): StrictBaseline => {
  const entry = fs.lstatSync(path.resolve(root, name), {
    throwIfNoEntry: false,
  });
  return {
    path: name,
    action: "none",
    existed: entry !== undefined,
    read: false,
    wrote: false,
  };
};

const traceIdentity = (file: string) => {
  const inspected = inspectUnlinkedPath({
    targetPath: file,
    kind: "file",
    label: "Trace",
  });
  if (R.isFailure(inspected) || inspected.success === undefined)
    return undefined;
  const stat = fs.lstatSync(inspected.success, { bigint: true });
  return `${String(stat.dev)}:${String(stat.ino)}`;
};

const SPOCK_SKIP_DIRS = new Set([
  ".git",
  ".lake",
  "node_modules",
  "dist",
  "target",
]);

const runGitLsFiles = (
  root: string,
  extraArgs: ReadonlyArray<string>
): ReadonlyArray<string> | undefined => {
  const res = spawnSync("git", ["ls-files", "-z", ...extraArgs], {
    cwd: root,
    encoding: "utf8",
    timeout: 5000,
    maxBuffer: 64 * 1024 * 1024,
    stdio: ["ignore", "pipe", "ignore"],
    shell: false,
  });
  if (res.error !== undefined || res.status !== 0) return undefined;
  return A.filter(T.split("\0")(res.stdout), (f) => f.length > 0);
};

const listTrackedFiles = (root: string): ReadonlyArray<string> | undefined => {
  const listed = runGitLsFiles(root, []);
  if (listed === undefined) return undefined;
  const deleted = runGitLsFiles(root, ["--deleted"]);
  if (deleted !== undefined) {
    if (deleted.length === 0) return A.sort(listed, Ord.String);
    const delSet = new Set(deleted);
    return A.sort(
      A.filter(listed, (f) => !delSet.has(f)),
      Ord.String
    );
  }
  return A.sort(
    A.filter(
      listed,
      (f) =>
        fs.lstatSync(path.resolve(root, f), { throwIfNoEntry: false }) !==
        undefined
    ),
    Ord.String
  );
};

const walkSpockFiles = (
  root: string,
  isSpockFile: (name: string) => boolean
): ReadonlyArray<string> => {
  const found: Array<string> = [];
  const rootReal = fs.realpathSync.native(root);
  const ancestors = new Set([rootReal]);
  const walk = (dir: string, rel: string) => {
    const ents = A.sort(
      fs.readdirSync(dir, { withFileTypes: true }),
      Ord.mapInput(Ord.String, (e: fs.Dirent) => e.name)
    );
    for (const ent of ents) {
      if (SPOCK_SKIP_DIRS.has(ent.name)) continue;
      const next = rel === "" ? ent.name : `${rel}/${ent.name}`;
      const full = path.join(dir, ent.name);
      if (ent.isDirectory()) {
        const real = fs.realpathSync.native(full);
        if (ancestors.has(real)) continue;
        ancestors.add(real);
        walk(full, next);
        ancestors.delete(real);
      } else if (ent.isFile()) {
        if (isSpockFile(ent.name)) found.push(next);
      } else if (ent.isSymbolicLink()) {
        const st = fs.statSync(full, { throwIfNoEntry: false });
        if (st === undefined) continue;
        const real = fs.realpathSync.native(full);
        if (insideCwd({ cwd: rootReal, file: real }) === undefined) continue;
        if (st.isDirectory()) {
          if (ancestors.has(real)) continue;
          ancestors.add(real);
          walk(full, next);
          ancestors.delete(real);
        } else if (st.isFile() && isSpockFile(ent.name)) {
          found.push(next);
        }
      }
    }
  };
  walk(root, "");
  return found;
};

const hasGitMarker = (root: string): boolean => {
  let dir = root;
  for (;;) {
    if (
      fs.lstatSync(path.join(dir, ".git"), { throwIfNoEntry: false }) !==
      undefined
    )
      return true;
    const parent = path.dirname(dir);
    if (parent === dir) return false;
    dir = parent;
  }
};

const commonFields = new Set([
  "configDigest",
  "configMode",
  "tool",
  "command",
  "ok",
  "message",
  "lang",
  "mode",
  "preview",
  "fix",
  "dryRun",
  "scannedFiles",
  "findings",
  "regressions",
  "baseline",
]);
const commonBaseline = new Set(["action", "path", "existed", "read", "wrote"]);

const showVal = (v: unknown): string =>
  typeof v === "string" ||
  typeof v === "number" ||
  typeof v === "boolean" ||
  v === null ||
  v === undefined
    ? String(v)
    : typeof v;

const verifyAnalysisHeader = (
  value: Readonly<AnyRec>,
  refusals: Array<string>,
  expected?: "proofseam" | "proofseam-witness"
): unknown => {
  if (value["ok"] !== true)
    refusals.push("Analysis result did not succeed under --strict-zero");
  if (value["command"] !== "analyze")
    refusals.push(
      'Analysis result missing command "analyze" under --strict-zero'
    );
  if (Rec.has(value, "configDigest") || Rec.has(value, "configMode")) {
    if (
      !S.is(C.Sha256Digest)(value["configDigest"]) ||
      value["configMode"] !== "gate"
    )
      refusals.push("Invalid strict configuration identity");
  }
  const tool = value["tool"];
  if (tool !== "proofseam" && tool !== "proofseam-witness")
    refusals.push(
      "Analysis result has invalid tool identifier under --strict-zero"
    );
  for (const key of Rec.keys(value)) {
    if (commonFields.has(key)) continue;
    if (
      tool === "proofseam" &&
      A.contains(["groupedByCode", "fixes", "appliedFixes"], key)
    )
      continue;
    refusals.push(`Unexpected analysis field under --strict-zero: ${key}`);
  }
  if (expected !== undefined && tool !== expected)
    refusals.push("Unexpected analysis tool");
  if (
    typeof value["message"] !== "string" ||
    value["lang"] !== "auto" ||
    value["fix"] !== false
  )
    refusals.push("Invalid analysis metadata under --strict-zero");
  if (tool === "proofseam") {
    for (const key of ["groupedByCode", "fixes"]) {
      const entries = value[key];
      if (!A.isArray(entries) || entries.length !== 0)
        refusals.push(`Invalid ${key} under --strict-zero`);
    }
    if (value["appliedFixes"] !== 0) refusals.push("Invalid applied fixes");
  }
  return tool;
};

const verifyAnalysisBaseline = (
  value: Readonly<AnyRec>,
  tool: "proofseam" | "proofseam-witness",
  refusals: Array<string>
): void => {
  if (value["mode"] !== "check")
    refusals.push(
      `Analysis mode "${showVal(value["mode"])}" is forbidden under --strict-zero`
    );
  if (value["preview"] !== false)
    refusals.push("Analysis preview mode is forbidden under --strict-zero");
  if (value["dryRun"] !== false)
    refusals.push("Analysis dry-run mode is forbidden under --strict-zero");
  const baseline = value["baseline"];
  if (!isRec(baseline)) {
    refusals.push("Analysis baseline summary missing under --strict-zero");
    return;
  }
  for (const key of Rec.keys(baseline)) {
    if (commonBaseline.has(key)) continue;
    if (
      tool === "proofseam" &&
      A.contains(["entryCount", "resolved", "addedUnsealed"], key)
    )
      continue;
    refusals.push(`Unexpected baseline field under --strict-zero: ${key}`);
  }
  if (baseline["read"] !== false || baseline["path"] !== DEFAULT_BASELINE_FILE)
    refusals.push("Invalid baseline access under --strict-zero");
  if (tool === "proofseam") {
    if (baseline["entryCount"] !== 0) refusals.push("Invalid baseline count");
    for (const key of ["resolved", "addedUnsealed"]) {
      const entries = baseline[key];
      if (!A.isArray(entries) || entries.length !== 0)
        refusals.push("Invalid baseline entries");
    }
  }
  if (baseline["action"] !== "none")
    refusals.push(
      `Analysis baseline action "${showVal(baseline["action"])}" is forbidden under --strict-zero`
    );
  if (baseline["existed"] !== false)
    refusals.push("Analysis reported an existing baseline under --strict-zero");
  if (baseline["wrote"] !== false)
    refusals.push("Analysis wrote a baseline under --strict-zero");
};

export const strictZeroHelpersOps = {
  observeBaseline,
  traceIdentity,
  listTrackedFiles,
  walkSpockFiles,
  hasGitMarker,
  showVal,
  verifyAnalysisHeader,
  verifyAnalysisBaseline,
};
