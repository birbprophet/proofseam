import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import {
  insideCwd,
  isRec,
  fail,
  inspectUnlinkedPath,
  isDir,
} from "./cli-shared.ts";
import { readConfigSnapshot, readDeclaredTraceDiffNames } from "./config.ts";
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

type Command = "check" | "analyze" | "witness";
const common = new Set(["version", "mode", "witness"]);
const checkKeys = new Set([
  "realize",
  "realize.crates",
  "realize.crates[].path",
  "verifier",
  "verifier.antiTheater",
  "verifier.antiTheater[].moduleName",
  "verifier.antiTheater[].target",
  "verifier.antiTheater[].theorem",
  "verifier.antiTheater[].entry",
  "verifier.antiTheater[].seed",
  "verifier.antiTheater[].artifactPath",
  "traceChecks",
  "traceChecks.diffs",
  "traceChecks.diffs[].seam",
  "traceChecks.diffs[].refTrace",
  "traceChecks.diffs[].portTrace",
  "coverage",
  "coverage.boundaries",
  "coverage.boundaries.*.include",
  "coverage.boundaries.*.minSeams",
  "coverage.boundaries.*.requiredSeamKinds",
]);
const allows = (command: Command, name: string, value: unknown) => {
  if (common.has(name)) return true;
  if (name === "witness.mathPaths") return command !== "witness";
  if (command !== "check") return false;
  if (name === "verifier.checkEmitters") return value === true;
  if (name === "traceChecks.diffs[].tolerance") return value === "exact";
  if (name === "realize.crates") return A.isArray(value) && value.length > 0;
  return checkKeys.has(name);
};
const externalPolicies = new Map([
  ["gates[].input", "Boundary inputs can limit scanning or allow dependencies"],
  [
    "gates[].manifest",
    "Seam manifests can defer obligations or replace evidence",
  ],
  ["contractLocks[].manifest", "Workflow locks can permit exceptions"],
  ["traceChecks.audits[].manifest", "Trace audit manifests can set tolerances"],
]);
const configRefusals = (raw: Record<string, unknown>, command: Command) => {
  const refusals: Array<string> = [];
  if (raw["mode"] !== "gate")
    refusals.push('Set mode to "gate" explicitly under --strict-zero');
  const visit = (value: unknown, prefix: string, schema: string) => {
    if (A.isArray(value)) {
      for (const [i, item] of value.entries())
        visit(item, `${prefix}[${String(i)}]`, `${schema}[]`);
    } else if (isRec(value)) {
      for (const key of Rec.keys(value)) {
        const name = prefix === "" ? key : `${prefix}.${key}`;
        const boundary = schema === "coverage.boundaries";
        const child = boundary ? "*" : key;
        const field = schema === "" ? child : `${schema}.${child}`;
        if (!boundary && !allows(command, field, value[key])) {
          const reason = externalPolicies.get(field);
          refusals.push(
            reason === undefined
              ? `Remove configured ${name} under --strict-zero for ${command}`
              : `${reason}. Remove the entry containing ${name} under --strict-zero and run it separately.`
          );
        }
        visit(value[key], name, field);
      }
    }
  };
  visit(raw, "", "");
  return refusals;
};
export const strictConfigRefusals = (raw: Record<string, unknown>) =>
  configRefusals(raw, "check");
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
type StrictBaseline = typeof StrictBaseline.Type;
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

export const finishBaseline = ({
  root,
  report,
}: {
  root: string;
  report: unknown;
}) => {
  const after = observeBaseline(root);
  const during = isRec(report) ? report["baseline"] : undefined;
  return {
    ...after,
    existed: after.existed || (isRec(during) && during["existed"] === true),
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

const repeatedInputs = (root: string, config: C.ProofseamConfig) => {
  const refusals: Array<string> = [];
  const crates = new Set<string>();
  for (const crate of config.realize?.crates ?? []) {
    const dir = path.resolve(root, crate.path);
    if (crates.has(dir))
      refusals.push(
        `Remove duplicate realize.crates path under --strict-zero: ${crate.path}`
      );
    crates.add(dir);
  }
  for (const [i, diff] of (config.traceChecks?.diffs ?? []).entries()) {
    if (diff.refTrace === undefined || diff.portTrace === undefined) continue;
    const ref = path.resolve(root, diff.refTrace);
    const port = path.resolve(root, diff.portTrace);
    const id = traceIdentity(ref);
    if (ref === port || (id !== undefined && id === traceIdentity(port)))
      refusals.push(
        `Use distinct traceChecks.diffs[${String(i)}].refTrace and traceChecks.diffs[${String(i)}].portTrace files under --strict-zero for ${diff.seam}`
      );
  }
  return refusals;
};

export const inspectStrictZeroEnvironment = E.fnUntraced(function* (
  root: string,
  configPath?: string,
  rawCwd: string = root,
  command: Command = "witness"
) {
  if (!isDir(path.resolve(root)))
    return yield* fail({
      code: "io",
      message: `Not a directory: ${path.resolve(root)}`,
    });
  const snap = yield* readConfigSnapshot(root, configPath, rawCwd);
  if (snap !== undefined && R.isFailure(snap.dec))
    return yield* fail({
      code: "config",
      message: `Invalid config ${snap.file}: ${snap.dec.failure.message}`,
    });
  const raw = snap?.raw ?? {};
  const w = raw["witness"];
  const custom = isRec(w) ? w["baseline"] : undefined;
  if (typeof custom === "string" && T.includes("\0")(custom))
    return yield* fail({
      code: "config",
      message: "Invalid witness.baseline path",
    });
  const outside =
    typeof custom === "string" &&
    insideCwd({ cwd: path.resolve(root), file: path.resolve(root, custom) }) ===
      undefined;
  const loaded =
    snap !== undefined && R.isSuccess(snap.dec)
      ? { file: snap.file, config: snap.dec.success }
      : undefined;
  const refusals = configRefusals(raw, command);
  const declaredTraceDiffs = yield* readDeclaredTraceDiffNames({
    cwd: root,
    jsonFile: snap?.file,
  });
  if (declaredTraceDiffs.length > 0)
    refusals.push(
      `proofseam.toml declares trace-diff comparison(s) (${A.join(declaredTraceDiffs, ", ")}) that ${command} does not run under --strict-zero. Run them separately with proofseam trace-diff --config proofseam.toml`
    );
  const baseline = yield* E.try({
    try: () => {
      if (command === "check" && loaded !== undefined && refusals.length === 0)
        refusals.push(...repeatedInputs(root, loaded.config));
      const primary = observeBaseline(root);
      if (primary.existed || typeof custom !== "string" || outside)
        return primary;
      const parent = inspectUnlinkedPath({
        targetPath: path.dirname(path.resolve(root, custom)),
        kind: "directory",
        label: "witness.baseline",
      });
      if (R.isFailure(parent)) return primary;
      return observeBaseline(root, custom);
    },
    catch: () =>
      fail({
        code: "io",
        message:
          "Unable to inspect configured inputs or baseline under --strict-zero",
      }),
  });
  if (baseline.existed)
    refusals.push(
      `Remove baseline entry under --strict-zero: ${baseline.path}`
    );
  const identity = {
    configDigest: snap?.digest ?? null,
    configMode: loaded?.config.mode ?? null,
  };
  return {
    loaded,
    refusals,
    baseline,
    file: snap?.file,
    identity,
    coverage: snap?.coverage,
  };
});

export type StrictSnapshot = E.Success<
  ReturnType<typeof inspectStrictZeroEnvironment>
>;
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
const verifyAnalysis = (
  value: unknown,
  expected?: "proofseam" | "proofseam-witness"
): ReadonlyArray<string> => {
  if (!isRec(value))
    return ["Malformed analysis result under --strict-zero: expected object"];
  const refusals: Array<string> = [];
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
  if (tool === "proofseam" || tool === "proofseam-witness") {
    if (value["mode"] !== "check")
      refusals.push(
        `Analysis mode "${String(value["mode"])}" is forbidden under --strict-zero`
      );
    if (value["preview"] !== false)
      refusals.push("Analysis preview mode is forbidden under --strict-zero");
    if (value["dryRun"] !== false)
      refusals.push("Analysis dry-run mode is forbidden under --strict-zero");
    const baseline = value["baseline"];
    if (!isRec(baseline)) {
      refusals.push("Analysis baseline summary missing under --strict-zero");
    } else {
      for (const key of Rec.keys(baseline)) {
        if (commonBaseline.has(key)) continue;
        if (
          tool === "proofseam" &&
          A.contains(["entryCount", "resolved", "addedUnsealed"], key)
        )
          continue;
        refusals.push(`Unexpected baseline field under --strict-zero: ${key}`);
      }
      if (
        baseline["read"] !== false ||
        baseline["path"] !== DEFAULT_BASELINE_FILE
      )
        refusals.push("Invalid baseline access under --strict-zero");
      if (tool === "proofseam") {
        if (baseline["entryCount"] !== 0)
          refusals.push("Invalid baseline count");
        for (const key of ["resolved", "addedUnsealed"]) {
          const entries = baseline[key];
          if (!A.isArray(entries) || entries.length !== 0)
            refusals.push("Invalid baseline entries");
        }
      }
      if (baseline["action"] !== "none")
        refusals.push(
          `Analysis baseline action "${String(baseline["action"])}" is forbidden under --strict-zero`
        );
      if (baseline["existed"] !== false)
        refusals.push(
          "Analysis reported an existing baseline under --strict-zero"
        );
      if (baseline["wrote"] !== false)
        refusals.push("Analysis wrote a baseline under --strict-zero");
    }
  }
  const scanned = value["scannedFiles"];
  if (
    typeof scanned !== "number" ||
    !Number.isSafeInteger(scanned) ||
    scanned < 1
  )
    refusals.push(
      `Analysis scanned no files (${String(scanned)}) under --strict-zero. Add supported sources such as .ts or .rs`
    );

  const findings = value["findings"];
  if (!A.isArray(findings))
    refusals.push("Analysis result missing findings array under --strict-zero");
  else if (findings.length > 0)
    refusals.push(
      `Analysis reported ${String(findings.length)} finding(s) under --strict-zero`
    );
  {
    const regressions = value["regressions"];
    if (!A.isArray(regressions))
      refusals.push(
        "Analysis result has malformed regressions field under --strict-zero"
      );
    else if (regressions.length > 0)
      refusals.push(
        `Analysis reported ${String(regressions.length)} regression(s) under --strict-zero`
      );
  }
  return refusals;
};
export const verifyStrictZeroAnalysisResult = (value: unknown) =>
  verifyAnalysis(value);
export const verifyWitnessResult = (value: unknown) =>
  verifyAnalysis(value, "proofseam-witness");
export const verifyAnalyzeResult = (value: unknown) =>
  verifyAnalysis(value, "proofseam");
