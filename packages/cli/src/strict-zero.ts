import * as fs from "node:fs";
import * as path from "node:path";

import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import { insideCwd, isRec, fail, inspectUnlinkedPath } from "./cli-shared.ts";
import { readConfigSnapshot } from "./config.ts";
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

const allowed = new Set(["version", "mode", "witness"]);

export const strictConfigRefusals = (raw: Record<string, unknown>) => {
  const refusals: Array<string> = [];
  if (raw["mode"] !== "gate")
    refusals.push('Set mode to "gate" explicitly under --strict-zero');
  const visit = (value: unknown, prefix: string) => {
    if (A.isArray(value)) {
      for (const [i, item] of value.entries())
        visit(item, `${prefix}[${String(i)}]`);
    } else if (isRec(value)) {
      for (const key of Rec.keys(value)) {
        const name = prefix === "" ? key : `${prefix}.${key}`;
        if (!allowed.has(name))
          refusals.push(`Remove configured ${name} under --strict-zero`);
        visit(value[key], name);
      }
    }
  };
  visit(raw, "");
  return refusals;
};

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

export const inspectStrictZeroEnvironment = E.fnUntraced(function* (
  root: string,
  configPath?: string,
  rawCwd: string = root
) {
  const snap = yield* readConfigSnapshot(root, configPath, rawCwd);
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
  if (snap !== undefined && R.isFailure(snap.dec) && !outside)
    return yield* fail({
      code: "config",
      message: `Invalid config ${snap.file}: ${snap.dec.failure.message}`,
    });
  const loaded =
    snap !== undefined && R.isSuccess(snap.dec)
      ? { file: snap.file, config: snap.dec.success }
      : undefined;
  const refusals = strictConfigRefusals(raw);
  const baseline = yield* E.try({
    try: () => {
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
        message: "Unable to inspect baseline under --strict-zero",
      }),
  });
  if (baseline.existed)
    refusals.push(
      `Remove baseline entry under --strict-zero: ${baseline.path}`
    );
  return { loaded, refusals, baseline, file: snap?.file };
});

const commonFields = new Set([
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
