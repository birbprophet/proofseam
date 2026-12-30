import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as T from "effect/String";

import { insideCwd, isRec, readUtf8Strict } from "./cli-shared.ts";

export const DEFAULT_BASELINE_FILE = "proofseam-baseline.json";

export const STRICT_ZERO_ACCEPTED_COMMANDS = new Set(["analyze", "check"]);

const WITNESS_CONFLICT_VALUE_FLAGS = new Set([
  "--baseline",
  "--include",
  "--exclude",
  "--known-violations",
]);
const WITNESS_CONFLICT_BOOL_FLAGS = new Set([
  "--preview",
  "--baseline-init",
  "--baseline-update",
]);

export interface StrictZeroPrecheck {
  readonly usageError?: string;
  readonly refusals: ReadonlyArray<string>;
}

const isNonEmptyArray = (v: unknown): boolean => A.isArray(v) && v.length > 0;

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
  for (const a of rest.slice(1)) {
    if (a === "--") break;
    if (WITNESS_CONFLICT_BOOL_FLAGS.has(a))
      return `--strict-zero cannot be combined with ${a}`;
    if (WITNESS_CONFLICT_VALUE_FLAGS.has(a))
      return `--strict-zero cannot be combined with ${a}`;
    for (const flag of WITNESS_CONFLICT_VALUE_FLAGS)
      if (T.startsWith(`${flag}=`)(a))
        return `--strict-zero cannot be combined with ${flag}`;
  }
  return undefined;
};

const collectConfiguredBaselinePaths = (raw: unknown): Array<string> => {
  if (!isRec(raw)) return [];
  const witness = raw["witness"];
  if (!isRec(witness)) return [];
  const baseline = witness["baseline"];
  return typeof baseline === "string" && baseline !== "" ? [baseline] : [];
};

const findStrictZeroBaselineFiles = (i: {
  readonly root: string;
  readonly configuredPaths: ReadonlyArray<string>;
}): ReadonlyArray<string> => {
  const candidates = A.dedupe([
    path.resolve(i.root, DEFAULT_BASELINE_FILE),
    ...A.map(i.configuredPaths, (p) => path.resolve(i.root, p)),
  ]);
  const refusals: Array<string> = [];
  for (const target of candidates) {
    const inspected = R.try({
      try: () => fs.lstatSync(target, { throwIfNoEntry: false }),
      catch: (e) => (e instanceof Error ? e.message : String(e)),
    });
    if (R.isFailure(inspected)) {
      refusals.push(
        `Baseline path cannot be inspected under --strict-zero: ${target} (${inspected.failure})`
      );
      continue;
    }
    if (inspected.success !== undefined) {
      let kind = "file";
      if (inspected.success.isSymbolicLink()) kind = "symlink";
      else if (inspected.success.isDirectory()) kind = "directory";
      refusals.push(`Baseline ${kind} present under --strict-zero: ${target}`);
    }
  }
  return refusals;
};

const findStrictZeroRawConfigViolations = (
  raw: unknown
): ReadonlyArray<string> => {
  if (!isRec(raw)) return [];
  const out: Array<string> = [];
  if (raw["mode"] === "advisory")
    out.push('Configured mode "advisory" is forbidden under --strict-zero');
  const witness = raw["witness"];
  if (isRec(witness)) {
    if (Rec.has(witness, "baseline") && witness["baseline"] !== undefined)
      out.push("Configured witness.baseline is forbidden under --strict-zero");
    if (Rec.has(witness, "include") && witness["include"] !== undefined)
      out.push("Configured witness.include is forbidden under --strict-zero");
    if (Rec.has(witness, "exclude") && witness["exclude"] !== undefined)
      out.push("Configured witness.exclude is forbidden under --strict-zero");
    if (
      Rec.has(witness, "governedConfigModules") &&
      witness["governedConfigModules"] !== undefined
    )
      out.push(
        "Configured witness.governedConfigModules is forbidden under --strict-zero"
      );
    if (
      Rec.has(witness, "liveStateCalls") &&
      witness["liveStateCalls"] !== undefined
    )
      out.push(
        "Configured witness.liveStateCalls is forbidden under --strict-zero"
      );
  }
  const realize = raw["realize"];
  if (isRec(realize) && A.isArray(realize["crates"])) {
    for (let i = 0; i < realize["crates"].length; i += 1) {
      const crate = realize["crates"][i];
      if (!isRec(crate)) continue;
      const prefix = `realize.crates[${String(i)}]`;
      if (crate["excludeCfgTest"] === true)
        out.push(
          `Configured ${prefix}.excludeCfgTest is forbidden under --strict-zero`
        );
      if (crate["trimWorkspace"] === true)
        out.push(
          `Configured ${prefix}.trimWorkspace is forbidden under --strict-zero`
        );
      if (isNonEmptyArray(crate["allowedNoStdDeps"]))
        out.push(
          `Configured ${prefix}.allowedNoStdDeps is forbidden under --strict-zero`
        );
      if (isNonEmptyArray(crate["allowedFeatures"]))
        out.push(
          `Configured ${prefix}.allowedFeatures is forbidden under --strict-zero`
        );
      if (isNonEmptyArray(crate["allowedCrateTypes"]))
        out.push(
          `Configured ${prefix}.allowedCrateTypes is forbidden under --strict-zero`
        );
      if (
        Rec.has(crate, "allowedNoStdDeps") &&
        A.isArray(crate["allowedNoStdDeps"]) &&
        crate["allowedNoStdDeps"].length === 0
      )
        out.push(
          `Configured ${prefix}.allowedNoStdDeps is forbidden under --strict-zero`
        );
      if (
        Rec.has(crate, "allowedFeatures") &&
        A.isArray(crate["allowedFeatures"]) &&
        crate["allowedFeatures"].length === 0
      )
        out.push(
          `Configured ${prefix}.allowedFeatures is forbidden under --strict-zero`
        );
      if (
        Rec.has(crate, "allowedCrateTypes") &&
        A.isArray(crate["allowedCrateTypes"]) &&
        crate["allowedCrateTypes"].length === 0
      )
        out.push(
          `Configured ${prefix}.allowedCrateTypes is forbidden under --strict-zero`
        );
    }
  }
  const coverage = raw["coverage"];
  if (isRec(coverage) && isRec(coverage["boundaries"])) {
    for (const [name, rule] of Rec.toEntries(coverage["boundaries"])) {
      if (
        isRec(rule) &&
        Rec.has(rule, "exclude") &&
        rule["exclude"] !== undefined
      )
        out.push(
          `Configured coverage.boundaries.${name}.exclude is forbidden under --strict-zero`
        );
    }
  }
  return out;
};

export const inspectStrictZeroEnvironment = (i: {
  readonly root: string;
  readonly configPath?: string | undefined;
}): StrictZeroPrecheck => {
  const { root, configPath } = i;
  const rawCfg = path.resolve(root, configPath ?? C.PROOFSEAM_CONFIG_FILE);
  if (
    configPath !== undefined &&
    insideCwd({ cwd: root, file: rawCfg }) === undefined
  )
    return {
      usageError: `Config escapes --cwd: ${configPath}`,
      refusals: [],
    };
  const cfgFile = rawCfg;
  const stRes = R.try({
    try: () => fs.lstatSync(cfgFile, { throwIfNoEntry: false }),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });
  if (R.isFailure(stRes))
    return {
      usageError: `Unable to inspect config under --strict-zero: ${cfgFile} (${stRes.failure})`,
      refusals: [],
    };
  let raw: unknown;
  if (stRes.success !== undefined) {
    if (stRes.success.isSymbolicLink() || !stRes.success.isFile())
      return {
        usageError: `Config must be a regular unlinked file under --strict-zero: ${cfgFile}`,
        refusals: [],
      };
    const textRes = R.try({
      try: () => readUtf8Strict(cfgFile),
      catch: (e) => (e instanceof Error ? e.message : String(e)),
    });
    if (R.isFailure(textRes))
      return {
        usageError: `Config unreadable under --strict-zero: ${cfgFile} (${textRes.failure})`,
        refusals: [],
      };
    const parsed = C.parseStrictJson(textRes.success);
    if (R.isFailure(parsed))
      return {
        usageError: `Invalid config under --strict-zero: ${cfgFile} (${parsed.failure.message})`,
        refusals: [],
      };
    raw = parsed.success;
  }
  const configuredBaselines = collectConfiguredBaselinePaths(raw);
  const baselineRefusals = findStrictZeroBaselineFiles({
    root,
    configuredPaths: configuredBaselines,
  });
  const configRefusals = findStrictZeroRawConfigViolations(raw);
  return { refusals: [...baselineRefusals, ...configRefusals] };
};

export const verifyStrictZeroAnalysisResult = (
  value: unknown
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
  if (tool === "proofseam") {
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
      `Analysis scanned no files (${String(scanned)}) under --strict-zero`
    );
  if (Rec.has(value, "scope") && value["scope"] !== undefined)
    refusals.push("Analysis result is scoped under --strict-zero");
  const findings = value["findings"];
  if (!A.isArray(findings))
    refusals.push("Analysis result missing findings array under --strict-zero");
  else if (findings.length > 0)
    refusals.push(
      `Analysis reported ${String(findings.length)} finding(s) under --strict-zero`
    );
  if (Rec.has(value, "regressions") && value["regressions"] !== undefined) {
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
