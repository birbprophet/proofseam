import * as fs from "node:fs";
import * as path from "node:path";

import type * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Ord from "effect/Order";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as T from "effect/String";

import {
  type AnyRec,
  decJson,
  insideCwd,
  isRec,
  fail,
  inspectUnlinkedPath,
  isDir,
  readUtf8Strict,
} from "./cli-shared.ts";
import { readConfigSnapshot, readDeclaredTomlSeams } from "./config.ts";
import {
  ConfigIdentity,
  DEFAULT_BASELINE_FILE,
  describeConfig,
  extractStrictZeroFlag,
  findWitnessStrictZeroConflict,
  STRICT_ZERO_ACCEPTED_COMMANDS,
  StrictBaseline,
  strictZeroHelpersOps,
} from "./strict-zero-helpers.ts";

export {
  ConfigIdentity,
  DEFAULT_BASELINE_FILE,
  describeConfig,
  extractStrictZeroFlag,
  findWitnessStrictZeroConflict,
  STRICT_ZERO_ACCEPTED_COMMANDS,
  StrictBaseline,
};

const {
  observeBaseline,
  traceIdentity,
  listTrackedFiles,
  walkSpockFiles,
  hasGitMarker,
  showVal,
  verifyAnalysisHeader,
  verifyAnalysisBaseline,
} = strictZeroHelpersOps;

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
  ["contractLocks[].manifest", "Workflow locks can permit exceptions"],
  ["traceChecks.audits[].manifest", "Trace audit manifests can set tolerances"],
]);
const configRefusals = (raw: Readonly<AnyRec>, command: Command) => {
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
export const strictConfigRefusals = (raw: Readonly<AnyRec>) =>
  configRefusals(raw, "check");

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

const isSpockFile = (name: string): boolean => {
  const lower = T.toLowerCase(name);
  return T.endsWith(".spock")(lower) || T.endsWith(".spec.json")(lower);
};
const discoverSpockFiles = (
  root: string
): R.Result<ReadonlyArray<string>, string> => {
  const tracked = listTrackedFiles(root);
  if (tracked !== undefined) return R.succeed(A.filter(tracked, isSpockFile));
  if (hasGitMarker(root))
    return R.fail(
      "Unable to list git-tracked files under --strict-zero (specs.json)"
    );
  return R.succeed(walkSpockFiles(root, isSpockFile));
};
const stripBom = (raw: string): string =>
  T.startsWith("\uFEFF")(raw) ? T.slice(1)(raw) : raw;
const readSpecsJsonObject = (
  abs: string,
  label: string
): R.Result<AnyRec, string> => {
  const raw = R.try(() => readUtf8Strict(abs));
  if (R.isFailure(raw))
    return R.fail(
      `Unable to read specs manifest under --strict-zero: ${label}`
    );
  const parsed = decJson(stripBom(raw.success));
  if (R.isFailure(parsed) || !isRec(parsed.success))
    return R.fail(
      `Unable to parse specs manifest under --strict-zero: ${label}`
    );
  return R.succeed(parsed.success);
};
const strictSpecsRefusals = (root: string): ReadonlyArray<string> => {
  const rootReal = fs.realpathSync.native(root);
  const file = path.resolve(rootReal, "specs.json");
  const st = fs.lstatSync(file, { throwIfNoEntry: false });
  if (st === undefined) {
    const discovered = discoverSpockFiles(rootReal);
    if (R.isFailure(discovered)) return [discovered.failure];
    const spock = discovered.success;
    if (spock.length === 0) return [];
    const sample = A.join(A.take(spock, 5), ", ");
    const more = spock.length > 5 ? ` (+${String(spock.length - 5)} more)` : "";
    return [
      `Add root specs.json under --strict-zero to cover Spock files: ${sample}${more}`,
    ];
  }
  if (!st.isFile())
    return ["Root specs.json must be a regular file under --strict-zero"];
  const refusals: Array<string> = [];
  const visited = new Set<string>();
  const checkManifestFile = (
    abs: string,
    label: string
  ): AnyRec | undefined => {
    const checked = inspectUnlinkedPath({
      targetPath: abs,
      kind: "file",
      label,
    });
    if (R.isFailure(checked)) {
      refusals.push(`${checked.failure} (specs.json)`);
      return undefined;
    }
    if (checked.success === undefined) {
      refusals.push(
        `Missing specs manifest under --strict-zero (specs.json): ${label}`
      );
      return undefined;
    }
    const parsed = readSpecsJsonObject(checked.success, label);
    if (R.isFailure(parsed)) {
      refusals.push(parsed.failure);
      return undefined;
    }
    return parsed.success;
  };
  const visitManifest = (rel: string): void => {
    const norm = path.posix.normalize(T.replaceAll("\\", "/")(rel));
    if (
      norm === "" ||
      norm === "." ||
      norm === ".." ||
      path.posix.isAbsolute(norm) ||
      T.startsWith("../")(norm)
    ) {
      refusals.push(
        `Included manifest escapes root under --strict-zero in specs.json: ${rel}`
      );
      return;
    }
    if (visited.has(norm)) return;
    visited.add(norm);
    const abs = path.resolve(rootReal, norm);
    if (insideCwd({ cwd: rootReal, file: abs }) === undefined) {
      refusals.push(
        `Included manifest escapes root under --strict-zero in specs.json: ${norm}`
      );
      return;
    }
    const label =
      norm === "specs.json"
        ? "specs.json"
        : `${norm} (included from specs.json)`;
    const obj = checkManifestFile(abs, label);
    if (obj === undefined) return;
    for (const section of ["specs", "mbt", "proofs", "kani"] as const) {
      const entries = obj[section];
      if (!isRec(entries)) continue;
      for (const name of A.sort(Rec.keys(entries), Ord.String)) {
        const entry = entries[name];
        if (isRec(entry) && entry["mode"] === "manual")
          refusals.push(
            `Remove manual-only ${section} entry under --strict-zero in ${label}: ${name}`
          );
      }
    }
    const includes = obj["includes"];
    if (includes === undefined) return;
    if (!A.isArray(includes)) {
      refusals.push(`Invalid includes under --strict-zero in ${label}`);
      return;
    }
    const dir = path.posix.dirname(norm);
    for (const inc of includes) {
      if (typeof inc !== "string") {
        refusals.push(`Invalid include entry under --strict-zero in ${label}`);
        continue;
      }
      const next = dir === "." ? inc : path.posix.join(dir, inc);
      visitManifest(next);
    }
  };
  visitManifest("specs.json");
  const discovered = discoverSpockFiles(rootReal);
  if (R.isFailure(discovered)) {
    refusals.push(discovered.failure);
    return refusals;
  }
  for (const rel of discovered.success) {
    if (!T.endsWith(".spec.json")(T.toLowerCase(rel))) continue;
    const abs = path.resolve(rootReal, rel);
    if (insideCwd({ cwd: rootReal, file: abs }) === undefined) {
      refusals.push(
        `Sibling manifest escapes root under --strict-zero in specs.json: ${rel}`
      );
      continue;
    }
    const label = `${rel} (sibling manifest for specs.json)`;
    const obj = checkManifestFile(abs, label);
    if (obj === undefined) continue;
    if (obj["mode"] === "manual")
      refusals.push(
        `Remove manual-only spec entry under --strict-zero in ${label}`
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
  const declaredToml = yield* readDeclaredTomlSeams({
    cwd: root,
    jsonFile: snap?.file,
  });
  const declaredTraceDiffs = declaredToml.traceDiffs;
  if (declaredTraceDiffs.length > 0)
    refusals.push(
      `proofseam.toml declares trace-diff comparison(s) (${A.join(declaredTraceDiffs, ", ")}) that ${command} does not run under --strict-zero. Run them separately with proofseam trace-diff --config proofseam.toml`
    );
  const declaredArchSeams = declaredToml.archSeams;
  if (declaredArchSeams.length > 0)
    refusals.push(
      `proofseam.toml declares architectural seam(s) (${A.join(declaredArchSeams, ", ")}) that ${command} does not run under --strict-zero. Run them separately with proofseam gate arch-seams --input proofseam.toml --cwd . --json`
    );
  const baseline = yield* E.try({
    try: () => {
      if (command === "check") {
        if (loaded !== undefined && refusals.length === 0)
          refusals.push(...repeatedInputs(root, loaded.config));
        refusals.push(...strictSpecsRefusals(root));
      }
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
const verifyAnalysis = (
  value: unknown,
  expected?: "proofseam" | "proofseam-witness"
): ReadonlyArray<string> => {
  if (!isRec(value))
    return ["Malformed analysis result under --strict-zero: expected object"];
  const refusals: Array<string> = [];
  const tool = verifyAnalysisHeader(value, refusals, expected);
  if (tool === "proofseam" || tool === "proofseam-witness")
    verifyAnalysisBaseline(value, tool, refusals);
  const scanned = value["scannedFiles"];
  if (
    typeof scanned !== "number" ||
    !Number.isSafeInteger(scanned) ||
    scanned < 1
  )
    refusals.push(
      `Analysis scanned no files (${showVal(scanned)}) under --strict-zero. Add supported sources such as .ts or .rs`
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
