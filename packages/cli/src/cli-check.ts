import * as fs from "node:fs";
import * as path from "node:path";

import { formal } from "@milkenjoyer/formal/cli";
import * as C from "@proofseam/contract";
import * as R from "@proofseam/realize/cli";
import { parseToml } from "@proofseam/witness";
import * as W from "@proofseam/witness/cli";
import * as A from "effect/Array";
import * as Console from "effect/Console";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  CheckReport,
  type CliServices,
  errorMessage,
  fail,
  insideCwd,
  isRec,
  type ProofseamCliError,
  regularFile,
  type Tier,
  type TierOutcome,
  TIERS,
  UNPINNED,
  verifyModules,
} from "./cli-shared.ts";

const cliFail = (code: ProofseamCliError["code"], message: string) =>
  fail({ code, message });

export interface LoadedConfig {
  readonly file: string;
  readonly config: C.ProofseamConfig;
}

export const loadConfig = E.fnUntraced(function* (
  cwd: string,
  explicit: string | undefined,
  rawCwd: string = cwd
) {
  const rel =
    explicit === undefined
      ? C.PROOFSEAM_CONFIG_FILE
      : (insideCwd({ cwd, file: path.resolve(cwd, explicit) }) ??
        insideCwd({ cwd: rawCwd, file: path.resolve(rawCwd, explicit) }));
  if (rel === undefined)
    return yield* cliFail(
      "config",
      `Config escapes --cwd: ${explicit ?? path.resolve(cwd, C.PROOFSEAM_CONFIG_FILE)}`
    );
  const file = path.resolve(cwd, rel);
  const exists = yield* regularFile({ cwd, rel });
  if (!exists && explicit === undefined) return undefined;
  if (!exists)
    return yield* cliFail("config", `Config not found: ${explicit ?? ""}`);
  const raw = yield* E.try({
    try: () => fs.readFileSync(file, "utf8"),
    catch: () => cliFail("io", `Config unreadable: ${file}`),
  });
  const dec = C.decodeProofseamConfig(raw);
  if (Result.isFailure(dec))
    return yield* cliFail(
      "config",
      `Invalid config ${file}: ${dec.failure.message}`
    );
  const loaded: LoadedConfig = { file, config: dec.success };
  return loaded;
});

export const leanLibRoots = (lakefile: string): ReadonlyArray<string> => {
  const parsed = parseToml(lakefile);
  if (Result.isFailure(parsed)) return [];
  const libs = parsed.success["lean_lib"];
  if (!A.isArray(libs)) return [];
  const roots: Array<string> = [];
  for (const lib of libs) {
    if (!isRec(lib)) continue;
    const explicit = lib["roots"];
    if (A.isArray(explicit)) {
      for (const item of explicit)
        if (typeof item === "string" && item !== "") roots.push(item);
    } else if (typeof lib["name"] === "string" && lib["name"] !== "")
      roots.push(lib["name"]);
  }
  return A.dedupe(roots);
};

interface TierPlan {
  readonly formal: boolean;
  readonly witness: boolean;
  readonly realize: boolean;
  readonly verifier: boolean;
  readonly rootSpecs: boolean;
}

const ROOT_SPECS = "specs.json";
const FORMAL_SPECS = path.join("formal", "specs.json");
const LAKEFILE = path.join("lean", "lakefile.toml");

const planTiers = E.fnUntraced(function* (
  cwd: string,
  config: C.ProofseamConfig | undefined
) {
  const rootSpecs = yield* regularFile({ cwd, rel: ROOT_SPECS });
  const formalSpecs = yield* regularFile({ cwd, rel: FORMAL_SPECS });
  const lakefile = yield* regularFile({ cwd, rel: LAKEFILE });
  const plan: TierPlan = {
    formal: rootSpecs || formalSpecs,
    rootSpecs,
    witness: config?.witness !== undefined,
    realize: (config?.realize?.crates.length ?? 0) > 0,
    verifier: lakefile,
  };
  return plan;
});

const TIMING = /\s+in\s+\d+(?:\.\d+)?\s*m?s\b/gu;

const outcome = (
  tier: Tier,
  ok: boolean,
  exitCode: number,
  summary: string,
  report?: unknown
): TierOutcome =>
  report === undefined
    ? { tier, ok, exitCode, summary: Str.replace(TIMING, "")(summary) }
    : { tier, ok, exitCode, summary: Str.replace(TIMING, "")(summary), report };

const captureConsole = (lines: Array<string>): Console.Console => {
  const push = (...args: ReadonlyArray<unknown>) => {
    lines.push(A.join(A.map(args, String), " "));
  };
  return {
    ...globalThis.console,
    log: push,
    error: push,
    info: push,
    warn: push,
  };
};

const runFormalTier = (cwd: string, rootSpecs: boolean) =>
  E.gen(function* () {
    if (!rootSpecs)
      return outcome(
        "formal",
        false,
        1,
        "formal/specs.json is not loaded by @milkenjoyer/formal; declare specs in the root specs.json or sibling *.spec.json manifests"
      );
    const lines: Array<string> = [];
    const exit = yield* formal(cwd).pipe(
      E.scoped,
      E.provideService(Console.Console, captureConsole(lines)),
      E.exit
    );
    if (Exit.isFailure(exit))
      return outcome("formal", false, 1, errorMessage(exit.cause));
    return outcome("formal", exit.value === 0, exit.value, A.join(lines, "\n"));
  });

const DEFAULT_BASELINE = "proofseam-baseline.json";

const runWitnessTier = (cwd: string, config: C.ProofseamConfig) =>
  E.gen(function* () {
    const baseline = config.witness?.baseline;
    if (
      baseline !== undefined &&
      path.posix.normalize(baseline) !== DEFAULT_BASELINE
    )
      return outcome(
        "witness",
        false,
        1,
        `witness.baseline must be ${DEFAULT_BASELINE}; got ${baseline}`
      );
    const exit = yield* E.exit(W.runCli(["analyze", "--cwd", cwd]));
    if (Exit.isFailure(exit))
      return outcome("witness", false, 1, errorMessage(exit.cause));
    return outcome(
      "witness",
      exit.value.exitCode === 0,
      exit.value.exitCode,
      exit.value.output
    );
  });

const runRealizeTier = (cwd: string, file: string) =>
  E.gen(function* () {
    const exit = yield* E.exit(
      R.runCli(["audit", "--cwd", cwd, "--config", file])
    );
    if (Exit.isFailure(exit))
      return outcome("realize", false, 1, errorMessage(exit.cause));
    const audit = exit.value.audit;
    const ok = audit?.ok === true && exit.value.exitCode === 0;
    return outcome(
      "realize",
      ok,
      ok ? 0 : Math.max(exit.value.exitCode, 1),
      exit.value.output,
      audit
    );
  });

const runVerifierTier = (cwd: string) =>
  E.gen(function* () {
    const projectDir = path.join(cwd, "lean");
    const lakefile = fs.readFileSync(
      path.join(projectDir, "lakefile.toml"),
      "utf8"
    );
    const roots = leanLibRoots(lakefile);
    if (roots.length === 0)
      return outcome(
        "verifier",
        false,
        1,
        "lean/lakefile.toml declares no [[lean_lib]] name"
      );
    const requests = A.map(roots, (moduleName) => ({
      moduleName,
      specHash: UNPINNED,
      sourcePath: path.join(
        "lean",
        `${Str.replaceAll(".", "/")(moduleName)}.lean`
      ),
    }));
    const exit = yield* E.exit(
      verifyModules({ config: { projectDir, workspaceDir: cwd }, requests })
    );
    if (Exit.isFailure(exit))
      return outcome("verifier", false, 2, errorMessage(exit.cause));
    return outcome(
      "verifier",
      true,
      0,
      A.join(
        A.map(
          exit.value,
          (r) =>
            `${r.moduleName}: ${String(r.theoremCount)} theorems, ${r.specHash}`
        ),
        "\n"
      ),
      exit.value
    );
  });

export interface RunCheckInput {
  readonly cwd: string;
  readonly config?: string | undefined;
}

export const runCheck = E.fn("Proofseam.runCheck")(function* (
  input: RunCheckInput
): E.fn.Return<CheckReport, ProofseamCliError, CliServices> {
  const rawCwd = path.resolve(input.cwd);
  const st = fs.statSync(rawCwd, { throwIfNoEntry: false });
  if (st?.isDirectory() !== true)
    return yield* cliFail("io", `Not a directory: ${rawCwd}`);
  const cwd = fs.realpathSync(rawCwd);
  const loaded = yield* loadConfig(cwd, input.config, rawCwd);
  const config = loaded?.config;
  const plan = yield* planTiers(cwd, config);
  const tiers: Array<TierOutcome> = [];
  if (plan.formal) {
    const t = yield* runFormalTier(cwd, plan.rootSpecs);
    tiers.push(t);
  }
  if (plan.witness && config !== undefined) {
    const t = yield* runWitnessTier(cwd, config);
    tiers.push(t);
  }
  if (plan.realize && loaded !== undefined) {
    const t = yield* runRealizeTier(cwd, loaded.file);
    tiers.push(t);
  }
  if (plan.verifier) {
    const t = yield* runVerifierTier(cwd);
    tiers.push(t);
  }
  return {
    tool: "proofseam",
    command: "check",
    mode: config?.mode ?? "advisory",
    config: loaded === undefined ? null : path.relative(cwd, loaded.file),
    ok: A.every(tiers, (t) => t.ok),
    ran: A.filter(TIERS, (t) => plan[t]),
    skipped: A.filter(TIERS, (t) => !plan[t]),
    tiers,
  };
});

const encCheckRaw = S.encodeEffect(S.fromJsonString(CheckReport));
export const encCheck = (report: CheckReport) => encCheckRaw(report);

const indent = (text: string) =>
  A.join(
    A.map(
      A.filter(Str.split("\n")(text), (l) => l !== ""),
      (l) => `    ${l}`
    ),
    "\n"
  );

export const renderCheck = (r: CheckReport): string =>
  A.join(
    [
      `proofseam check: ${r.ok ? "PASS" : "FAIL"} (mode: ${r.mode}, config: ${r.config ?? "none"})`,
      ...A.map(r.tiers, (t) =>
        t.ok
          ? `  ${t.tier}: PASS`
          : `  ${t.tier}: FAIL (exit ${String(t.exitCode)})\n${indent(t.summary)}`
      ),
      `  ran: ${r.ran.length === 0 ? "-" : A.join(r.ran, ", ")} | skipped: ${r.skipped.length === 0 ? "-" : A.join(r.skipped, ", ")}`,
    ],
    "\n"
  );
