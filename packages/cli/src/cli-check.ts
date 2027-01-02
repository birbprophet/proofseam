import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import { renderAnalyzeReport, runAnalyzeReport } from "./analyze.ts";
import { cliCheckChecksOps } from "./cli-check-checks.ts";
import {
  CheckReport,
  cliCheckLeanOps,
  type LeanProject,
  type RealizeConfig,
  repoDir,
  requestedCrateRoot,
  type RunCheckInput,
} from "./cli-check-lean.ts";
import { cliCheckSupportOps } from "./cli-check-support.ts";
import * as Sh from "./cli-shared.ts";
import { readConfig, readDeclaredTomlSeams } from "./config.ts";
import { outsideVerdict, scanProfile } from "./profile.ts";
import {
  describeConfig,
  inspectStrictZeroEnvironment,
  verifyAnalyzeResult,
} from "./strict-zero.ts";

export type { RunCheckInput, TierProgressEvent } from "./cli-check-lean.ts";

const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });
export const loadConfig = readConfig;
const isLibName = (v: unknown): v is string =>
  typeof v === "string" && V.isAuditableModuleName(v);
const declaredRoots = (
  lib: unknown
): R.Result<ReadonlyArray<string>, string> => {
  if (!Sh.isRec(lib) || !isLibName(lib["name"]))
    return R.fail("a [[lean_lib]] has no valid name");
  const roots = lib["roots"] ?? [lib["name"]];
  return A.isArray(roots) && roots.length > 0 && A.every(roots, isLibName)
    ? R.succeed(roots)
    : R.fail(`[[lean_lib]] ${lib["name"]} has invalid roots`);
};
const parseLibRoots = (lakefile: string) =>
  cliCheckSupportOps.parseLibRoots(lakefile, declaredRoots);
export const leanLibRoots = (lakefile: string): ReadonlyArray<string> =>
  R.getOrElse(parseLibRoots(lakefile), () => []);

const TIMING = /\s+in\s+\d+(?:\.\d+)?\s*m?s\b/gu;
const BASE = "proofseam-baseline.json";
const out = (
  tier: Sh.Tier,
  ok: boolean,
  exitCode: number,
  summary: string,
  report?: unknown
): Sh.TierOutcome => ({
  tier,
  ok,
  exitCode,
  summary: tier === "witness" ? summary : T.replace(TIMING, "")(summary),
  ...(report === undefined ? {} : { report }),
});
const runTier = <X, Err, Env>(
  tier: Sh.Tier,
  failCode: number,
  eff: E.Effect<X, Err, Env>,
  ok: (v: X) => Sh.TierOutcome
) =>
  E.map(E.exit(eff), (ex) =>
    Exit.isFailure(ex)
      ? out(tier, false, failCode, Sh.errorMessage(ex.cause))
      : ok(ex.value)
  );
const runFormal = (cwd: string, hasRoot: boolean) =>
  cliCheckLeanOps.runFormal(cwd, hasRoot, runTier, out);
const runWitness = (
  cwd: string,
  file: string,
  cfg: C.ProofseamConfig,
  strictZero = false
) => {
  const b = cfg.witness?.baseline;
  if (b !== undefined && path.posix.normalize(b) !== BASE)
    return E.succeed(
      out("witness", false, 1, `witness.baseline must be ${BASE}; got ${b}`)
    );
  const scope = [
    ...A.map(cfg.witness?.include ?? [], (glob) => `--include=${glob}`),
    ...A.map(cfg.witness?.exclude ?? [], (glob) => `--exclude=${glob}`),
  ];
  const mathEffect =
    strictZero || cfg.witness?.mathPaths === undefined
      ? E.undefined
      : runAnalyzeReport({ cwd, config: file });
  return runTier(
    "witness",
    1,
    E.all(
      [W.runCli(["analyze", "--cwd", cwd, ...scope], strictZero), mathEffect],
      { concurrency: 1 }
    ),
    ([v, math]) => {
      const [note] =
        v.analysis === undefined ? [] : C.describeSourceScan(v.analysis);
      if (math !== undefined && math.exitCode !== 0)
        return out(
          "witness",
          false,
          math.exitCode,
          renderAnalyzeReport(math.report),
          math.report
        );
      if (strictZero) {
        const ref = cliCheckLeanOps.strictZeroWitnessRefusal(
          v.analysis,
          math?.report,
          note,
          out
        );
        if (ref !== undefined) return ref;
      }
      return {
        ...out("witness", v.exitCode === 0, v.exitCode, v.output, v.analysis),
        ...(note === undefined ? {} : { note }),
      };
    }
  );
};
const verifyArgs = E.fnUntraced(function* (
  cwd: string,
  crate: RealizeConfig["crates"][number]
) {
  const { raw, rel, workspace } = yield* cliCheckSupportOps.readRealizeRequest(
    cwd,
    crate
  );
  const root = requestedCrateRoot(raw);
  if (
    root === undefined ||
    repoDir(path.posix.join(workspace, root)) !== repoDir(crate.path)
  )
    return yield* cf(
      "config",
      `Realize request ${rel} does not name crate ${crate.path}`
    );
  return cliCheckSupportOps.formatVerifyArgs(workspace, rel, crate);
});
const runRealize = (
  cwd: string,
  file: string,
  cfg: RealizeConfig,
  auditTimeoutMs?: number,
  strictZero = false
) =>
  runTier(
    "realize",
    1,
    E.gen(function* () {
      const Rl = yield* E.promise(() => import("@proofseam/core/realize/cli"));
      if (strictZero)
        return [
          yield* Rl.runSnapshotAudit({
            cwd,
            crates: cfg.crates,
            auditTimeoutMs,
          }),
        ];
      const common = cliCheckSupportOps.realizeCommonArgs(
        cwd,
        file,
        auditTimeoutMs
      );
      const audit = yield* Rl.runCli(["audit", ...common]);
      if (cfg.check !== "verify") return [audit];
      const verified = yield* cliCheckLeanOps.runRealizeVerifyCrates({
        cwd,
        file,
        crates: cfg.crates,
        runCli: Rl.runCli,
        verifyArgs,
      });
      return [audit, ...verified];
    }),
    (runs) => {
      const ok = A.every(
        runs,
        (v) => (v.audit ?? v.verify)?.ok === true && v.exitCode === 0
      );
      return cliCheckSupportOps.formatRealizeOutcome(runs, ok, out);
    }
  );
const runLeanRoot = (
  cwd: string,
  { root, modules: roots }: LeanProject,
  cfg: C.ProofseamConfig | undefined,
  opts: {
    readonly checkEmitters?: boolean | undefined;
    readonly assayTargets?: ReadonlyArray<string> | undefined;
    readonly samples?: number | undefined;
  }
) => {
  const projectDir = path.join(cwd, root);
  const depConfig = cliCheckSupportOps.verifierDepConfig(cwd, cfg);
  const {
    assayActive,
    assayTargets,
    checkEmitters,
    requestFor,
    requests,
    samples,
  } = cliCheckSupportOps.prepareLeanRoot(root, roots, cfg, opts);
  if (assayActive) {
    return runTier(
      "verifier",
      2,
      E.gen(function* () {
        const timeoutMs = yield* Sh.VerifyStepLimit;
        const config = {
          projectDir,
          workspaceDir: cwd,
          timeoutMs,
          ...depConfig,
        };
        const rootResults = yield* E.forEach(
          roots,
          (moduleName) =>
            cliCheckLeanOps.isolateAssay(
              moduleName,
              E.gen(function* () {
                const req = requestFor(moduleName);
                const { audit, targets } =
                  yield* cliCheckSupportOps.auditAndResolveTargets({
                    config,
                    req,
                    moduleName,
                    assayTargets,
                    checkEmitters,
                  });
                if (targets.length === 0)
                  return {
                    moduleName,
                    ok: true,
                    audit,
                    targets,
                    assayReports: [] as ReadonlyArray<V.AssayReport>,
                  };
                const choiceError = V.choiceTargetError({
                  audit,
                  moduleName,
                  targets,
                });
                if (choiceError !== undefined) return yield* choiceError;
                return yield* cliCheckLeanOps.runAssayHoleGate({
                  config,
                  req,
                  moduleName,
                  audit,
                  targets,
                  samples,
                });
              })
            ),
          { concurrency: 1 }
        );
        if (!checkEmitters) return rootResults;
        const importedResults = yield* cliCheckLeanOps.runImportedAssay({
          rootResults,
          roots,
          config,
          requestFor,
          samples,
        });
        return [...rootResults, ...importedResults];
      }),
      (results) => {
        const allAssayReports = A.flatMap(results, (r) => r.assayReports);
        const ok =
          A.every(results, (r) => r.ok) && V.assayGatePassed(allAssayReports);
        const formatted = cliCheckLeanOps.formatAssaySummaryAndReport(
          results,
          allAssayReports
        );
        return out(
          "verifier",
          ok,
          ok ? 0 : 2,
          formatted.text,
          formatted.report
        );
      }
    );
  }
  return cliCheckSupportOps.runIsolatedLeanRoot(
    cwd,
    projectDir,
    requests,
    depConfig,
    runTier,
    out
  );
};

const runVerifier = (
  cwd: string,
  cfg: C.ProofseamConfig | undefined,
  roots: ReadonlyArray<{ readonly root: string; readonly found: boolean }>,
  opts: Parameters<typeof runLeanRoot>[3]
) => {
  const missing = A.filter(roots, (r) => !r.found);
  if (missing.length > 0)
    return E.succeed(
      out("verifier", false, 1, cliCheckSupportOps.missingRootsSummary(missing))
    );
  const parsed = cliCheckLeanOps.parseLeanProjects(cwd, roots, parseLibRoots);
  const malformed = A.getFailures(parsed);
  if (malformed.length > 0)
    return E.succeed(out("verifier", false, 1, A.join(malformed, "\n")));
  const projects = A.getSuccesses(parsed);
  const [only, ...more] = projects;
  if (only !== undefined && more.length === 0)
    return runLeanRoot(cwd, only, cfg, opts);
  return E.map(
    cliCheckSupportOps.runMultiRootProjects(projects, (p) =>
      runLeanRoot(cwd, p, cfg, opts)
    ),
    (results) => {
      const formatted = cliCheckSupportOps.formatMultiRootVerifier(results);
      return out(
        "verifier",
        A.every(results, (r) => r.ok),
        A.every(results, (r) => r.ok) ? 0 : 2,
        formatted.summary,
        formatted.report
      );
    }
  );
};

const withMints = (
  cwd: string,
  roots: ReadonlyArray<string>,
  bindings: ReadonlyArray<C.AntiTheaterBinding>,
  verified: Sh.TierOutcome
) =>
  bindings.length === 0 || !verified.ok
    ? E.succeed(verified)
    : E.map(
        E.result(cliCheckLeanOps.mintBindings(cwd, roots, bindings)),
        (minted): Sh.TierOutcome =>
          R.isFailure(minted)
            ? {
                ...verified,
                ok: false,
                exitCode: 2,
                summary: `${verified.summary}\n${minted.failure.message}`,
              }
            : cliCheckSupportOps.applyMints(verified, minted.success)
      );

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

export const runCheck = E.fn("Proofseam.runCheck")(function* (
  input: RunCheckInput
): E.fn.Return<CheckReport, Sh.ProofseamCliError, Sh.CliServices> {
  const rawCwd = path.resolve(input.cwd);
  const cwd = yield* cliCheckLeanOps.resolveCheckCwd(rawCwd);
  const pre =
    input.strictZero === true
      ? yield* inspectStrictZeroEnvironment(cwd, input.config, rawCwd, "check")
      : undefined;
  if (pre !== undefined && pre.refusals.length > 0)
    return cliCheckLeanOps.preRefusalReport(cwd, pre);
  const loaded =
    pre === undefined
      ? yield* loadConfig(cwd, input.config, rawCwd)
      : pre.loaded;
  const declaredToml =
    pre === undefined
      ? yield* readDeclaredTomlSeams({ cwd, jsonFile: loaded?.file })
      : { traceDiffs: [], archSeams: [] };
  const declaredTraceDiffs = declaredToml.traceDiffs;
  const declaredArchSeams = declaredToml.archSeams;
  const notRunItems = [
    ...(declaredTraceDiffs.length > 0
      ? cliCheckSupportOps.makeNotRun(declaredTraceDiffs)
      : []),
    ...(declaredArchSeams.length > 0
      ? cliCheckSupportOps.makeArchSeamsNotRun(declaredArchSeams)
      : []),
  ];
  const notRun = notRunItems.length > 0 ? notRunItems : undefined;
  const cfg = loaded?.config;
  const { formalSpecs, leanRoots, rootSpecs } =
    yield* cliCheckSupportOps.discoverWorkspaceSpecs(cwd, cfg);
  const plan: Record<Sh.Tier, boolean> = {
    formal: rootSpecs || formalSpecs,
    witness: cfg?.witness !== undefined || pre !== undefined,
    realize: cfg?.realize !== undefined,
    verifier: A.every(leanRoots, (r) => r.found) || cfg?.verifier !== undefined,
  };
  const assayRequested = cliCheckSupportOps.isAssayRequested(input, cfg);
  const effectiveSamples = input.samples ?? cfg?.verifier?.assaySamples;
  if (effectiveSamples !== undefined && !assayRequested)
    return yield* cf(
      "usage",
      "--assay-samples requires --assay or --check-emitters"
    );
  if (assayRequested && !plan.verifier)
    return yield* cf(
      "config",
      "Assay gates require lean/lakefile.toml or verifier.leanRoots"
    );
  const tiers: Array<Sh.TierOutcome> = [];
  const verdicts: Array<C.ObligationVerdict> = [];
  const execTier = (
    tier: Sh.Tier,
    eff: E.Effect<Sh.TierOutcome, never, Sh.CliServices>
  ) =>
    cliCheckLeanOps.execTier({
      tier,
      eff,
      strict: input.strict,
      onTier: input.onTier,
      tiers,
      verdicts,
    });
  if (plan.formal) yield* execTier("formal", runFormal(cwd, rootSpecs));
  if (loaded !== undefined && plan.witness)
    yield* execTier(
      "witness",
      runWitness(cwd, loaded.file, loaded.config, input.strictZero === true)
    );
  const { coverage, formula } = yield* cliCheckLeanOps.runFormulaAndCoverage({
    cwd,
    rawCwd,
    pre,
    cfg,
  });
  const effectiveAuditTimeoutMs = input.auditTimeoutMs;
  if (loaded?.config.realize !== undefined)
    yield* execTier(
      "realize",
      runRealize(
        cwd,
        loaded.file,
        loaded.config.realize,
        effectiveAuditTimeoutMs,
        pre !== undefined
      )
    );
  if (plan.verifier) {
    const opts = {
      checkEmitters: input.checkEmitters,
      assayTargets: input.assayTargets,
      samples: input.samples,
    };
    const additional =
      pre !== undefined &&
      (cfg?.verifier?.checkEmitters === true || input.checkEmitters === true);
    const standard = runVerifier(
      cwd,
      additional ? undefined : cfg,
      leanRoots,
      additional ? { ...opts, checkEmitters: false } : opts
    ).pipe(
      E.flatMap((verified) =>
        withMints(
          cwd,
          A.map(leanRoots, (r) => r.root),
          cfg?.verifier?.antiTheater ?? [],
          verified
        )
      )
    );
    const verifierEff = additional
      ? E.map(
          E.all([standard, runVerifier(cwd, cfg, leanRoots, opts)], {
            concurrency: 1,
          }),
          ([base, emitters]) =>
            cliCheckLeanOps.mergeVerifierOutcomes(base, emitters)
        )
      : standard;
    yield* execTier(
      "verifier",
      cliCheckSupportOps.withStepLimit(verifierEff, effectiveAuditTimeoutMs)
    );
  }
  const checks =
    cfg === undefined
      ? []
      : yield* cliCheckChecksOps.runDeclaredChecks({
          cwd,
          cfg,
          auditTimeoutMs: effectiveAuditTimeoutMs,
          runBoundaryGateCheck,
          traceDiffArgs,
          checkTraceAuditEntrypoints,
        });
  if (
    pre !== undefined &&
    checks.length !== cliCheckLeanOps.declaredCheckCount(cfg)
  )
    return yield* cf(
      "config",
      "Incomplete declared checks under --strict-zero"
    );
  if (input.strict)
    for (const d of yield* scanProfile(cwd)) verdicts.push(outsideVerdict(d));
  if (checks.length === 0) {
    if (tiers.length === 0 && verdicts.length === 0)
      verdicts.push({ kind: "undecided", reason: "missing-evidence" });
  }
  const baseline =
    pre === undefined
      ? undefined
      : yield* cliCheckLeanOps.resolveStrictBaseline(
          cwd,
          tiers,
          formula?.report.baseline.existed === true
        );
  return cliCheckSupportOps.buildCheckReport({
    pre,
    formula,
    coverage,
    baseline,
    verdicts,
    checks,
    notRun,
    cfg,
    loadedFile: loaded?.file,
    cwd,
    ok:
      (formula === undefined ||
        (formula.exitCode === 0 &&
          verifyAnalyzeResult(formula.report).length === 0)) &&
      (coverage === undefined || coverage.exitCode === 0) &&
      baseline?.existed !== true &&
      A.every(tiers, (t) => t.ok) &&
      A.every(checks, (c) => c.ok) &&
      A.every(verdicts, C.gatePasses(true)),
    plan,
    tiers,
  });
});
export const encCheck = S.encodeEffect(S.fromJsonString(CheckReport));
export const renderCheck = (r: CheckReport) =>
  A.join(
    [
      cliCheckSupportOps.renderCheckHeader(r),
      ...(r.configDigest === undefined || r.formula?.configDigest !== undefined
        ? []
        : [
            describeConfig({
              configDigest: r.configDigest,
              configMode: r.configMode ?? null,
            }),
          ]),
      ...cliCheckLeanOps.renderCheckMid(r),
      ...A.map(r.tiers, (t) =>
        t.ok
          ? `  ${t.tier}: PASS${t.note === undefined ? "" : `\n    ${t.note}`}`
          : cliCheckLeanOps.renderFailedTier(t)
      ),
      ...cliCheckLeanOps.renderCheckOutcomes(r),
    ],
    "\n"
  );
