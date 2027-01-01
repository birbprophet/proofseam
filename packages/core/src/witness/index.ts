import * as p from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import * as A from "effect/Array";
import { Argument, CliError, CliOutput, Command } from "effect/cli";
import * as Clock from "effect/Clock";
import * as E from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  byModule,
  cliErrorText,
  type CliResult,
  encA,
  encI,
  encodeSources,
  encW,
  fail,
  fmtI,
  HELP,
  hThm,
  normalizeArgv,
  parseTimeout,
  SHARED_FLAGS,
  witnessCliOps,
  type WitnessRunState,
} from "./cli-helpers.ts";
import {
  ClauseVerdict,
  DeclFinding,
  type DiffLeanSpecsInput,
  DriftKind,
  err,
  isDisallowedDepPath,
  leanReqs,
  leanThreadArgs,
  MAX_TIMEOUT_MS,
  parseImports,
  parseToml,
  sourceHashVersion,
  StatementImmutabilityReport,
  sync,
  TheoremHashEntry,
  type VerifyStatementImmutabilityInput,
  WITNESS_MEMORY_MAX_MIB,
  WitnessError,
  WitnessReport,
} from "./core.ts";
import {
  AnalysisReport,
  invalidAllowAxiom,
  invalidSpecRoot,
  resolveAnalyzeOperation,
  runAnalyze,
} from "./dx.ts";
import { type AmbPlan, findAmb, type FindAmbInput } from "./plan.ts";
import {
  ASSURANCE_LEDGER_BUCKETS,
  AssuranceLedger,
  AssuranceLedgerBucket,
  type AssuranceLedgerInput,
  AssuranceLedgerRow,
  buildAssuranceLedger,
  effectiveBlocking,
  formatApprovals,
  renderAssuranceLedger,
  renderPrReport,
} from "./report.ts";
import { renderSpecDriftRepro } from "./repro.ts";
import { AnalyzeLang } from "./rust-std-analyze.ts";

const { executePlan, loadSources, mentioned, toJ } = witnessCliOps;

const prepCtx = function* (i: DiffLeanSpecsInput, hOnly: boolean) {
  if (
    i.timeoutMs !== undefined &&
    (!Number.isSafeInteger(i.timeoutMs) ||
      i.timeoutMs <= 0 ||
      i.timeoutMs > MAX_TIMEOUT_MS)
  )
    return yield* err(`Invalid timeoutMs: ${String(i.timeoutMs)}`);
  const badRoot = invalidSpecRoot(i.specRoots);
  if (badRoot !== undefined) return yield* err(`Invalid specRoot: ${badRoot}`);
  const badAxiom = invalidAllowAxiom(i.allowAxioms);
  if (badAxiom !== undefined) return yield* err(badAxiom);
  const t0 = yield* Clock.currentTimeMillis;
  const ld = yield* sync(() => loadSources(i));
  if (!ld) return yield* err("Provide base/head");
  if (
    A.every(
      [...ld.bM.values(), ...ld.hM.values()],
      (source) => Str.trim(source) === ""
    )
  )
    return yield* err("No Lean source to compare");
  const { res, lr, rt0 } = yield* executePlan(i, ld, hOnly);
  const mode = lr ? ("lake" as const) : ("standalone" as const);
  const toolchain = res.version ? `leanprover/lean4:v${res.version}` : rt0.tc;
  const durationMs = (yield* Clock.currentTimeMillis) - t0;
  const acceptedAxiomUses = res.acceptedAxiomUses ?? [];
  const requested = i.allowAxioms ?? [];
  const used = new Set(A.map(acceptedAxiomUses, (use) => use.axiom));
  const unused = A.filter(requested, (name) => !used.has(name));
  if (A.some(acceptedAxiomUses, (use) => !requested.includes(use.axiom)))
    return yield* err("Unexpected axiom approval");
  const approvals = {
    acceptedAxiomUses,
    acceptedAxiomUseCount: acceptedAxiomUses.length,
  };
  if (unused.length > 0 || (hOnly && res.findings.length > 0)) {
    const lines = A.map(
      res.findings,
      (f) => `${f.kind} ${f.name}: ${f.detail}`
    );
    for (const name of unused)
      lines.push(`Invalid or unused --allow-axiom: ${name}`);
    return yield* WitnessError.make({
      message: A.join(lines, "\n") + formatApprovals(approvals),
      ...(requested.length === 0
        ? {}
        : {
            axiomJson: encodeSources({
              ...approvals,
              unusedAllowAxioms: unused,
              errors: lines,
            }),
          }),
    });
  }
  const summary: Partial<typeof approvals> =
    requested.length > 0 ? approvals : {};
  return { ld, res, mode, toolchain, durationMs, approvals: summary };
};

export const diffLeanSpecs = E.fn("Witness.diffLeanSpecs")(function* (
  i: DiffLeanSpecsInput
) {
  const { ld, res, mode, toolchain, durationMs, approvals } = yield* prepCtx(
    i,
    false
  );
  const pr = `${i.prTitle ?? ""}\n${i.prBody ?? ""}`;
  const [hasPr, prL] = [Str.trim(pr) !== "", Str.toLowerCase(pr)];
  const um = (f: DeclFinding) =>
    hasPr && f.kind !== "REFACTOR_ONLY" && !mentioned(prL, f);
  const findings = A.map(res.findings, (f) => {
    const { reproSnippet: _dropped, ...rest } = f;
    const base = { ...rest, unmentioned: um(rest) };
    const reproSnippet = renderSpecDriftRepro(base);
    return reproSnippet === undefined ? base : { ...base, reproSnippet };
  });
  const unm = A.dedupe(
    A.flatMap(findings, (f) => (f.unmentioned ? [f.name] : []))
  );
  const ks = new Set(A.map(findings, (f) => f.kind));
  let v: DriftKind = ks.has("SPEC_CHANGED") ? "SPEC_CHANGED" : "REFACTOR_ONLY";
  if (ks.has("UNCOVERED_CHANGE")) v = "UNCOVERED_CHANGE";
  if (ks.has("SILENT_WEAKENING")) v = "SILENT_WEAKENING";
  const hOf = (m: Map<string, string>) =>
    C.sha256Digest(
      ld.multi
        ? encodeSources([sourceHashVersion, A.sort([...m], byModule)])
        : (m.get("_PSMod") ?? "")
    );
  const report = {
    ...approvals,
    verdict: v,
    blocking: false,
    mode,
    toolchain,
    ...(ld.multi ? ({ sourceHashVersion } as const) : {}),
    baseHash: hOf(ld.bM),
    headHash: hOf(ld.hM),
    durationMs,
    findings,
    unmentionedSymbols: unm,
  };
  return { ...report, blocking: effectiveBlocking(report) };
});

export const verifyStatementImmutability = E.fn(
  "Witness.verifyStatementImmutability"
)(function* (i: VerifyStatementImmutabilityInput) {
  const { res, mode, toolchain, durationMs, approvals } = yield* prepCtx(
    i,
    true
  );
  const flt = i.theorems && i.theorems.length > 0 ? i.theorems : undefined;
  const allK = [...Rec.keys(res.baseTheorems), ...Rec.keys(res.headTheorems)];
  const ns = A.sort(Order.String)(A.dedupe(flt ?? allK));
  const absent = A.findFirst(
    ns,
    (name) =>
      !Rec.has(res.baseTheorems, name) && !Rec.has(res.headTheorems, name)
  );
  if (absent._tag === "Some")
    return yield* err(
      `Theorem absent from both base and head: ${absent.value}`
    );
  const entries: Array<TheoremHashEntry> = A.map(ns, (name) => {
    const [bS, hS] = [
      Rec.get(res.baseTheorems, name),
      Rec.get(res.headTheorems, name),
    ];
    const bH = bS._tag === "Some" ? hThm(bS.value) : undefined;
    const hH = hS._tag === "Some" ? hThm(hS.value) : undefined;
    let status: TheoremHashEntry["status"] = "added";
    if (bH && hH) status = bH === hH ? "unchanged" : "changed";
    else if (bH) status = "removed";
    return {
      name,
      ...(bH ? { baseHash: bH } : {}),
      ...(hH ? { headHash: hH } : {}),
      status,
    };
  });
  const violations = A.filter(
    entries,
    (e) => e.status === "changed" || e.status === "removed"
  );
  return {
    ...approvals,
    immutable: violations.length === 0,
    mode,
    toolchain,
    durationMs,
    checkedCount: entries.length,
    entries,
    violations,
  };
});

export {
  ASSURANCE_LEDGER_BUCKETS,
  AssuranceLedger,
  AssuranceLedgerBucket,
  AssuranceLedgerRow,
  buildAssuranceLedger,
  ClauseVerdict,
  DeclFinding,
  DriftKind,
  effectiveBlocking,
  findAmb,
  isDisallowedDepPath,
  leanReqs,
  leanThreadArgs,
  MAX_TIMEOUT_MS,
  parseImports,
  parseToml,
  renderAssuranceLedger,
  renderPrReport,
  StatementImmutabilityReport,
  TheoremHashEntry,
  WITNESS_MEMORY_MAX_MIB,
  WitnessError,
  WitnessReport,
};
export type {
  AmbPlan,
  AssuranceLedgerInput,
  CliResult,
  DiffLeanSpecsInput,
  FindAmbInput,
  VerifyStatementImmutabilityInput,
};
export {
  renderSpecDriftRepro,
  WitnessReproFormat,
  WitnessReproSnippet,
} from "./repro.ts";
export type { SpecDriftReproInput } from "./repro.ts";
export {
  AnalysisReport,
  AnalyzeError,
  collectDiagnostics,
  collectFormulaDiagnostics,
  computeDagWaves,
  decodeSourceScope,
  invalidSpecRoot,
  isCompilerAuxName,
  isImportOnlyLean,
  isVisibilityMovePair,
  matchesSpecRoot,
  moduleDeclaresSpecRoot,
  resolveAnalyzeOperation,
  runAnalyze,
  scheduleDag,
} from "./dx.ts";
export type { AnalyzeOperation, DagNode, RunAnalyzeInput } from "./dx.ts";
export { classifyTsProfile, parseJsSync } from "./js-parse.ts";
export { detectTautologicalObligations } from "./obligation-tautology.ts";
export type {
  ObligationBudgetExhaustion,
  ObligationFinding,
  ObligationFindingKind,
} from "./obligation-tautology.ts";
export { analyzePolicyFieldReads } from "./policy-field-read.ts";
export type {
  PolicyFieldReadCode,
  PolicyFieldReadDiagnostic,
  PolicyFieldReadInput,
  PolicyFieldReadReport,
} from "./policy-field-read.ts";
export {
  AnalyzeLang,
  analyzeRustStdSource,
  collectRustStdDiagnostics,
  RustStdFindingKind,
  skipDirsForLang,
  skipReForLang,
  sourceReForLang,
  tokenizeRustSource,
} from "./rust-std-analyze.ts";
export type {
  RustLexResult,
  RustStdFinding,
  RustToken,
  RustTokenKind,
} from "./rust-std-analyze.ts";
export {
  analyzeZeroMagicConstantSource,
  evaluateZeroMagicConstantGate,
  evaluateZeroMagicConstantGateJson,
  needsRustAnalyzer,
  prepareRustAnalyzer,
  runZeroMagicConstantGateJson,
} from "./zero-magic-constant.ts";
export {
  computeCoverageVerdictDigest,
  COVERAGE_SCHEMA_VERSION,
  COVERAGE_SKIP_DIRS,
  CoverageBoundaryResult,
  CoverageBoundaryRule,
  CoverageConfig,
  CoverageDiscoveredExport,
  CoverageExportKind,
  CoverageGroupSummary,
  CoverageIssue,
  CoverageIssueCode,
  CoverageReport,
  CoverageSeamDeclaration,
  CoverageSeamMatch,
  CoverageSeamRef,
  decodeCoverageConfigJson,
  decodeCoverageConfigUnknown,
  DEFAULT_COVERAGE_EXPORT_KINDS,
  evaluateCoverage,
  extractExportsForFile,
  extractRustExports,
  extractSeamsFromManifestJson,
  extractSeamsFromSpecsJson,
  extractTsExports,
  isRustCoverageFile,
  isTsCoverageFile,
  matchesSymbolPattern,
  renderCoverageReport,
} from "./coverage.ts";
export type { EvaluateCoverageInput } from "./coverage.ts";
export { EffectTag, evaluateSeamDependencies } from "./seam-deps.ts";
export type { EffectTags, ImportGraph, SeamDepsInput } from "./seam-deps.ts";

export const runCli = E.fn("Witness.runCli")(function* (
  av: ReadonlyArray<string>,
  strictZero: boolean = false
): E.fn.Return<CliResult, WitnessError> {
  const norm = yield* normalizeArgv(av);
  const state: WitnessRunState = {
    helpRequested: false,
  };

  const rootParent = Command.make("proofseam-witness", {
    baseArg: Argument.String("base").pipe(Argument.optional),
    headArg: Argument.String("head").pipe(Argument.optional),
  }).pipe(Command.withSharedFlags(SHARED_FLAGS));

  const explainCmd = Command.make(
    "explain",
    {
      code: Argument.String("code").pipe(Argument.optional),
    },
    (cfg) =>
      E.gen(function* () {
        if ((yield* rootParent).allowAxiom.length > 0)
          return yield* fail("--allow-axiom requires comparison");
        const code = Option.getOrUndefined(cfg.code);
        const rec = code ? C.explainDiagnostic(code) : undefined;
        if (!rec || rec._tag === "None")
          return yield* fail(`Unknown diagnostic: ${code ?? ""}`);
        state.result = { output: C.formatExplain(rec.value), exitCode: 0 };
      })
  );

  const analyzeCmd = Command.make("analyze", {}, () =>
    E.gen(function* () {
      const f = yield* rootParent;
      if (f.allowAxiom.length > 0)
        return yield* fail("--allow-axiom requires comparison");
      const bmOpt = Option.getOrUndefined(f.baseline);
      const count =
        Number(bmOpt !== undefined) +
        Number(f.baselineInit) +
        Number(f.baselineUpdate);
      if (count > 1) return yield* fail("Unknown: --baseline");
      let bm = bmOpt;
      if (bm === undefined && f.baselineInit) bm = "init";
      else if (bm === undefined && f.baselineUpdate) bm = "update";
      if (bm !== undefined && bm !== "init" && bm !== "update")
        return yield* fail(`Invalid --baseline: ${bm}`);
      const langOpt = Option.getOrUndefined(f.lang);
      if (langOpt !== undefined && !S.is(AnalyzeLang)(langOpt))
        return yield* fail(
          `Invalid --lang: ${langOpt} (expected ts, rust, or auto)`
        );
      const operation = yield* resolveAnalyzeOperation({
        preview: f.preview,
        baselineMode: bm,
      }).pipe(E.mapError((e) => fail(e.message)));
      const ran = yield* runAnalyze(
        {
          cwd: Option.getOrUndefined(f.cwd) ?? ".",
          operation,
          ...(langOpt === undefined ? {} : { lang: langOpt }),
          ...(f.include.length > 0 ? { include: f.include } : {}),
          ...(f.exclude.length > 0 ? { exclude: f.exclude } : {}),
        },
        strictZero
      ).pipe(E.mapError((e) => fail(String(e))));
      state.result = f.json
        ? { ...ran, output: yield* toJ(encA, ran.analysis) }
        : ran;
    })
  );

  const rootCmd = rootParent.pipe(
    Command.withHandler((cfg) =>
      E.gen(function* () {
        if (cfg.include.length + cfg.exclude.length > 0)
          return yield* fail("--include and --exclude need analyze");
        if (Option.isSome(cfg.lang)) return yield* fail("--lang needs analyze");
        const timeoutMs = parseTimeout(Option.getOrUndefined(cfg.timeout));
        if (typeof timeoutMs === "string")
          return yield* fail(`Invalid --timeout: ${timeoutMs}`);
        const badRoot = invalidSpecRoot(cfg.specRoot);
        if (badRoot !== undefined)
          return yield* fail(`Invalid --spec-root: ${badRoot}`);
        const badAxiom = invalidAllowAxiom(cfg.allowAxiom);
        if (badAxiom !== undefined) return yield* fail(badAxiom);
        const basePath =
          Option.getOrUndefined(cfg.base) ?? Option.getOrUndefined(cfg.baseArg);
        const headPath =
          Option.getOrUndefined(cfg.head) ?? Option.getOrUndefined(cfg.headArg);
        if (!basePath || !headPath) return yield* fail("Need --base --head");
        const lps = A.flatMap(cfg.leanPath, (v) =>
          A.filter(Str.split(p.delimiter)(v), Boolean)
        );
        const thms = A.flatMap(cfg.theorem, (v) =>
          A.filter(Str.split(",")(v), Boolean)
        );
        if (cfg.theorem.length > 0 && thms.length === 0)
          return yield* fail("Invalid --theorem");
        const req = {
          allowAxioms: cfg.allowAxiom,
          basePath,
          headPath,
          projectDir: Option.getOrUndefined(cfg.project),
          leanPaths: lps.length > 0 ? lps : undefined,
          specRoots: cfg.specRoot.length > 0 ? cfg.specRoot : undefined,
          prTitle: Option.getOrUndefined(cfg.prTitle),
          prBody: Option.getOrUndefined(cfg.prBody),
          timeoutMs,
        };
        if (cfg.immutability) {
          const t = thms.length > 0 ? thms : undefined;
          const r = yield* verifyStatementImmutability({
            ...req,
            theorems: t,
          });
          const output = cfg.json
            ? yield* toJ(encI, r)
            : fmtI(r) + formatApprovals(r);
          state.result = {
            immutReport: r,
            output,
            exitCode: cfg.gate && !r.immutable ? 2 : 0,
          };
          return;
        }
        const report = yield* diffLeanSpecs(req);
        const output = cfg.json
          ? yield* toJ(encW, report)
          : renderPrReport(report);
        state.result = {
          report,
          output,
          exitCode: cfg.gate && report.blocking ? 2 : 0,
        };
      })
    ),
    Command.withSubcommands([analyzeCmd, explainCmd])
  );

  yield* E.scoped(
    E.gen(function* () {
      const services = yield* Layer.build(NodeServices.layer);
      yield* Command.runWith(rootCmd, {
        version: "1.6.0",
        renderErrors: false,
      })(norm).pipe(
        E.provideService(CliOutput.Presenter, {
          present: (event) =>
            E.sync(() => {
              if (event._tag === "Help" && event.reason === "Requested")
                state.helpRequested = true;
              else if (event._tag === "Version")
                state.versionRequested = event.version;
            }),
        }),
        E.provide(services)
      );
    })
  ).pipe(
    E.mapError((e) => {
      if (S.is(WitnessError)(e)) return e;
      if (CliError.isCliError(e)) return fail(`Unknown: ${cliErrorText(e)}`);
      return fail(String(e));
    }),
    E.catch((error) => {
      if (error.axiomJson === undefined || !norm.includes("--json"))
        return E.fail(error);
      state.result = { output: error.axiomJson, exitCode: 1 };
      return E.void;
    })
  );

  if (state.versionRequested !== undefined)
    return { exitCode: 0, output: state.versionRequested };
  if (state.helpRequested) return { exitCode: 0, output: HELP };
  if (state.result === undefined) return yield* fail("Need --base --head");
  return state.result;
});
