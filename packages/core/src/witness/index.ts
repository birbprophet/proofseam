import { availableParallelism } from "node:os";
import * as p from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import * as A from "effect/Array";
import { Argument, CliError, CliOutput, Command, Flag } from "effect/cli";
import * as Clock from "effect/Clock";
import * as E from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Sem from "effect/Semaphore";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  ClauseVerdict,
  DeclFinding,
  type DiffLeanSpecsInput,
  DriftKind,
  err,
  escRe,
  isD,
  isDisallowedDepPath,
  lakeOf,
  leanJobs,
  leanReqs,
  leanThreadArgs,
  lk,
  MAX_TIMEOUT_MS,
  parseImports,
  parseToml,
  pK,
  type Raw,
  rd,
  scanDir,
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
import {
  type AmbPlan,
  buildPlan,
  findAmb,
  type FindAmbInput,
  gateFinding,
  runLean,
} from "./plan.ts";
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
import {
  type Ctx,
  ensureBin,
  lakeMeta,
  memGuardOnce,
  mkEnv,
  type Rt,
} from "./runtime.ts";
import { AnalyzeLang } from "./rust-std-analyze.ts";

const mentioned = (pr: string, f: DeclFinding) => {
  const has = (x: string) => {
    const q = escRe(Str.toLowerCase(x));
    return q !== "" && new RegExp(`(?<!\\w)${q}(?!\\w)`).test(pr);
  };
  const sp = Str.split(/_|(?<=[a-z])(?=[A-Z])/);
  for (const full of [f.name, f.renamedTo ?? "", ...f.unfoldedDeps]) {
    const lv = Str.split(".")(full).at(-1) ?? "";
    const ws = A.filter(sp(lv), (w) => w.length > 2);
    const hit = has(full) || (lv.length > 1 && has(lv));
    if (hit || (ws.length > 0 && A.every(ws, has))) return true;
  }
  const w = f.witness;
  return Boolean(w?.input === "()" && has(w.baseOutcome) && has(w.headOutcome));
};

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
  const ld = yield* sync(() => {
    const [bp, hp] = [i.basePath, i.headPath];
    const fb = lakeOf(i.headPath) ?? lakeOf(i.basePath);
    const root = i.projectDir ? p.resolve(i.projectDir) : fb;
    const lr = root !== undefined && lk(root) ? root : undefined;
    if (!i.baseSource && !i.headSource && isD(bp) && isD(hp)) {
      const bM = scanDir(bp);
      const hM = scanDir(hp);
      if (lr && pK(lr) !== pK(bp) && pK(lr) !== pK(hp)) scanDir(lr);
      return { bM, hM, multi: true, pM: new Map<string, string>(), lr };
    }
    const bS = i.baseSource ?? (bp ? rd(bp) : null);
    const hS = i.headSource ?? (hp ? rd(hp) : null);
    const mk = (x: string) => new Map([["_PSMod", x]]);
    return bS === null || hS === null
      ? null
      : {
          bM: mk(bS),
          hM: mk(hS),
          multi: false,
          pM: lr ? scanDir(lr) : new Map<string, string>(),
          lr,
        };
  });
  if (!ld) return yield* err("Provide base/head");
  if (
    A.every(
      [...ld.bM.values(), ...ld.hM.values()],
      (source) => Str.trim(source) === ""
    )
  )
    return yield* err("No Lean source to compare");
  const pl = yield* sync(() =>
    buildPlan({ b: ld.bM, h: ld.hM, p: ld.pM, e: hOnly, roots: i.specRoots })
  );
  const lr = ld.lr;
  const rt0 = yield* sync(() => mkEnv({ src: process.env, root: lr }));
  const res: typeof Raw.Type = yield* E.gen(function* () {
    const jobs = leanJobs({
      parallelism: availableParallelism(),
      vitest: rt0.vitest,
    });
    const [sem, mem] = [yield* Sem.make(jobs), yield* memGuardOnce];
    const rt: Rt = { ...rt0, sem, jobs, mem };
    const li = yield* sync(() =>
      lakeMeta({ lr, extra: i.leanPaths, tmp: rt.tmp })
    );
    const drv = yield* ensureBin(rt);
    const ctx: Ctx = [rt, drv, lr, i.timeoutMs, li];
    return yield* runLean({
      c: ctx,
      pl,
      o: hOnly,
      sr: i.specRoots,
      allowAxioms: i.allowAxioms,
    });
  }).pipe(
    E.catchTag("GateHit", (g) =>
      E.succeed({
        version: "",
        findings: [gateFinding(g)],
        baseTheorems: {},
        headTheorems: {},
      })
    )
  );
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

const encodeSources = S.encodeSync(S.fromJsonString(S.Json));
const byModule = Order.mapInput(
  Order.String,
  ([name]: [string, string]) => name
);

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

const hThm = (sig: string) =>
  C.sha256Digest(`proofseam:lean-thm-type/1\0${sig}`);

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
export const EffectTag = S.Literals([
  "pure",
  "floatArith",
  "unsafeCode",
  "ambientIO",
  "uninspected",
]);
export type EffectTag = typeof EffectTag.Type;
const isEffectTag = S.is(EffectTag);

export type ImportGraph =
  | ReadonlyMap<string, ReadonlyArray<string>>
  | ReadonlyArray<readonly [string, ReadonlyArray<string>]>;
export type EffectTags =
  | ReadonlyMap<string, EffectTag>
  | ReadonlyArray<readonly [string, EffectTag]>;

export interface SeamDepsInput {
  readonly graph: ImportGraph;
  readonly allowlist: ReadonlyArray<string>;
  readonly tags: EffectTags;
  readonly roots: ReadonlyArray<string>;
}

const tagLookup = (tags: EffectTags) => {
  const table = new Map<string, EffectTag>();
  for (const [m, t] of tags) {
    const norm: EffectTag = isEffectTag(t) ? t : "uninspected";
    const prev = table.get(m);
    if (prev === undefined) table.set(m, norm);
    else if (prev !== norm) table.set(m, "uninspected");
  }
  return (m: string): EffectTag => table.get(m) ?? "uninspected";
};

const explore = (graph: ImportGraph, roots: ReadonlyArray<string>) => {
  const adj = new Map<string, Array<string>>();
  for (const [m, deps] of graph) adj.set(m, [...(adj.get(m) ?? []), ...deps]);
  const parent = new Map<string, string | undefined>();
  const order: Array<string> = [];
  for (const r of roots)
    if (!parent.has(r)) {
      parent.set(r, undefined);
      order.push(r);
    }
  for (let i = 0; i < order.length; i += 1) {
    const a = order[i] ?? "";
    for (const m of adj.get(a) ?? [])
      if (!parent.has(m)) {
        parent.set(m, a);
        order.push(m);
      }
  }
  const pathTo = (m: string): ReadonlyArray<string> => {
    const chain: Array<string> = [];
    for (let x: string | undefined = m; x !== undefined; x = parent.get(x))
      chain.push(x);
    return chain.reverse();
  };
  return { order, pathTo };
};

export const evaluateSeamDependencies = (input: SeamDepsInput) => {
  const { order, pathTo } = explore(input.graph, input.roots);
  const allow = new Set(input.allowlist);
  const tagOf = tagLookup(input.tags);
  const violations = A.flatMap(order, (m) => {
    const tag = tagOf(m);
    return allow.has(m) || tag === "pure"
      ? []
      : [{ module: m, tag, path: pathTo(m) }];
  });
  return { passed: violations.length === 0, reachable: order, violations };
};

const HELP = `proofseam-witness BASE HEAD [--project DIR] [--lean-path PATH] [--spec-root PREFIX] [--allow-axiom NAME]... [--timeout MS] [--json] [--gate]
  [--pr-title TEXT] [--pr-body TEXT] or --immutability [--theorem NAME]
proofseam-witness analyze [--cwd DIR] [--lang ts|rust|auto] [--preview | --baseline init|update] [--include GLOB]... [--exclude GLOB]... [--json]
proofseam-witness explain CODE

--allow-axiom accepts new uses of one unchanged base axiom by exact full name (including literal guillemet names such as Own.«a b»). Duplicates, wildcards, and unused names are errors.
Use --base PATH and --head PATH in place of positional paths.
Exit 0 on success, 1 on error, 2 on a blocked gate or failed analysis.`;

const VALUE_FLAGS = new Set(
  Str.split(" ")(
    "--base --head --project --pr-title --pr-body --lean-path --allow-axiom --theorem --spec-root --baseline --cwd --timeout --include --exclude --lang"
  )
);
const BOOL_FLAGS = new Set(
  Str.split(" ")(
    "--json --gate --immutability --preview --baseline-init --baseline-update"
  )
);
const FREE_FLAGS = new Set(["--pr-title", "--pr-body"]);

const fail = (message: string) => WitnessError.make({ message });
const encW = S.encodeEffect(S.fromJsonString(WitnessReport));
const encI = S.encodeEffect(S.fromJsonString(StatementImmutabilityReport));
const encA = S.encodeEffect(S.fromJsonString(AnalysisReport));
const toJ = <X>(f: (x: X) => E.Effect<string, S.SchemaError>, r: X) =>
  f(r).pipe(E.mapError((e) => fail(String(e))));
const fmtI = (r: StatementImmutabilityReport) => {
  const hd = `### Proofseam Statement Immutability: \`${r.immutable ? "IMMUTABLE" : "VIOLATED"}\` (${r.immutable ? "PASS" : "BLOCK"})\nMode: \`${r.mode}\` | Toolchain: \`${r.toolchain}\` | Checked: \`${String(r.checkedCount)}\` | Elapsed: \`${String(r.durationMs)}ms\``;
  if (r.violations.length === 0)
    return `${hd}\n\nAll base theorem hashes match.`;
  const row = (v: TheoremHashEntry) =>
    `| \`${v.name}\` | \`${v.status}\` | \`${v.baseHash ?? "-"}\` | \`${v.headHash ?? "-"}\` |`;
  return `${hd}\n\n| Theorem | Status | Base Hash | Head Hash |\n| --- | --- | --- | --- |\n${A.join(A.map(r.violations, row), "\n")}`;
};

export interface CliResult {
  readonly output: string;
  readonly exitCode: number;
  readonly report?: WitnessReport | undefined;
  readonly immutReport?: StatementImmutabilityReport | undefined;
  readonly analysis?: AnalysisReport | undefined;
}

const parseTimeout = (raw?: string): number | string | undefined => {
  if (raw === undefined) return undefined;
  if (!/^[1-9]\d*$/.test(raw)) return raw;
  const n = Number(raw);
  return Number.isSafeInteger(n) && n > 0 && n <= MAX_TIMEOUT_MS ? n : raw;
};

const normalizeArgv = (
  av: ReadonlyArray<string>
): E.Effect<ReadonlyArray<string>, WitnessError> => {
  const out: Array<string> = [];
  for (let i = 0; i < av.length; i += 1) {
    const a = av[i] ?? "";
    if (a === "--") {
      out.push(...av.slice(i));
      break;
    }
    if (
      a !== "-h" &&
      a.length > 1 &&
      Str.startsWith("-")(a) &&
      !Str.startsWith("--")(a)
    )
      return E.fail(fail(`Unknown: ${a}`));
    if (Str.startsWith("--")(a)) {
      const eq = Str.indexOf("=")(a);
      if (eq._tag === "Some") {
        const k = Str.slice(0, eq.value)(a);
        const v = Str.slice(eq.value + 1)(a);
        if (!VALUE_FLAGS.has(k) || BOOL_FLAGS.has(k))
          return E.fail(fail(`Unknown: ${a}`));
        if (
          v === "" &&
          !FREE_FLAGS.has(k) &&
          k !== "--spec-root" &&
          k !== "--allow-axiom"
        )
          return E.fail(fail(`Unknown: ${a}`));
        out.push(a);
        continue;
      }
      if (VALUE_FLAGS.has(a)) {
        const nx = av[i + 1];
        if (nx === undefined) return E.fail(fail(`Unknown: ${a}`));
        const free = FREE_FLAGS.has(a);
        if (!free && Str.startsWith("--")(nx))
          return E.fail(fail(`Unknown: ${a}`));
        if (!free && a !== "--spec-root" && a !== "--allow-axiom" && nx === "")
          return E.fail(fail(`Unknown: ${a}`));
        if (free || (Str.startsWith("-")(nx) && !Str.startsWith("--")(nx))) {
          out.push(`${a}=${nx}`);
          i += 1;
          continue;
        }
        out.push(a, nx);
        i += 1;
        continue;
      }
      if (a !== "--help" && a !== "--version" && !BOOL_FLAGS.has(a))
        return E.fail(fail(`Unknown: ${a}`));
    }
    out.push(a);
  }
  return E.succeed(out);
};

const SHARED_FLAGS = {
  base: Flag.String("base").pipe(Flag.optional),
  head: Flag.String("head").pipe(Flag.optional),
  project: Flag.String("project").pipe(Flag.optional),
  prTitle: Flag.String("pr-title").pipe(Flag.optional),
  prBody: Flag.String("pr-body").pipe(Flag.optional),
  allowAxiom: Flag.String("allow-axiom").pipe(Flag.atLeast(0)),
  leanPath: Flag.String("lean-path").pipe(Flag.atLeast(0)),
  theorem: Flag.String("theorem").pipe(Flag.atLeast(0)),
  specRoot: Flag.String("spec-root").pipe(Flag.atLeast(0)),
  include: Flag.String("include").pipe(Flag.atLeast(0)),
  exclude: Flag.String("exclude").pipe(Flag.atLeast(0)),
  lang: Flag.String("lang").pipe(Flag.optional),
  baseline: Flag.String("baseline").pipe(Flag.optional),
  cwd: Flag.String("cwd").pipe(Flag.optional),
  timeout: Flag.String("timeout").pipe(Flag.optional),
  json: Flag.Boolean("json").pipe(Flag.withDefault(false)),
  gate: Flag.Boolean("gate").pipe(Flag.withDefault(false)),
  immutability: Flag.Boolean("immutability").pipe(Flag.withDefault(false)),
  preview: Flag.Boolean("preview").pipe(Flag.withDefault(false)),
  baselineInit: Flag.Boolean("baseline-init").pipe(Flag.withDefault(false)),
  baselineUpdate: Flag.Boolean("baseline-update").pipe(Flag.withDefault(false)),
} as const;

const cliErrorText = (e: CliError.CliError): string => {
  if (e._tag === "ShowHelp" && e.errors.length > 0)
    return e.errors[0]?.message ?? e.message;
  return e.message;
};

interface WitnessRunState {
  result?: CliResult;
  helpRequested: boolean;
  versionRequested?: string;
}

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
