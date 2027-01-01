import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Con from "effect/Console";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as O from "effect/Option";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import {
  AnalyzeReport,
  renderAnalyzeReport,
  runConfiguredMath,
} from "./analyze.ts";
import { mintEvidence } from "./anti-theater.ts";
import * as Sh from "./cli-shared.ts";
import { runCoverageSnapshot } from "./coverage.ts";
import { formalWithProver } from "./formal-runner.ts";
import {
  finishBaseline,
  StrictBaseline,
  type StrictZeroEnvironment,
  verifyAnalyzeResult,
  verifyWitnessResult,
} from "./strict-zero.ts";

const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });

export type RealizeConfig = NonNullable<C.ProofseamConfig["realize"]>;

export interface LeanProject {
  readonly root: string;
  readonly modules: ReadonlyArray<string>;
}

export interface TierProgressEvent {
  readonly tier: Sh.Tier;
  readonly status: "running" | "done";
  readonly outcome?: Sh.TierOutcome | undefined;
}

const NotRunDeclaration = S.Struct({
  source: S.String,
  names: S.Array(S.String),
  command: S.String,
});

export const CheckReport = S.Struct({
  ...Sh.CheckReport.fields,
  configDigest: S.optionalKey(S.NullOr(C.Sha256Digest)),
  configMode: S.optionalKey(S.NullOr(C.ProofseamMode)),
  formula: S.optionalKey(AnalyzeReport),
  coverage: S.optionalKey(W.CoverageReport),
  baseline: S.optionalKey(StrictBaseline),
  refusals: S.optionalKey(S.Array(S.String)),
  verdicts: S.optionalKey(S.Array(C.ObligationVerdict)),
  notRun: S.optionalKey(S.Array(NotRunDeclaration)),
});
export type CheckReport = typeof CheckReport.Type;

export interface RunCheckInput {
  readonly strict?: boolean;
  readonly strictZero?: boolean;
  readonly cwd: string;
  readonly config?: string | undefined;
  readonly checkEmitters?: boolean | undefined;
  readonly assayTargets?: ReadonlyArray<string> | undefined;
  readonly samples?: number | undefined;
  readonly auditTimeoutMs?: number | undefined;
  readonly onTier?: ((event: TierProgressEvent) => void) | undefined;
}

type AssayModuleEntry =
  | {
      readonly moduleName: string;
      readonly ok: boolean;
      readonly audit: V.LeanAuditReport;
      readonly targets: ReadonlyArray<string>;
      readonly assayReports: ReadonlyArray<V.AssayReport>;
      readonly errorMessage?: undefined;
    }
  | {
      readonly moduleName: string;
      readonly ok: false;
      readonly audit?: undefined;
      readonly targets: ReadonlyArray<string>;
      readonly assayReports: ReadonlyArray<V.AssayReport>;
      readonly errorMessage: string;
    };

export const repoDir = (p: string) =>
  T.replace(/(?<=.)\/+$/u, "")(path.posix.normalize(p));

export const requestedCrateRoot = (raw: string): string | undefined => {
  const request = Sh.decJson(raw);
  const manifest =
    R.isSuccess(request) && Sh.isRec(request.success)
      ? request.success["crateManifest"]
      : undefined;
  return Sh.propS({ v: manifest, k: "crateRoot" }) ?? undefined;
};

export const lakefileOf = (root: string) =>
  path.posix.join(root, "lakefile.toml");

const fmtList = (xs: ReadonlyArray<string>) =>
  xs.length === 0 ? "-" : A.join(xs, ", ");

const refused = (report: unknown): ReadonlyArray<C.ObligationVerdict> => {
  if (S.is(C.ObligationVerdict)(report))
    return C.gatePasses(report, true) ? [] : [report];
  if (A.isArray(report)) return A.flatMap(report, refused);
  if (Sh.isRec(report)) return A.flatMap(Rec.values(report), refused);
  return [];
};

const capCon = (lines: Array<string>): Con.Console => {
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

export const cliCheckLeanOps = {
  runFormal: (
    cwd: string,
    hasRoot: boolean,
    runTier: <X, Err, Env>(
      tier: Sh.Tier,
      failCode: number,
      eff: E.Effect<X, Err, Env>,
      ok: (v: X) => Sh.TierOutcome
    ) => E.Effect<Sh.TierOutcome, never, Env>,
    out: (
      tier: Sh.Tier,
      ok: boolean,
      exitCode: number,
      summary: string,
      report?: unknown
    ) => Sh.TierOutcome
  ) => {
    if (!hasRoot)
      return E.succeed(
        out(
          "formal",
          false,
          1,
          "formal/specs.json is not loaded by @milkenjoyer/formal; declare specs in the root specs.json or sibling *.spec.json manifests"
        )
      );
    const lines: Array<string> = [];
    return runTier(
      "formal",
      1,
      formalWithProver(cwd).pipe(
        E.scoped,
        E.provideService(Con.Console, capCon(lines))
      ),
      (c) => out("formal", c === 0, c, A.join(lines, "\n"))
    );
  },
  strictZeroWitnessRefusal: (
    analysis: unknown,
    mathReport: AnalyzeReport | undefined,
    note: string | undefined,
    out: (
      tier: Sh.Tier,
      ok: boolean,
      exitCode: number,
      summary: string,
      report?: unknown
    ) => Sh.TierOutcome
  ): Sh.TierOutcome | undefined => {
    const refusals = [
      ...verifyWitnessResult(analysis),
      ...(mathReport === undefined ? [] : verifyAnalyzeResult(mathReport)),
    ];
    if (refusals.length === 0) return undefined;
    const base = out("witness", false, 2, A.join(refusals, "\n"), analysis);
    return note === undefined ? base : { ...base, note };
  },
  runRealizeVerifyCrates: (input: {
    readonly cwd: string;
    readonly file: string;
    readonly crates: RealizeConfig["crates"];
    readonly runCli: (
      args: ReadonlyArray<string>
    ) => E.Effect<
      {
        readonly output: string;
        readonly exitCode: number;
        readonly audit?: { readonly ok: boolean } | undefined;
        readonly verify?: { readonly ok: boolean } | undefined;
      },
      unknown
    >;
    readonly verifyArgs: (
      cwd: string,
      crate: RealizeConfig["crates"][number]
    ) => E.Effect<ReadonlyArray<string>, Sh.ProofseamCliError>;
  }) =>
    E.forEach(
      input.crates,
      (crate) =>
        E.exit(
          E.flatMap(input.verifyArgs(input.cwd, crate), (args) =>
            input.runCli([...args, "--cwd", input.cwd, "--config", input.file])
          )
        ).pipe(
          E.map((ex) => {
            if (Exit.isSuccess(ex)) return ex.value;
            const msg = Sh.errorMessage(ex.cause);
            return {
              output: `verify: ${crate.path} error: ${msg}`,
              exitCode: 1 as const,
              audit: undefined,
              verify: { crate: crate.path, ok: false, error: msg },
            };
          })
        ),
      { concurrency: 1 }
    ),
  runAssayHoleGate: (input: {
    readonly config: {
      readonly projectDir: string;
      readonly workspaceDir: string;
      readonly timeoutMs: number | undefined;
    };
    readonly req: {
      readonly moduleName: string;
      readonly specHash: typeof Sh.UNPINNED;
      readonly sourcePath: string;
    };
    readonly moduleName: string;
    readonly audit: V.LeanAuditReport;
    readonly targets: ReadonlyArray<string>;
    readonly samples: number | undefined;
  }) =>
    E.gen(function* () {
      const { audit, config, moduleName, req, samples, targets } = input;
      const pinnedSpecHash: V.VerifyRequest["specHash"] = S.is(C.Sha256Digest)(
        audit.receipt.specHash
      )
        ? audit.receipt.specHash
        : Sh.UNPINNED;
      const assay = yield* V.runModuleDefinitionHoleGate({
        config,
        request: { ...req, specHash: pinnedSpecHash },
        targets,
        samples,
      });
      const ok =
        assay.specHash === audit.receipt.specHash &&
        V.assayGatePassed(assay.reports);
      return {
        moduleName,
        ok,
        audit,
        targets,
        assayReports: assay.reports,
      } satisfies AssayModuleEntry;
    }),
  parseLeanProjects: (
    cwd: string,
    roots: ReadonlyArray<{ readonly root: string; readonly found: boolean }>,
    parseLibRoots: (lakefile: string) => R.Result<ReadonlyArray<string>, string>
  ) =>
    A.map(roots, ({ root }) =>
      R.mapBoth(
        R.flatMap(
          R.try({
            try: () => Sh.readUtf8Strict(path.join(cwd, root, "lakefile.toml")),
            catch: Sh.causeMsg,
          }),
          parseLibRoots
        ),
        {
          onFailure: (e) => `${lakefileOf(root)}: ${e}`,
          onSuccess: (modules): LeanProject => ({ root, modules }),
        }
      )
    ),
  resolveCheckCwd: (rawCwd: string) =>
    E.gen(function* () {
      if (!Sh.isDir(rawCwd))
        return yield* cf("io", `Not a directory: ${rawCwd}`);
      return yield* E.try({
        try: () =>
          Sh.requireUnlinkedPath({ targetPath: rawCwd, kind: "directory" }),
        catch: (e) => cf("io", Sh.causeMsg(e)),
      });
    }),
  preRefusalReport: (
    cwd: string,
    pre: StrictZeroEnvironment
  ): CheckReport => ({
    tool: "proofseam",
    command: "check",
    ...pre.identity,
    mode: pre.loaded?.config.mode ?? "advisory",
    config: pre.file === undefined ? null : path.relative(cwd, pre.file),
    ok: false,
    ran: [],
    skipped: [...Sh.TIERS],
    tiers: [],
    baseline: pre.baseline,
    refusals: pre.refusals,
  }),
  execTier: (input: {
    readonly tier: Sh.Tier;
    readonly eff: E.Effect<Sh.TierOutcome, never, Sh.CliServices>;
    readonly strict: boolean | undefined;
    readonly onTier: ((event: TierProgressEvent) => void) | undefined;
    readonly tiers: Array<Sh.TierOutcome>;
    readonly verdicts: Array<C.ObligationVerdict>;
  }) =>
    E.gen(function* () {
      input.onTier?.({ tier: input.tier, status: "running" });
      const result = yield* input.eff;
      const rejected = input.strict ? refused(result.report) : [];
      for (const verdict of rejected) input.verdicts.push(verdict);
      const t =
        input.strict &&
        result.ok &&
        (rejected.length > 0 ||
          /^\s*(?:.*?:\s+)?(?:UNDECIDED|OUTSIDE_PROFILE)\b/mu.test(
            result.summary
          ))
          ? { ...result, ok: false, exitCode: 2 }
          : result;
      input.onTier?.({ tier: input.tier, status: "done", outcome: t });
      input.tiers.push(t);
    }),
  runFormulaAndCoverage: (input: {
    readonly cwd: string;
    readonly rawCwd: string;
    readonly pre: StrictZeroEnvironment | undefined;
    readonly cfg: C.ProofseamConfig | undefined;
  }) =>
    E.gen(function* () {
      const { cfg, cwd, pre, rawCwd } = input;
      const formula =
        pre !== undefined && cfg?.witness?.mathPaths !== undefined
          ? yield* runConfiguredMath({ cwd, snapshot: pre }).pipe(
              E.mapError((e) => cf("config", e.message))
            )
          : undefined;
      const coverage =
        pre?.coverage !== undefined && pre.file !== undefined
          ? yield* runCoverageSnapshot({
              root: cwd,
              rawCwd,
              opts: { cwd },
              config: pre.coverage,
              configPath: path.relative(cwd, pre.file),
            }).pipe(E.mapError((e) => cf("config", e.message)))
          : undefined;
      return { formula, coverage };
    }),
  mergeVerifierOutcomes: (
    base: Sh.TierOutcome,
    emitters: Sh.TierOutcome
  ): Sh.TierOutcome => ({
    ...base,
    ok: base.ok && emitters.ok,
    exitCode: Math.max(base.exitCode, emitters.exitCode),
    summary: A.join([base.summary, emitters.summary], "\n"),
    report: { standard: base.report, emitters: emitters.report },
  }),
  declaredCheckCount: (cfg: C.ProofseamConfig | undefined): number =>
    (cfg?.gates?.length ?? 0) +
    (cfg?.contractLocks?.length ?? 0) +
    (cfg?.traceChecks?.diffs?.length ?? 0) +
    (cfg?.traceChecks?.audits?.length ?? 0),
  renderCheckMid: (r: CheckReport): ReadonlyArray<string> => [
    ...(r.formula === undefined ? [] : [renderAnalyzeReport(r.formula)]),
    ...(r.coverage === undefined ? [] : [W.renderCoverageReport(r.coverage)]),
    ...(r.refusals ?? []),
    ...A.map(r.verdicts ?? [], C.renderVerdict),
  ],
  renderFailedTier: (t: Sh.TierOutcome): string =>
    `  ${t.tier}: FAIL (exit ${t.exitCode})\n${A.join(
      A.map(
        A.filter(T.split("\n")(t.summary), (l) => l !== ""),
        (l) => `    ${l}`
      ),
      "\n"
    )}`,
  isolateAssay: (
    moduleName: string,
    eff: E.Effect<
      AssayModuleEntry,
      V.VerifierError | Sh.ProofseamCliError,
      Sh.CliServices
    >
  ): E.Effect<AssayModuleEntry, never, Sh.CliServices> =>
    E.exit(eff).pipe(
      E.map((ex): AssayModuleEntry =>
        Exit.isSuccess(ex)
          ? ex.value
          : {
              moduleName,
              ok: false,
              targets: [],
              assayReports: [],
              errorMessage: Sh.errorMessage(ex.cause),
            }
      )
    ),
  runImportedAssay: (input: {
    readonly rootResults: ReadonlyArray<AssayModuleEntry>;
    readonly roots: ReadonlyArray<string>;
    readonly config: {
      readonly projectDir: string;
      readonly workspaceDir: string;
      readonly timeoutMs: number | undefined;
    };
    readonly requestFor: (m: string) => {
      readonly moduleName: string;
      readonly specHash: typeof Sh.UNPINNED;
      readonly sourcePath: string;
    };
    readonly samples: number | undefined;
  }): E.Effect<ReadonlyArray<AssayModuleEntry>, never, Sh.CliServices> => {
    const { config, requestFor, rootResults, roots, samples } = input;
    const okRoots = A.filter(
      rootResults,
      (
        r
      ): r is Extract<
        AssayModuleEntry,
        { readonly audit: V.LeanAuditReport }
      > => r.audit !== undefined
    );
    const imported = A.filter(
      A.dedupe(
        A.flatMap(okRoots, ({ audit }) =>
          A.map(audit.elaboratedDefs ?? [], (d) => d.moduleName)
        )
      ),
      (m) =>
        !A.contains(roots, m) &&
        A.some(
          okRoots,
          ({ audit }) =>
            V.selectModuleEmitterTargets({ audit, moduleName: m }).length > 0
        )
    );
    return E.forEach(
      imported,
      (moduleName) =>
        cliCheckLeanOps.isolateAssay(
          moduleName,
          E.map(
            Sh.verifyModuleWithAssay({
              config,
              request: requestFor(moduleName),
              checkEmitters: true,
              samples,
            }),
            ({ assay, audit, ok, targets }): AssayModuleEntry => ({
              moduleName,
              ok,
              audit,
              targets,
              assayReports: assay?.reports ?? [],
            })
          )
        ),
      { concurrency: 1 }
    );
  },
  formatAssaySummaryAndReport: (
    results: ReadonlyArray<AssayModuleEntry>,
    allAssayReports: ReadonlyArray<V.AssayReport>
  ) => {
    const hasError = A.some(results, (r) => r.errorMessage !== undefined);
    const summary = A.join(
      A.map(results, (r) => {
        if (r.audit === undefined)
          return `${r.moduleName}: FAIL | ${r.errorMessage}`;
        const status = r.ok ? "PASS" : "FAIL";
        return `${r.moduleName}: ${status} | ${String(r.audit.receipt.theoremCount)} theorems | Assay ${Sh.formatAssaySummary(r.assayReports)}`;
      }),
      "\n"
    );
    return {
      text:
        allAssayReports.length === 0 && !hasError
          ? `${summary}\nAssay: no eligible emitters discovered`
          : summary,
      report: A.map(results, (r) =>
        r.audit === undefined
          ? {
              moduleName: r.moduleName,
              ok: false,
              error: r.errorMessage,
              targets: r.targets,
              assay: r.assayReports,
            }
          : {
              moduleName: r.moduleName,
              ok: r.ok,
              receipt: r.audit.receipt,
              targets: r.targets,
              assay: r.assayReports,
            }
      ),
    };
  },
  formatIsolatedSummary: (
    res: ReadonlyArray<
      | {
          readonly ok: true;
          readonly moduleName: string;
          readonly receipt: {
            readonly theoremCount: number;
            readonly specHash: string;
          };
        }
      | {
          readonly ok: false;
          readonly moduleName: string;
          readonly errorMessage: string;
        }
    >
  ) =>
    A.join(
      A.map(res, (r) =>
        r.ok
          ? `${r.moduleName}: ${r.receipt.theoremCount} theorems, ${r.receipt.specHash}`
          : `${r.moduleName}: FAIL | ${r.errorMessage}`
      ),
      "\n"
    ),
  mintBindings: (
    cwd: string,
    roots: ReadonlyArray<string>,
    bindings: ReadonlyArray<C.AntiTheaterBinding>
  ) =>
    E.forEach(
      bindings,
      (binding) =>
        E.gen(function* () {
          const { moduleName } = binding;
          const source = `${T.replaceAll(".", "/")(moduleName)}.lean`;
          const owners = yield* E.filter(roots, (root) =>
            Sh.regularFile({ cwd, rel: path.join(root, source) })
          );
          const [owner] = owners;
          if (owner === undefined || owners.length !== 1)
            return yield* cf(
              "config",
              `${moduleName}: anti-theater binding matches ${String(owners.length)} Lean projects, expected 1`
            );
          return yield* mintEvidence({
            cwd,
            projectDir: path.join(cwd, owner),
            specHash: Sh.UNPINNED,
            binding,
          });
        }),
      { concurrency: 1 }
    ),
  resolveStrictBaseline: (
    cwd: string,
    tiers: ReadonlyArray<Sh.TierOutcome>,
    formulaExisted: boolean
  ) =>
    E.try({
      try: () => {
        const observed = finishBaseline({
          root: cwd,
          report: O.getOrUndefined(
            A.findFirst(tiers, (t) => t.tier === "witness")
          )?.report,
        });
        return formulaExisted ? { ...observed, existed: true } : observed;
      },
      catch: () => cf("io", "Unable to inspect baseline under --strict-zero"),
    }),
  renderCheckOutcomes: (r: CheckReport): ReadonlyArray<string> => [
    ...A.map(r.checks ?? [], (c) =>
      c.ok
        ? `  ${c.kind} (${c.id}): PASS`
        : `  ${c.kind} (${c.id}): FAIL (exit ${c.exitCode})\n${A.join(
            A.map(
              A.filter(T.split("\n")(c.summary), (l) => l !== ""),
              (l) => `    ${l}`
            ),
            "\n"
          )}`
    ),
    ...A.map(
      r.notRun ?? [],
      (n) =>
        `  not run (${n.source}): ${fmtList(n.names)} (run with ${n.command})`
    ),
    `  ran: ${fmtList(r.ran)} | skipped: ${fmtList(r.skipped)}`,
  ],
};
