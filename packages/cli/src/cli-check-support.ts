import * as fs from "node:fs";
import * as path from "node:path";

import type * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as T from "effect/String";

import type { AnalyzeReport } from "./analyze.ts";
import { describeMint } from "./anti-theater.ts";
import {
  type CheckReport,
  cliCheckLeanOps,
  lakefileOf,
  type LeanProject,
  repoDir,
} from "./cli-check-lean.ts";
import * as Sh from "./cli-shared.ts";
import type { StrictBaseline, StrictSnapshot } from "./strict-zero.ts";

type UnpinnedRequest = {
  readonly moduleName: string;
  readonly specHash: typeof Sh.UNPINNED;
  readonly sourcePath: string;
};

export const cliCheckSupportOps = {
  parseLibRoots: (
    lakefile: string,
    declaredRoots: (lib: unknown) => R.Result<ReadonlyArray<string>, string>
  ): R.Result<ReadonlyArray<string>, string> => {
    const p = W.parseToml(lakefile);
    if (R.isFailure(p)) return R.fail("is not valid TOML");
    const libs = p.success["lean_lib"] ?? [];
    if (!A.isArray(libs)) return R.fail("lean_lib is not an array of tables");
    if (libs.length === 0) return R.fail("declares no [[lean_lib]] name");
    return R.map(R.all(A.map(libs, declaredRoots)), (xs) =>
      A.dedupe(A.flatten(xs))
    );
  },
  realizeCommonArgs: (
    cwd: string,
    file: string,
    auditTimeoutMs: number | undefined
  ): ReadonlyArray<string> => [
    "--cwd",
    cwd,
    "--config",
    file,
    ...(auditTimeoutMs === undefined
      ? []
      : ["--audit-timeout-ms", String(auditTimeoutMs)]),
  ],
  formatRealizeOutcome: (
    runs: ReadonlyArray<{
      readonly output: string;
      readonly exitCode: number;
      readonly audit?: unknown;
      readonly verify?: unknown;
    }>,
    ok: boolean,
    out: (
      tier: Sh.Tier,
      ok: boolean,
      exitCode: number,
      summary: string,
      report?: unknown
    ) => Sh.TierOutcome
  ): Sh.TierOutcome => {
    const reports = A.map(runs, (v) => v.audit ?? v.verify);
    return out(
      "realize",
      ok,
      ok ? 0 : Math.max(1, ...A.map(runs, (v) => v.exitCode)),
      A.join(
        A.map(runs, (v) => v.output),
        "\n"
      ),
      reports.length === 1 ? reports[0] : reports
    );
  },
  prepareLeanRoot: (
    root: string,
    roots: ReadonlyArray<string>,
    cfg: C.ProofseamConfig | undefined,
    opts: {
      readonly checkEmitters?: boolean | undefined;
      readonly assayTargets?: ReadonlyArray<string> | undefined;
      readonly samples?: number | undefined;
    }
  ) => {
    const requestFor = (m: string): UnpinnedRequest => ({
      moduleName: m,
      specHash: Sh.UNPINNED,
      sourcePath: path.join(root, `${T.replaceAll(".", "/")(m)}.lean`),
    });
    const requests = A.map(roots, requestFor);
    const assayTargets = A.dedupe([
      ...(cfg?.verifier?.assayTargets ?? []),
      ...(opts.assayTargets ?? []),
    ]);
    const checkEmitters =
      opts.checkEmitters === true || cfg?.verifier?.checkEmitters === true;
    const assayActive = checkEmitters || assayTargets.length > 0;
    const samples = opts.samples ?? cfg?.verifier?.assaySamples;
    return {
      requestFor,
      requests,
      assayTargets,
      checkEmitters,
      assayActive,
      samples,
    };
  },
  verifierDepConfig: (
    cwd: string,
    cfg: C.ProofseamConfig | undefined
  ): V.LeanDependencyConfig => ({
    ...(cfg?.verifier?.leanPaths === undefined
      ? {}
      : {
          leanPaths: A.map(cfg.verifier.leanPaths, (p) => path.resolve(cwd, p)),
        }),
    ...(cfg?.verifier?.leanDeps === undefined
      ? {}
      : { leanDeps: cfg.verifier.leanDeps }),
    ...(cfg?.verifier?.maxTcbLoc === undefined
      ? {}
      : { maxTcbLoc: cfg.verifier.maxTcbLoc }),
  }),
  runIsolatedLeanRoot: (
    cwd: string,
    projectDir: string,
    requests: ReadonlyArray<{
      readonly moduleName: string;
      readonly specHash: typeof Sh.UNPINNED;
      readonly sourcePath: string;
    }>,
    depConfig: V.LeanDependencyConfig,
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
  ) =>
    runTier(
      "verifier",
      2,
      Sh.verifyModulesIsolated({
        config: { projectDir, workspaceDir: cwd, ...depConfig },
        requests,
      }),
      (res) => {
        const ok = res.length > 0 && A.every(res, (r) => r.ok);
        return out(
          "verifier",
          ok,
          ok ? 0 : 2,
          cliCheckLeanOps.formatIsolatedSummary(res),
          res
        );
      }
    ),
  missingRootsSummary: (
    missing: ReadonlyArray<{ readonly root: string }>
  ): string =>
    `Missing Lean project: ${A.join(
      A.map(missing, (r) => lakefileOf(r.root)),
      ", "
    )}`,
  formatMultiRootVerifier: (
    results: ReadonlyArray<Sh.TierOutcome & { readonly root: string }>
  ) => ({
    summary: A.join(
      A.map(results, (r) => `[${r.root}]\n${r.summary}`),
      "\n"
    ),
    report: A.map(results, ({ exitCode, ok, report, root }) => ({
      root,
      ok,
      exitCode,
      report,
    })),
  }),
  checkOutputStat: (
    st: fs.Stats,
    isLeaf: boolean,
    rel: string
  ): string | undefined => {
    if (isLeaf && !st.isFile())
      return `Output path is not a regular file: ${rel}`;
    if (!isLeaf && !st.isDirectory())
      return `Output path parent is not a directory: ${rel}`;
    return undefined;
  },
  discoverWorkspaceSpecs: (cwd: string, cfg: C.ProofseamConfig | undefined) =>
    E.gen(function* () {
      const rootSpecs = yield* Sh.regularFile({ cwd, rel: "specs.json" });
      const formalSpecs = yield* Sh.regularFile({
        cwd,
        rel: path.join("formal", "specs.json"),
      });
      const leanRoots = yield* E.forEach(
        A.dedupe(A.map(cfg?.verifier?.leanRoots ?? ["lean"], repoDir)),
        (root) =>
          E.map(
            Sh.regularFile({ cwd, rel: path.join(root, "lakefile.toml") }),
            (found) => ({ root, found })
          ),
        { concurrency: 1 }
      );
      return { rootSpecs, formalSpecs, leanRoots };
    }),
  isAssayRequested: (
    input: {
      readonly checkEmitters?: boolean | undefined;
      readonly assayTargets?: ReadonlyArray<string> | undefined;
    },
    cfg: C.ProofseamConfig | undefined
  ): boolean =>
    input.checkEmitters === true ||
    (input.assayTargets?.length ?? 0) > 0 ||
    cfg?.verifier?.checkEmitters === true ||
    (cfg?.verifier?.assayTargets?.length ?? 0) > 0,
  buildCheckReport: (input: {
    readonly pre: StrictSnapshot | undefined;
    readonly formula: { readonly report: AnalyzeReport } | undefined;
    readonly coverage: { readonly report: W.CoverageReport } | undefined;
    readonly baseline: StrictBaseline | undefined;
    readonly verdicts: ReadonlyArray<C.ObligationVerdict>;
    readonly checks: ReadonlyArray<Sh.DeclaredCheckOutcome>;
    readonly notRun:
      | ReadonlyArray<{
          readonly source: string;
          readonly names: ReadonlyArray<string>;
          readonly command: string;
        }>
      | undefined;
    readonly cfg: C.ProofseamConfig | undefined;
    readonly loadedFile: string | undefined;
    readonly cwd: string;
    readonly ok: boolean;
    readonly plan: Readonly<Record<Sh.Tier, boolean>>;
    readonly tiers: ReadonlyArray<Sh.TierOutcome>;
  }): CheckReport => ({
    ...input.pre?.identity,
    ...(input.formula === undefined ? {} : { formula: input.formula.report }),
    ...(input.coverage === undefined
      ? {}
      : { coverage: input.coverage.report }),
    ...(input.baseline === undefined ? {} : { baseline: input.baseline }),
    ...(input.baseline?.existed === true
      ? { refusals: ["Remove baseline entry under --strict-zero"] }
      : {}),
    ...(input.verdicts.length > 0 ? { verdicts: input.verdicts } : {}),
    ...(input.checks.length > 0 ? { checks: input.checks } : {}),
    ...(input.notRun === undefined ? {} : { notRun: input.notRun }),
    tool: "proofseam",
    command: "check",
    mode: input.cfg?.mode ?? "advisory",
    config:
      input.loadedFile === undefined
        ? null
        : path.relative(input.cwd, input.loadedFile),
    ok: input.ok,
    ran: A.filter(Sh.TIERS, (t) => input.plan[t]),
    skipped: A.filter(Sh.TIERS, (t) => !input.plan[t]),
    tiers: input.tiers,
  }),
  auditAndResolveTargets: (input: {
    readonly config: V.Lean4VerifierConfig;
    readonly req: {
      readonly moduleName: string;
      readonly specHash: typeof Sh.UNPINNED;
      readonly sourcePath: string;
    };
    readonly moduleName: string;
    readonly assayTargets: ReadonlyArray<string>;
    readonly checkEmitters: boolean;
  }) =>
    E.gen(function* () {
      const audit = yield* Sh.auditModuleStrict({
        config: input.config,
        request: input.req,
      });
      const targets = V.resolveAssayTargets({
        audit,
        moduleName: input.moduleName,
        assayTargets: input.assayTargets,
        checkEmitters: input.checkEmitters,
      });
      return { audit, targets };
    }),
  runMultiRootProjects: (
    projects: ReadonlyArray<LeanProject>,
    runOne: (
      project: LeanProject
    ) => E.Effect<Sh.TierOutcome, never, Sh.CliServices>
  ) =>
    E.forEach(
      projects,
      (project) =>
        E.map(runOne(project), (o) => ({ ...o, root: project.root })),
      { concurrency: 1 }
    ),
  readRealizeRequest: E.fnUntraced(function* (
    cwd: string,
    crate: NonNullable<C.ProofseamConfig["realize"]>["crates"][number]
  ) {
    const rel = path.normalize(crate.request ?? "");
    if (!(yield* Sh.regularFile({ cwd, rel })))
      return yield* Sh.fail({
        code: "config",
        message: `Realize request not found: ${rel}`,
      });
    const workspace = repoDir(crate.workspace ?? ".");
    const raw = yield* E.try({
      try: () => Sh.readUtf8Strict(path.join(cwd, rel)),
      catch: () =>
        Sh.fail({ code: "io", message: `Realize request unreadable: ${rel}` }),
    });
    return { rel, workspace, raw };
  }),
  formatVerifyArgs: (
    workspace: string,
    rel: string,
    crate: NonNullable<C.ProofseamConfig["realize"]>["crates"][number]
  ): ReadonlyArray<string> => [
    "verify",
    workspace,
    "--request",
    rel,
    ...(crate.trimWorkspace === true ? ["--trim-workspace"] : []),
    ...(crate.excludeCfgTest === true ? ["--exclude-cfg-test"] : []),
  ],
  makeNotRun: (declaredTraceDiffs: ReadonlyArray<string>) => [
    {
      source: "proofseam.toml",
      names: declaredTraceDiffs,
      command: "proofseam trace-diff --config proofseam.toml",
    },
  ],
  makeArchSeamsNotRun: (declaredArchSeams: ReadonlyArray<string>) => [
    {
      source: "proofseam.toml",
      names: declaredArchSeams,
      command:
        "proofseam gate arch-seams --input proofseam.toml --cwd . --json",
    },
  ],
  withStepLimit: <X, Err, Env>(
    eff: E.Effect<X, Err, Env>,
    ms: number | undefined
  ) => (ms === undefined ? eff : E.provideService(eff, Sh.VerifyStepLimit, ms)),
  checkUnlinkedEntrypoint: (abs: string, entry: string) => {
    const inspected = Sh.inspectUnlinkedPath({
      targetPath: abs,
      kind: "file",
      label: `Trace audit entrypoint ${entry}`,
    });
    return R.isFailure(inspected)
      ? E.fail(Sh.fail({ code: "config", message: inspected.failure }))
      : E.void;
  },
  applyMints: (
    verified: Sh.TierOutcome,
    minted: ReadonlyArray<Parameters<typeof describeMint>[0]>
  ): Sh.TierOutcome => ({
    ...verified,
    note: A.join(A.map(minted, describeMint), "; "),
    antiTheater: minted,
  }),
  renderCheckHeader: (r: CheckReport): string =>
    `proofseam check: ${r.ok ? "PASS" : "FAIL"} (mode: ${r.mode}, config: ${r.config ?? "none"})`,
};
