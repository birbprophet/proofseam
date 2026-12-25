import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Con from "effect/Console";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import { describeMint, mintEvidence } from "./anti-theater.ts";
import * as Sh from "./cli-shared.ts";
import { formalWithProver } from "./formal-runner.ts";
import { outsideVerdict, scanProfile } from "./profile.ts";

const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });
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
      : (Sh.insideCwd({ cwd, file: path.resolve(cwd, explicit) }) ??
        Sh.insideCwd({ cwd: rawCwd, file: path.resolve(rawCwd, explicit) }));
  if (rel === undefined)
    return yield* cf(
      "config",
      `Config escapes --cwd: ${explicit ?? path.resolve(cwd, C.PROOFSEAM_CONFIG_FILE)}`
    );
  const file = path.resolve(cwd, rel);
  const ok = yield* Sh.regularFile({ cwd, rel });
  if (!ok && explicit === undefined) return undefined;
  if (!ok) return yield* cf("config", `Config not found: ${explicit ?? ""}`);
  const raw = yield* E.try({
    try: () => fs.readFileSync(file, "utf8"),
    catch: () => cf("io", `Config unreadable: ${file}`),
  });
  const dec = C.decodeProofseamConfig(raw);
  if (R.isFailure(dec))
    return yield* cf(
      "config",
      `Invalid config ${file}: ${dec.failure.message}`
    );
  return { file, config: dec.success } satisfies LoadedConfig;
});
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
const parseLibRoots = (
  lakefile: string
): R.Result<ReadonlyArray<string>, string> => {
  const p = W.parseToml(lakefile);
  if (R.isFailure(p)) return R.fail("is not valid TOML");
  const libs = p.success["lean_lib"] ?? [];
  if (!A.isArray(libs)) return R.fail("lean_lib is not an array of tables");
  if (libs.length === 0) return R.fail("declares no [[lean_lib]] name");
  return R.map(R.all(A.map(libs, declaredRoots)), (xs) =>
    A.dedupe(A.flatten(xs))
  );
};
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
const runFormal = (cwd: string, hasRoot: boolean) => {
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
};
const runWitness = (cwd: string, cfg: C.ProofseamConfig) => {
  const b = cfg.witness?.baseline;
  if (b !== undefined && path.posix.normalize(b) !== BASE)
    return E.succeed(
      out("witness", false, 1, `witness.baseline must be ${BASE}; got ${b}`)
    );
  const scope = [
    ...A.map(cfg.witness?.include ?? [], (glob) => `--include=${glob}`),
    ...A.map(cfg.witness?.exclude ?? [], (glob) => `--exclude=${glob}`),
  ];
  return runTier(
    "witness",
    1,
    W.runCli(["analyze", "--cwd", cwd, ...scope]),
    (v) => {
      const [note] =
        v.analysis === undefined ? [] : C.describeSourceScan(v.analysis);
      return {
        ...out("witness", v.exitCode === 0, v.exitCode, v.output, v.analysis),
        ...(note === undefined ? {} : { note }),
      };
    }
  );
};
type RealizeConfig = NonNullable<C.ProofseamConfig["realize"]>;
const repoDir = (p: string) =>
  T.replace(/(?<=.)\/+$/u, "")(path.posix.normalize(p));
const requestedCrateRoot = (raw: string): string | undefined => {
  const request = Sh.decJson(raw);
  const manifest =
    R.isSuccess(request) && Sh.isRec(request.success)
      ? request.success["crateManifest"]
      : undefined;
  return Sh.propS({ v: manifest, k: "crateRoot" }) ?? undefined;
};
const verifyArgs = E.fnUntraced(function* (
  cwd: string,
  crate: RealizeConfig["crates"][number]
) {
  const rel = path.normalize(crate.request ?? "");
  if (!(yield* Sh.regularFile({ cwd, rel })))
    return yield* cf("config", `Realize request not found: ${rel}`);
  const workspace = repoDir(crate.workspace ?? ".");
  const raw = yield* E.try({
    try: () => fs.readFileSync(path.join(cwd, rel), "utf8"),
    catch: () => cf("io", `Realize request unreadable: ${rel}`),
  });
  const root = requestedCrateRoot(raw);
  if (
    root === undefined ||
    repoDir(path.posix.join(workspace, root)) !== repoDir(crate.path)
  )
    return yield* cf(
      "config",
      `Realize request ${rel} does not name crate ${crate.path}`
    );
  return [
    "verify",
    workspace,
    "--request",
    rel,
    ...(crate.trimWorkspace === true ? ["--trim-workspace"] : []),
    ...(crate.excludeCfgTest === true ? ["--exclude-cfg-test"] : []),
  ];
});
const runRealize = (cwd: string, file: string, cfg: RealizeConfig) =>
  runTier(
    "realize",
    1,
    E.gen(function* () {
      const Rl = yield* E.promise(() => import("@proofseam/core/realize/cli"));
      const common = ["--cwd", cwd, "--config", file];
      const audit = yield* Rl.runCli(["audit", ...common]);
      if (cfg.check !== "verify") return [audit];
      const verified = yield* E.forEach(
        cfg.crates,
        (crate) =>
          E.flatMap(verifyArgs(cwd, crate), (args) =>
            Rl.runCli([...args, ...common])
          ),
        { concurrency: 1 }
      );
      return [audit, ...verified];
    }),
    (runs) => {
      const ok = A.every(
        runs,
        (v) => (v.audit ?? v.verify)?.ok === true && v.exitCode === 0
      );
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
    }
  );
interface LeanProject {
  readonly root: string;
  readonly modules: ReadonlyArray<string>;
}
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
  const requestFor = (m: string) => ({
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
  if (assayActive) {
    const config = { projectDir, workspaceDir: cwd };
    return runTier(
      "verifier",
      2,
      E.gen(function* () {
        const rootResults = yield* E.forEach(
          roots,
          (moduleName) =>
            E.gen(function* () {
              const req = requestFor(moduleName);
              const audit = yield* Sh.auditModuleStrict({
                config,
                request: req,
              });
              const targets = V.resolveAssayTargets({
                audit,
                moduleName,
                assayTargets,
                checkEmitters,
              });
              if (targets.length === 0) {
                return {
                  moduleName,
                  ok: true,
                  audit,
                  targets,
                  assayReports: [] as ReadonlyArray<V.AssayReport>,
                };
              }
              const choiceError = V.choiceTargetError({
                audit,
                moduleName,
                targets,
              });
              if (choiceError !== undefined) return yield* choiceError;
              const pinnedSpecHash: V.VerifyRequest["specHash"] = S.is(
                C.Sha256Digest
              )(audit.receipt.specHash)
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
              };
            }),
          { concurrency: 1 }
        );
        if (!checkEmitters) return rootResults;
        const imported = A.filter(
          A.dedupe(
            A.flatMap(rootResults, ({ audit }) =>
              A.map(audit.elaboratedDefs ?? [], (d) => d.moduleName)
            )
          ),
          (m) =>
            !A.contains(roots, m) &&
            A.some(
              rootResults,
              ({ audit }) =>
                V.selectModuleEmitterTargets({ audit, moduleName: m }).length >
                0
            )
        );
        const importedResults = yield* E.forEach(
          imported,
          (moduleName) =>
            E.map(
              Sh.verifyModuleWithAssay({
                config,
                request: requestFor(moduleName),
                checkEmitters: true,
                samples,
              }),
              ({ ok, audit, targets, assay }) => ({
                moduleName,
                ok,
                audit,
                targets,
                assayReports: assay?.reports ?? [],
              })
            ),
          { concurrency: 1 }
        );
        return [...rootResults, ...importedResults];
      }),
      (results) => {
        const allAssayReports = A.flatMap(results, (r) => r.assayReports);
        const ok =
          A.every(results, (r) => r.ok) && V.assayGatePassed(allAssayReports);
        const summary = A.join(
          A.map(results, (r) => {
            const status = r.ok ? "PASS" : "FAIL";
            return `${r.moduleName}: ${status} | ${String(r.audit.receipt.theoremCount)} theorems | Assay ${Sh.formatAssaySummary(r.assayReports)}`;
          }),
          "\n"
        );
        return out(
          "verifier",
          ok,
          ok ? 0 : 2,
          allAssayReports.length === 0
            ? `${summary}\nAssay: no eligible emitters discovered`
            : summary,
          A.map(results, (r) => ({
            moduleName: r.moduleName,
            ok: r.ok,
            receipt: r.audit.receipt,
            targets: r.targets,
            assay: r.assayReports,
          }))
        );
      }
    );
  }
  return runTier(
    "verifier",
    2,
    Sh.verifyModules({ config: { projectDir, workspaceDir: cwd }, requests }),
    (res) =>
      out(
        "verifier",
        true,
        0,
        A.join(
          A.map(
            res,
            (r) => `${r.moduleName}: ${r.theoremCount} theorems, ${r.specHash}`
          ),
          "\n"
        ),
        res
      )
  );
};

const lakefileOf = (root: string) => path.posix.join(root, "lakefile.toml");
const runVerifier = (
  cwd: string,
  cfg: C.ProofseamConfig | undefined,
  roots: ReadonlyArray<{ readonly root: string; readonly found: boolean }>,
  opts: Parameters<typeof runLeanRoot>[3]
) => {
  const missing = A.filter(roots, (r) => !r.found);
  if (missing.length > 0)
    return E.succeed(
      out(
        "verifier",
        false,
        1,
        `Missing Lean project: ${A.join(
          A.map(missing, (r) => lakefileOf(r.root)),
          ", "
        )}`
      )
    );
  const parsed = A.map(roots, ({ root }) =>
    R.mapBoth(
      parseLibRoots(
        fs.readFileSync(path.join(cwd, root, "lakefile.toml"), "utf8")
      ),
      {
        onFailure: (e) => `${lakefileOf(root)}: ${e}`,
        onSuccess: (modules): LeanProject => ({ root, modules }),
      }
    )
  );
  const malformed = A.getFailures(parsed);
  if (malformed.length > 0)
    return E.succeed(out("verifier", false, 1, A.join(malformed, "\n")));
  const projects = A.getSuccesses(parsed);
  const [only, ...more] = projects;
  if (only !== undefined && more.length === 0)
    return runLeanRoot(cwd, only, cfg, opts);
  return E.map(
    E.forEach(
      projects,
      (project) =>
        E.map(runLeanRoot(cwd, project, cfg, opts), (o) => ({
          ...o,
          root: project.root,
        })),
      { concurrency: 1 }
    ),
    (results) =>
      out(
        "verifier",
        A.every(results, (r) => r.ok),
        A.every(results, (r) => r.ok) ? 0 : 2,
        A.join(
          A.map(results, (r) => `[${r.root}]\n${r.summary}`),
          "\n"
        ),
        A.map(results, ({ root, ok, exitCode, report }) => ({
          root,
          ok,
          exitCode,
          report,
        }))
      )
  );
};

const mintBindings = (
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
  );

const withMints = (
  cwd: string,
  roots: ReadonlyArray<string>,
  bindings: ReadonlyArray<C.AntiTheaterBinding>,
  verified: Sh.TierOutcome
) =>
  bindings.length === 0 || !verified.ok
    ? E.succeed(verified)
    : E.map(
        E.result(mintBindings(cwd, roots, bindings)),
        (minted): Sh.TierOutcome =>
          R.isFailure(minted)
            ? {
                ...verified,
                ok: false,
                exitCode: 2,
                summary: `${verified.summary}\n${minted.failure.message}`,
              }
            : {
                ...verified,
                note: A.join(A.map(minted.success, describeMint), "; "),
                antiTheater: minted.success,
              }
      );

export interface TierProgressEvent {
  readonly tier: Sh.Tier;
  readonly status: "running" | "done";
  readonly outcome?: Sh.TierOutcome | undefined;
}
const CheckReport = S.Struct({
  ...Sh.CheckReport.fields,
  verdicts: S.optionalKey(S.Array(C.ObligationVerdict)),
});
type CheckReport = typeof CheckReport.Type;

const refused = (report: unknown): ReadonlyArray<C.ObligationVerdict> => {
  if (S.is(C.ObligationVerdict)(report))
    return C.gatePasses(report, true) ? [] : [report];
  if (A.isArray(report)) return A.flatMap(report, refused);
  if (Sh.isRec(report)) return A.flatMap(Rec.values(report), refused);
  return [];
};

export interface RunCheckInput {
  readonly strict?: boolean;
  readonly cwd: string;
  readonly config?: string | undefined;
  readonly checkEmitters?: boolean | undefined;
  readonly assayTargets?: ReadonlyArray<string> | undefined;
  readonly samples?: number | undefined;
  readonly onTier?: ((event: TierProgressEvent) => void) | undefined;
}
export const runCheck = E.fn("Proofseam.runCheck")(function* (
  input: RunCheckInput
): E.fn.Return<CheckReport, Sh.ProofseamCliError, Sh.CliServices> {
  const rawCwd = path.resolve(input.cwd);
  if (!Sh.isDir(rawCwd)) return yield* cf("io", `Not a directory: ${rawCwd}`);
  const cwd = fs.realpathSync(rawCwd);
  const loaded = yield* loadConfig(cwd, input.config, rawCwd);
  const cfg = loaded?.config;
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
  const plan: Record<Sh.Tier, boolean> = {
    formal: rootSpecs || formalSpecs,
    witness: cfg?.witness !== undefined,
    realize: cfg?.realize !== undefined,
    verifier: A.every(leanRoots, (r) => r.found) || cfg?.verifier !== undefined,
  };
  const assayRequested =
    input.checkEmitters === true ||
    (input.assayTargets?.length ?? 0) > 0 ||
    cfg?.verifier?.checkEmitters === true ||
    (cfg?.verifier?.assayTargets?.length ?? 0) > 0;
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
    E.gen(function* () {
      input.onTier?.({ tier, status: "running" });
      const result = yield* eff;
      const rejected = input.strict ? refused(result.report) : [];
      for (const verdict of rejected) verdicts.push(verdict);
      const t =
        input.strict &&
        result.ok &&
        (rejected.length > 0 ||
          /^\s*(?:.*?:\s+)?(?:UNDECIDED|OUTSIDE_PROFILE)\b/mu.test(
            result.summary
          ))
          ? { ...result, ok: false, exitCode: 2 }
          : result;
      input.onTier?.({ tier, status: "done", outcome: t });
      tiers.push(t);
    });
  if (plan.formal) yield* execTier("formal", runFormal(cwd, rootSpecs));
  if (plan.witness && cfg !== undefined)
    yield* execTier("witness", runWitness(cwd, cfg));
  if (loaded?.config.realize !== undefined)
    yield* execTier(
      "realize",
      runRealize(cwd, loaded.file, loaded.config.realize)
    );
  if (plan.verifier)
    yield* execTier(
      "verifier",
      runVerifier(cwd, cfg, leanRoots, {
        checkEmitters: input.checkEmitters,
        assayTargets: input.assayTargets,
        samples: input.samples,
      }).pipe(
        E.flatMap((verified) =>
          withMints(
            cwd,
            A.map(leanRoots, (r) => r.root),
            cfg?.verifier?.antiTheater ?? [],
            verified
          )
        )
      )
    );
  if (input.strict)
    for (const d of yield* scanProfile(cwd)) verdicts.push(outsideVerdict(d));
  if (tiers.length === 0 && verdicts.length === 0)
    verdicts.push({ kind: "undecided", reason: "missing-evidence" });
  return {
    ...(verdicts.length > 0 ? { verdicts } : {}),
    tool: "proofseam",
    command: "check",
    mode: cfg?.mode ?? "advisory",
    config: loaded === undefined ? null : path.relative(cwd, loaded.file),
    ok: A.every(tiers, (t) => t.ok) && A.every(verdicts, C.gatePasses(true)),
    ran: A.filter(Sh.TIERS, (t) => plan[t]),
    skipped: A.filter(Sh.TIERS, (t) => !plan[t]),
    tiers,
  };
});
export const encCheck = S.encodeEffect(S.fromJsonString(CheckReport));
const fmtList = (xs: ReadonlyArray<string>) =>
  xs.length === 0 ? "-" : A.join(xs, ", ");
export const renderCheck = (r: CheckReport) =>
  A.join(
    [
      `proofseam check: ${r.ok ? "PASS" : "FAIL"} (mode: ${r.mode}, config: ${r.config ?? "none"})`,
      ...A.map(r.verdicts ?? [], C.renderVerdict),
      ...A.map(r.tiers, (t) =>
        t.ok
          ? `  ${t.tier}: PASS${t.note === undefined ? "" : `\n    ${t.note}`}`
          : `  ${t.tier}: FAIL (exit ${t.exitCode})\n${A.join(
              A.map(
                A.filter(T.split("\n")(t.summary), (l) => l !== ""),
                (l) => `    ${l}`
              ),
              "\n"
            )}`
      ),
      `  ran: ${fmtList(r.ran)} | skipped: ${fmtList(r.skipped)}`,
    ],
    "\n"
  );
