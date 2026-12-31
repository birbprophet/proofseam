import * as fs from "node:fs";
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
  runConfiguredMath,
  renderAnalyzeReport,
  runAnalyzeReport,
} from "./analyze.ts";
import { describeMint, mintEvidence } from "./anti-theater.ts";
import * as B from "./boundary-gate.ts";
import * as Sh from "./cli-shared.ts";
import { readConfig, readDeclaredTraceDiffNames } from "./config.ts";
import { evaluateSeamManifestOnDisk } from "./contract-gates.ts";
import { runCoverageSnapshot } from "./coverage.ts";
import { formalWithProver } from "./formal-runner.ts";
import * as Lk from "./lock-command.ts";
import { outsideVerdict, scanProfile } from "./profile.ts";
import {
  inspectStrictZeroEnvironment,
  describeConfig,
  StrictBaseline,
  finishBaseline,
  verifyWitnessResult,
  verifyAnalyzeResult,
} from "./strict-zero.ts";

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
      {
        concurrency: 1,
      }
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
        const refusals = [
          ...verifyWitnessResult(v.analysis),
          ...(math === undefined ? [] : verifyAnalyzeResult(math.report)),
        ];
        if (refusals.length > 0) {
          const base = out(
            "witness",
            false,
            2,
            A.join(refusals, "\n"),
            v.analysis
          );
          return note === undefined ? base : { ...base, note };
        }
      }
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
    try: () => Sh.readUtf8Strict(path.join(cwd, rel)),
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
      const common = [
        "--cwd",
        cwd,
        "--config",
        file,
        ...(auditTimeoutMs === undefined
          ? []
          : ["--audit-timeout-ms", String(auditTimeoutMs)]),
      ];
      const audit = yield* Rl.runCli(["audit", ...common]);
      if (cfg.check !== "verify") return [audit];
      const verified = yield* E.forEach(
        cfg.crates,
        (crate) =>
          E.exit(
            E.flatMap(verifyArgs(cwd, crate), (args) =>
              Rl.runCli([...args, "--cwd", cwd, "--config", file])
            )
          ).pipe(
            E.map((ex) => {
              if (Exit.isSuccess(ex)) return ex.value;
              const msg = Sh.errorMessage(ex.cause);
              return {
                output: `verify: ${crate.path} error: ${msg}`,
                exitCode: 1 as const,
                audit: undefined,
                verify: {
                  crate: crate.path,
                  ok: false,
                  error: msg,
                },
              };
            })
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
    return runTier(
      "verifier",
      2,
      E.gen(function* () {
        const timeoutMs = yield* Sh.VerifyStepLimit;
        const config = { projectDir, workspaceDir: cwd, timeoutMs };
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
        const isolateAssay = (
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
          );
        const rootResults = yield* E.forEach(
          roots,
          (moduleName) =>
            isolateAssay(
              moduleName,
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
              })
            ),
          { concurrency: 1 }
        );
        if (!checkEmitters) return rootResults;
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
                V.selectModuleEmitterTargets({ audit, moduleName: m }).length >
                0
            )
        );
        const importedResults = yield* E.forEach(
          imported,
          (moduleName) =>
            isolateAssay(
              moduleName,
              E.map(
                Sh.verifyModuleWithAssay({
                  config,
                  request: requestFor(moduleName),
                  checkEmitters: true,
                  samples,
                }),
                ({ ok, audit, targets, assay }): AssayModuleEntry => ({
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
        return [...rootResults, ...importedResults];
      }),
      (results) => {
        const allAssayReports = A.flatMap(results, (r) => r.assayReports);
        const hasError = A.some(results, (r) => r.errorMessage !== undefined);
        const ok =
          A.every(results, (r) => r.ok) && V.assayGatePassed(allAssayReports);
        const summary = A.join(
          A.map(results, (r) => {
            if (r.audit === undefined)
              return `${r.moduleName}: FAIL | ${r.errorMessage}`;
            const status = r.ok ? "PASS" : "FAIL";
            return `${r.moduleName}: ${status} | ${String(r.audit.receipt.theoremCount)} theorems | Assay ${Sh.formatAssaySummary(r.assayReports)}`;
          }),
          "\n"
        );
        return out(
          "verifier",
          ok,
          ok ? 0 : 2,
          allAssayReports.length === 0 && !hasError
            ? `${summary}\nAssay: no eligible emitters discovered`
            : summary,
          A.map(results, (r) =>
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
          )
        );
      }
    );
  }
  return runTier(
    "verifier",
    2,
    Sh.verifyModulesIsolated({
      config: { projectDir, workspaceDir: cwd },
      requests,
    }),
    (res) => {
      const ok = res.length > 0 && A.every(res, (r) => r.ok);
      return out(
        "verifier",
        ok,
        ok ? 0 : 2,
        A.join(
          A.map(res, (r) =>
            r.ok
              ? `${r.moduleName}: ${r.receipt.theoremCount} theorems, ${r.receipt.specHash}`
              : `${r.moduleName}: FAIL | ${r.errorMessage}`
          ),
          "\n"
        ),
        res
      );
    }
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

const checkOut = (
  kind: Sh.DeclaredCheckKind,
  id: string,
  ok: boolean,
  exitCode: number,
  summary: string,
  report?: unknown
): Sh.DeclaredCheckOutcome => ({
  kind,
  id,
  ok,
  exitCode,
  summary,
  ...(report === undefined ? {} : { report }),
});
const isolateDeclaredCheck = <Err, Env>(
  kind: Sh.DeclaredCheckKind,
  id: string,
  eff: E.Effect<Sh.DeclaredCheckOutcome, Err, Env>
): E.Effect<Sh.DeclaredCheckOutcome, never, Env> =>
  E.map(E.exit(eff), (ex) =>
    Exit.isFailure(ex)
      ? checkOut(kind, id, false, 1, Sh.errorMessage(ex.cause))
      : ex.value
  );
const requireConfinedFile = E.fnUntraced(function* (
  cwd: string,
  rel: string,
  label: string
) {
  const abs = path.resolve(cwd, rel);
  if (Sh.insideCwd({ cwd, file: abs }) === undefined)
    return yield* cf("config", `${label} escapes repo root: ${rel}`);
  const ok = yield* Sh.regularFile({ cwd, rel });
  if (!ok) return yield* cf("config", `${label} not found: ${rel}`);
  return abs;
});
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
    const isLeaf = i === parts.length - 1;
    if (isLeaf && !st.isFile())
      return E.fail(cf("config", `Output path is not a regular file: ${rel}`));
    if (!isLeaf && !st.isDirectory())
      return E.fail(
        cf("config", `Output path parent is not a directory: ${rel}`)
      );
  }
  return E.succeed(abs);
};
const runBoundaryGateCheck = (cwd: string, rel: string) =>
  isolateDeclaredCheck(
    "gate:boundary",
    rel,
    E.gen(function* () {
      const file = yield* requireConfinedFile(cwd, rel, "Boundary gate input");
      const raw = yield* E.try({
        try: () => Sh.readUtf8Strict(file),
        catch: () => cf("io", `Boundary gate input unreadable: ${rel}`),
      });
      const parsed = C.parseStrictJson(raw);
      if (R.isFailure(parsed))
        return checkOut("gate:boundary", rel, false, 1, parsed.failure.message);
      const decoded = S.decodeUnknownResult(B.BoundaryGateInput)(
        parsed.success,
        Sh.STRICT
      );
      if (R.isFailure(decoded))
        return checkOut(
          "gate:boundary",
          rel,
          false,
          1,
          decoded.failure.message
        );
      const targetCwd = path.resolve(cwd, decoded.success.cwd);
      if (
        targetCwd !== cwd &&
        Sh.insideCwd({ cwd, file: targetCwd }) === undefined
      )
        return checkOut(
          "gate:boundary",
          rel,
          false,
          1,
          `Boundary gate cwd escapes repo root: ${decoded.success.cwd}`
        );
      const verifiedCwd = Sh.verifyUnlinkedPath({
        targetPath: targetCwd,
        kind: "directory",
        label: "Boundary gate cwd",
      });
      if (R.isFailure(verifiedCwd))
        return checkOut("gate:boundary", rel, false, 1, verifiedCwd.failure);
      const verdict = B.evaluateBoundaryGate({
        ...decoded.success,
        cwd: verifiedCwd.success,
      });
      if (R.isFailure(verdict))
        return checkOut("gate:boundary", rel, false, 1, verdict.failure);
      const summary = verdict.success.accepted
        ? `boundary ok (${String(verdict.success.reachable.length)} reachable)`
        : A.join(
            A.map(verdict.success.refusals, (r) => `[${r.check}] ${r.reason}`),
            "; "
          );
      return checkOut(
        "gate:boundary",
        rel,
        verdict.success.accepted,
        verdict.success.accepted ? 0 : 2,
        summary,
        verdict.success
      );
    })
  );
const runSeamManifestGateCheck = (
  cwd: string,
  gate: Extract<C.ConfiguredGate, { readonly kind: "seam-manifest" }>
) =>
  isolateDeclaredCheck(
    "gate:seam-manifest",
    gate.manifest,
    E.gen(function* () {
      const file = yield* requireConfinedFile(
        cwd,
        gate.manifest,
        "Seam manifest input"
      );
      const baseManifestPath =
        gate.baseManifest === undefined
          ? undefined
          : yield* requireConfinedFile(
              cwd,
              gate.baseManifest,
              "Seam base manifest"
            );
      const raw = yield* E.try({
        try: () => Sh.readUtf8Strict(file),
        catch: () =>
          cf("io", `Seam manifest input unreadable: ${gate.manifest}`),
      });
      const verdict = evaluateSeamManifestOnDisk({
        cwd,
        raw,
        baseManifestPath,
      });
      const summary = verdict.accepted
        ? "seam-manifest ok"
        : A.join(
            A.map(verdict.violations, (v) => `[${v.code}] ${v.message}`),
            "; "
          );
      return checkOut(
        "gate:seam-manifest",
        gate.manifest,
        verdict.accepted,
        verdict.accepted ? 0 : 2,
        summary,
        verdict
      );
    })
  );
const runContractLockCheck = (cwd: string, lock: C.ContractLockCheckConfig) =>
  isolateDeclaredCheck(
    "contract-lock",
    lock.manifest,
    E.gen(function* () {
      const manifestFile = yield* requireConfinedFile(
        cwd,
        lock.manifest,
        "Contract lock manifest"
      );
      const baseManifestFile =
        lock.baseManifest === undefined
          ? undefined
          : yield* requireConfinedFile(
              cwd,
              lock.baseManifest,
              "Contract lock base manifest"
            );
      const observedFile =
        lock.observed === undefined
          ? undefined
          : yield* requireConfinedFile(
              cwd,
              lock.observed,
              "Contract lock observed invariants"
            );
      const result = yield* Lk.executeLock({
        workflows: [],
        check: true,
        update: false,
        manifest: O.some(manifestFile),
        baseManifest: O.fromNullishOr(baseManifestFile),
        observed: O.fromNullishOr(observedFile),
        cwd: O.some(cwd),
        script: [],
        governance: [],
        replace: [],
        allowContinueOnError: false,
        json: true,
      });
      const parsed = Sh.decJson(result.output);
      const report = R.isSuccess(parsed) ? parsed.success : undefined;
      return checkOut(
        "contract-lock",
        lock.manifest,
        result.exitCode === 0,
        result.exitCode,
        result.output,
        report
      );
    })
  );
const rejectLeadingDash = (value: string, label: string) =>
  T.startsWith("-")(value)
    ? E.fail(cf("config", `${label} must not start with '-': ${value}`))
    : E.void;
const traceDiffArgs = E.fnUntraced(function* (
  cwd: string,
  diff: C.TraceDiffCheckConfig,
  auditTimeoutMs: number | undefined
) {
  yield* rejectLeadingDash(diff.seam, "Trace diff seam");
  const inputPaths: ReadonlyArray<readonly [string | undefined, string]> = [
    [diff.refTrace, "Reference trace"],
    [diff.portTrace, "Port trace"],
    [diff.refEntry, "Reference entrypoint"],
    [diff.portEntry, "Port entrypoint"],
    [diff.negativeControlTrace, "Negative control trace"],
    [diff.negativeControlEntry, "Negative control entrypoint"],
  ];
  for (const [rel, label] of inputPaths) {
    if (rel !== undefined) {
      yield* rejectLeadingDash(rel, label);
      yield* requireConfinedFile(cwd, rel, label);
    }
  }
  if (diff.outReceipt !== undefined) {
    yield* rejectLeadingDash(diff.outReceipt, "Output receipt");
    yield* verifyOutputPath(cwd, diff.outReceipt);
  }
  if (diff.outVector !== undefined) {
    yield* rejectLeadingDash(diff.outVector, "Output vector");
    yield* verifyOutputPath(cwd, diff.outVector);
  }
  if (diff.refCmd !== undefined)
    yield* rejectLeadingDash(diff.refCmd, "Reference command");
  if (diff.portCmd !== undefined)
    yield* rejectLeadingDash(diff.portCmd, "Port command");
  if (diff.negativeControlCmd !== undefined)
    yield* rejectLeadingDash(
      diff.negativeControlCmd,
      "Negative control command"
    );
  const timeoutMs = auditTimeoutMs ?? diff.auditTimeoutMs;
  const fieldTol =
    diff.fieldTolerance === undefined
      ? undefined
      : A.join(
          A.map(Rec.toEntries(diff.fieldTolerance), ([k, v]) => `${k}=${v}`),
          ","
        );
  return [
    "trace-diff",
    `--cwd=${cwd}`,
    `--seam=${diff.seam}`,
    ...(diff.refTrace === undefined ? [] : [`--ref-trace=${diff.refTrace}`]),
    ...(diff.refCmd === undefined ? [] : [`--ref-cmd=${diff.refCmd}`]),
    ...(diff.portTrace === undefined ? [] : [`--port-trace=${diff.portTrace}`]),
    ...(diff.portCmd === undefined ? [] : [`--port-cmd=${diff.portCmd}`]),
    ...(diff.refEntry === undefined ? [] : [`--ref-entry=${diff.refEntry}`]),
    ...(diff.portEntry === undefined ? [] : [`--port-entry=${diff.portEntry}`]),
    ...(diff.negativeControlTrace === undefined
      ? []
      : [`--negative-control-trace=${diff.negativeControlTrace}`]),
    ...(diff.negativeControlCmd === undefined
      ? []
      : [`--negative-control-cmd=${diff.negativeControlCmd}`]),
    ...(diff.negativeControlEntry === undefined
      ? []
      : [`--negative-control-entry=${diff.negativeControlEntry}`]),
    ...(diff.tolerance === undefined ? [] : [`--tolerance=${diff.tolerance}`]),
    ...(diff.float32 === true ? ["--float32"] : []),
    ...(fieldTol === undefined ? [] : [`--field-tolerance=${fieldTol}`]),
    ...(diff.minTicks === undefined
      ? []
      : [`--min-ticks=${String(diff.minTicks)}`]),
    ...(diff.maxTicks === undefined
      ? []
      : [`--max-ticks=${String(diff.maxTicks)}`]),
    ...(diff.seed === undefined ? [] : [`--seed=${String(diff.seed)}`]),
    ...(diff.timeoutMs === undefined
      ? []
      : [`--timeout-ms=${String(diff.timeoutMs)}`]),
    ...(timeoutMs === undefined
      ? []
      : [`--audit-timeout-ms=${String(timeoutMs)}`]),
    ...(diff.requireStateRevisit === true ? ["--require-state-revisit"] : []),
    ...(diff.outReceipt === undefined
      ? []
      : [`--out-receipt=${diff.outReceipt}`]),
    ...(diff.outVector === undefined ? [] : [`--out-vector=${diff.outVector}`]),
  ];
});
const runTraceDiffCheck = (
  cwd: string,
  diff: C.TraceDiffCheckConfig,
  auditTimeoutMs: number | undefined
) =>
  isolateDeclaredCheck(
    "trace-diff",
    diff.seam,
    E.gen(function* () {
      const args = yield* traceDiffArgs(cwd, diff, auditTimeoutMs);
      const Rl = yield* E.promise(() => import("@proofseam/core/realize/cli"));
      const res = yield* Rl.runCli(args);
      if (res.exitCode !== 0)
        return checkOut(
          "trace-diff",
          diff.seam,
          false,
          res.exitCode,
          res.output,
          res.traceDiff
        );
      if (res.traceDiff === undefined)
        return checkOut(
          "trace-diff",
          diff.seam,
          false,
          1,
          "trace-diff produced no verdict"
        );
      if (res.traceDiff.verdict !== "equivalent")
        return checkOut(
          "trace-diff",
          diff.seam,
          false,
          1,
          res.output === ""
            ? `trace-diff verdict was ${res.traceDiff.verdict}`
            : res.output,
          res.traceDiff
        );
      return checkOut(
        "trace-diff",
        diff.seam,
        true,
        0,
        res.output,
        res.traceDiff
      );
    })
  );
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
        const inspected = Sh.inspectUnlinkedPath({
          targetPath: abs,
          kind: "file",
          label: `Trace audit entrypoint ${entry}`,
        });
        if (R.isFailure(inspected))
          return yield* cf("config", inspected.failure);
      }
    }
  });
const runTraceAuditCheck = (
  cwd: string,
  audit: C.TraceAuditCheckConfig,
  auditTimeoutMs: number | undefined
) =>
  isolateDeclaredCheck(
    "trace-audit",
    audit.manifest,
    E.gen(function* () {
      yield* rejectLeadingDash(audit.manifest, "Trace audit manifest");
      const manifestFile = yield* requireConfinedFile(
        cwd,
        audit.manifest,
        "Trace audit manifest"
      );
      const raw = yield* E.try({
        try: () => Sh.readUtf8Strict(manifestFile),
        catch: () =>
          cf("io", `Trace audit manifest unreadable: ${audit.manifest}`),
      });
      yield* checkTraceAuditEntrypoints(cwd, raw);
      const receipts = audit.receipts ?? [];
      for (const receipt of receipts) {
        yield* rejectLeadingDash(receipt, "Trace audit receipt");
        const abs = path.resolve(cwd, receipt);
        if (Sh.insideCwd({ cwd, file: abs }) === undefined)
          return yield* cf(
            "config",
            `Trace audit receipt escapes repo root: ${receipt}`
          );
        const inspected = Sh.inspectUnlinkedPath({
          targetPath: abs,
          kind: "file",
          label: `Trace audit receipt ${receipt}`,
        });
        if (R.isFailure(inspected))
          return yield* cf("config", inspected.failure);
      }
      const timeoutMs = auditTimeoutMs ?? audit.auditTimeoutMs;
      const Rl = yield* E.promise(() => import("@proofseam/core/realize/cli"));
      const res = yield* Rl.runCli([
        "trace-audit",
        `--cwd=${cwd}`,
        `--manifest=${audit.manifest}`,
        ...(timeoutMs === undefined
          ? []
          : [`--audit-timeout-ms=${String(timeoutMs)}`]),
        ...(receipts.length === 0 ? [] : ["--", ...receipts]),
      ]);
      if (res.exitCode !== 0)
        return checkOut(
          "trace-audit",
          audit.manifest,
          false,
          res.exitCode,
          res.output,
          res.traceAudit
        );
      if (res.traceAudit === undefined)
        return checkOut(
          "trace-audit",
          audit.manifest,
          false,
          1,
          "trace-audit produced no verdict"
        );
      if (!res.traceAudit.ok)
        return checkOut(
          "trace-audit",
          audit.manifest,
          false,
          1,
          res.output === "" ? "trace-audit did not pass" : res.output,
          res.traceAudit
        );
      return checkOut(
        "trace-audit",
        audit.manifest,
        true,
        0,
        res.output,
        res.traceAudit
      );
    })
  );
const receiptFileId = (targetPath: string): string | undefined => {
  try {
    const st = fs.lstatSync(targetPath, {
      bigint: true,
      throwIfNoEntry: false,
    });
    return st === undefined ? undefined : `${String(st.dev)}:${String(st.ino)}`;
  } catch {
    return undefined;
  }
};
const runDeclaredChecks = (
  cwd: string,
  cfg: C.ProofseamConfig,
  auditTimeoutMs: number | undefined
): E.Effect<ReadonlyArray<Sh.DeclaredCheckOutcome>> =>
  E.gen(function* () {
    const gates = yield* E.forEach(
      cfg.gates ?? [],
      (gate) =>
        gate.kind === "boundary"
          ? runBoundaryGateCheck(cwd, gate.input)
          : runSeamManifestGateCheck(cwd, gate),
      { concurrency: 1 }
    );
    const locks = yield* E.forEach(
      cfg.contractLocks ?? [],
      (lock) => runContractLockCheck(cwd, lock),
      { concurrency: 1 }
    );
    const failedProducedReceipts = new Set<string>();
    const failedProducedFileIds = new Set<string>();
    const diffs: Array<Sh.DeclaredCheckOutcome> = [];
    for (const diff of cfg.traceChecks?.diffs ?? []) {
      const outcome = yield* runTraceDiffCheck(cwd, diff, auditTimeoutMs);
      diffs.push(outcome);
      if (!outcome.ok && diff.outReceipt !== undefined) {
        const resolved = path.resolve(cwd, diff.outReceipt);
        failedProducedReceipts.add(resolved);
        const fileId = receiptFileId(resolved);
        if (fileId !== undefined) failedProducedFileIds.add(fileId);
      }
    }
    const audits: Array<Sh.DeclaredCheckOutcome> = [];
    for (const audit of cfg.traceChecks?.audits ?? []) {
      const staleReceipts = A.filter(audit.receipts ?? [], (r) => {
        const resolved = path.resolve(cwd, r);
        if (failedProducedReceipts.has(resolved)) return true;
        const fileId = receiptFileId(resolved);
        return fileId !== undefined && failedProducedFileIds.has(fileId);
      });
      if (staleReceipts.length > 0) {
        audits.push(
          checkOut(
            "trace-audit",
            audit.manifest,
            false,
            1,
            `stale receipt: producer trace-diff failed for ${A.join(staleReceipts, ", ")}`
          )
        );
        continue;
      }
      const outcome = yield* runTraceAuditCheck(cwd, audit, auditTimeoutMs);
      audits.push(outcome);
    }
    return [...gates, ...locks, ...diffs, ...audits];
  });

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
const CheckReport = S.Struct({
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
  readonly strictZero?: boolean;
  readonly cwd: string;
  readonly config?: string | undefined;
  readonly checkEmitters?: boolean | undefined;
  readonly assayTargets?: ReadonlyArray<string> | undefined;
  readonly samples?: number | undefined;
  readonly auditTimeoutMs?: number | undefined;
  readonly onTier?: ((event: TierProgressEvent) => void) | undefined;
}
export const runCheck = E.fn("Proofseam.runCheck")(function* (
  input: RunCheckInput
): E.fn.Return<CheckReport, Sh.ProofseamCliError, Sh.CliServices> {
  const rawCwd = path.resolve(input.cwd);
  if (!Sh.isDir(rawCwd)) return yield* cf("io", `Not a directory: ${rawCwd}`);
  const cwd = yield* E.try({
    try: () =>
      Sh.requireUnlinkedPath({ targetPath: rawCwd, kind: "directory" }),
    catch: (e) => cf("io", Sh.causeMsg(e)),
  });
  const pre =
    input.strictZero === true
      ? yield* inspectStrictZeroEnvironment(cwd, input.config, rawCwd, "check")
      : undefined;
  if (pre !== undefined && pre.refusals.length > 0)
    return {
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
    };
  const loaded =
    pre === undefined
      ? yield* loadConfig(cwd, input.config, rawCwd)
      : pre.loaded;
  const declaredTraceDiffs =
    pre === undefined
      ? yield* readDeclaredTraceDiffNames({ cwd, jsonFile: loaded?.file })
      : [];
  const notRun =
    declaredTraceDiffs.length > 0
      ? [
          {
            source: "proofseam.toml",
            names: declaredTraceDiffs,
            command: "proofseam trace-diff --config proofseam.toml",
          },
        ]
      : undefined;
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
    witness: cfg?.witness !== undefined || pre !== undefined,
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
  if (loaded !== undefined && plan.witness)
    yield* execTier(
      "witness",
      runWitness(cwd, loaded.file, loaded.config, input.strictZero === true)
    );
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
          ([base, emitters]) => ({
            ...base,
            ok: base.ok && emitters.ok,
            exitCode: Math.max(base.exitCode, emitters.exitCode),
            summary: A.join([base.summary, emitters.summary], "\n"),
            report: { standard: base.report, emitters: emitters.report },
          })
        )
      : standard;
    yield* execTier(
      "verifier",
      effectiveAuditTimeoutMs === undefined
        ? verifierEff
        : E.provideService(
            verifierEff,
            Sh.VerifyStepLimit,
            effectiveAuditTimeoutMs
          )
    );
  }
  const checks =
    cfg === undefined
      ? []
      : yield* runDeclaredChecks(cwd, cfg, effectiveAuditTimeoutMs);
  const declaredCount =
    (cfg?.gates?.length ?? 0) +
    (cfg?.contractLocks?.length ?? 0) +
    (cfg?.traceChecks?.diffs?.length ?? 0) +
    (cfg?.traceChecks?.audits?.length ?? 0);
  if (pre !== undefined && checks.length !== declaredCount)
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
  const observed =
    pre === undefined
      ? undefined
      : yield* E.try({
          try: () =>
            finishBaseline({
              root: cwd,
              report: O.getOrUndefined(
                A.findFirst(tiers, (t) => t.tier === "witness")
              )?.report,
            }),
          catch: () =>
            cf("io", "Unable to inspect baseline under --strict-zero"),
        });
  const baseline =
    observed !== undefined && formula?.report.baseline.existed === true
      ? { ...observed, existed: true }
      : observed;
  return {
    ...pre?.identity,
    ...(formula === undefined ? {} : { formula: formula.report }),
    ...(coverage === undefined ? {} : { coverage: coverage.report }),
    ...(baseline === undefined ? {} : { baseline }),
    ...(baseline?.existed === true
      ? { refusals: ["Remove baseline entry under --strict-zero"] }
      : {}),
    ...(verdicts.length > 0 ? { verdicts } : {}),
    ...(checks.length > 0 ? { checks } : {}),
    ...(notRun === undefined ? {} : { notRun }),
    tool: "proofseam",
    command: "check",
    mode: cfg?.mode ?? "advisory",
    config: loaded === undefined ? null : path.relative(cwd, loaded.file),
    ok:
      (formula === undefined ||
        (formula.exitCode === 0 &&
          verifyAnalyzeResult(formula.report).length === 0)) &&
      (coverage === undefined || coverage.exitCode === 0) &&
      baseline?.existed !== true &&
      A.every(tiers, (t) => t.ok) &&
      A.every(checks, (c) => c.ok) &&
      A.every(verdicts, C.gatePasses(true)),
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
      ...(r.configDigest === undefined || r.formula?.configDigest !== undefined
        ? []
        : [
            describeConfig({
              configDigest: r.configDigest,
              configMode: r.configMode ?? null,
            }),
          ]),
      ...(r.formula === undefined ? [] : [renderAnalyzeReport(r.formula)]),
      ...(r.coverage === undefined ? [] : [W.renderCoverageReport(r.coverage)]),
      ...(r.refusals ?? []),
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
    "\n"
  );
