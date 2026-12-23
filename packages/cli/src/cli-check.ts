import * as fs from "node:fs";
import * as path from "node:path";

import { formal } from "@milkenjoyer/formal/cli";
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

import * as Sh from "./cli-shared.ts";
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
export const leanLibRoots = (lakefile: string): ReadonlyArray<string> => {
  const p = W.parseToml(lakefile);
  if (R.isFailure(p) || !A.isArray(p.success["lean_lib"])) return [];
  const out: Array<string> = [];
  for (const lib of p.success["lean_lib"]) {
    if (!Sh.isRec(lib)) continue;
    const xs = A.isArray(lib["roots"]) ? lib["roots"] : [lib["name"]];
    for (const x of xs) if (typeof x === "string" && x !== "") out.push(x);
  }
  return A.dedupe(out);
};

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
  summary: T.replace(TIMING, "")(summary),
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
    formal(cwd).pipe(E.scoped, E.provideService(Con.Console, capCon(lines))),
    (c) => out("formal", c === 0, c, A.join(lines, "\n"))
  );
};
const runWitness = (cwd: string, cfg: C.ProofseamConfig) => {
  const b = cfg.witness?.baseline;
  if (b !== undefined && path.posix.normalize(b) !== BASE)
    return E.succeed(
      out("witness", false, 1, `witness.baseline must be ${BASE}; got ${b}`)
    );
  return runTier("witness", 1, W.runCli(["analyze", "--cwd", cwd]), (v) =>
    out("witness", v.exitCode === 0, v.exitCode, v.output)
  );
};
const runRealize = (cwd: string, file: string) =>
  runTier(
    "realize",
    1,
    E.flatMap(
      E.promise(() => import("@proofseam/core/realize/cli")),
      (Rl) => Rl.runCli(["audit", "--cwd", cwd, "--config", file])
    ),
    (v) => {
      const ok = v.audit?.ok === true && v.exitCode === 0;
      return out(
        "realize",
        ok,
        ok ? 0 : Math.max(v.exitCode, 1),
        v.output,
        v.audit
      );
    }
  );
const runVerifier = (
  cwd: string,
  cfg: C.ProofseamConfig | undefined,
  opts: {
    readonly checkEmitters?: boolean | undefined;
    readonly assayTargets?: ReadonlyArray<string> | undefined;
    readonly samples?: number | undefined;
  }
) => {
  const projectDir = path.join(cwd, "lean");
  const roots = leanLibRoots(
    fs.readFileSync(path.join(projectDir, "lakefile.toml"), "utf8")
  );
  if (roots.length === 0)
    return E.succeed(
      out(
        "verifier",
        false,
        1,
        "lean/lakefile.toml declares no [[lean_lib]] name"
      )
    );
  const requestFor = (m: string) => ({
    moduleName: m,
    specHash: Sh.UNPINNED,
    sourcePath: path.join("lean", `${T.replaceAll(".", "/")(m)}.lean`),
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
  const lakefile = yield* Sh.regularFile({
    cwd,
    rel: path.join("lean", "lakefile.toml"),
  });
  const plan: Record<Sh.Tier, boolean> = {
    formal: rootSpecs || formalSpecs,
    witness: cfg?.witness !== undefined,
    realize: (cfg?.realize?.crates.length ?? 0) > 0,
    verifier: lakefile,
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
    return yield* cf("config", "Assay gates require lean/lakefile.toml");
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
  if (plan.realize && loaded !== undefined)
    yield* execTier("realize", runRealize(cwd, loaded.file));
  if (plan.verifier)
    yield* execTier(
      "verifier",
      runVerifier(cwd, cfg, {
        checkEmitters: input.checkEmitters,
        assayTargets: input.assayTargets,
        samples: input.samples,
      })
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
          ? `  ${t.tier}: PASS`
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
