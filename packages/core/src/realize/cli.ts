import * as path from "node:path";

import * as A from "effect/Array";
import { CliError, CliOutput, Command } from "effect/cli";
import * as E from "effect/Effect";
import * as Res from "effect/Result";
import * as S from "effect/Schema";

import * as C from "../contract/index.ts";
import {
  extractUniqueAuditTimeoutFlag,
  parseAuditTimeoutMs,
} from "./audit-diagnostics.ts";
import {
  cliFormatOps,
  Coverage,
  CrateAuditSummary,
  Disagreement,
  Hdr,
  RealizeCliError,
  TRACE_AUDIT_USAGE,
  TRACE_DIFF_USAGE,
  USAGE,
} from "./cli-format.ts";
import { cliHelperOps } from "./cli-helpers.ts";
import { validateConfigPairAt } from "./config-pair.ts";
import {
  type CrateAuditReport,
  mergeCrateAllowlists,
  parseAllowedDepFlag,
} from "./crate-audit.ts";
import { lst } from "./proc.ts";
import { runCrateRustRealization } from "./rust-crate-exec.ts";
import { LeancheckerReplayReport } from "./rust-crate-lean.ts";
import {
  ConformanceVectorPolicy,
  CrateRealizationStage,
} from "./rust-crate-prepare.ts";
import { CrateDiagnostic } from "./rust-diagnostics.ts";
import {
  type ExpectedToolchainPins,
  VerifiedToolchainProvenance,
} from "./rust-toolchain.ts";
import {
  auditTraceSeamCoverageIsolatedWithConfig,
  decodeTraceSeamCoverageManifest,
  formatTraceAuditMarkdown,
  formatTraceAuditText,
  formatTraceDiffMarkdown,
  formatTraceDiffText,
  type TraceSeamAuditResult,
} from "./trace-audit.ts";
import {
  type DeclaredTraceSuiteReport,
  formatDeclaredTraceMarkdown,
  formatDeclaredTraceText,
  runDeclaredTraceSuite,
} from "./trace-declared-runner.ts";
import {
  diffTraceDetailed,
  type TraceDiffReceiptWithCoverage,
} from "./trace-diff.ts";

export {
  CrateAuditSummary,
  RealizeCliError,
  TRACE_AUDIT_USAGE,
  TRACE_DIFF_USAGE,
  USAGE,
};

export const CrateVerifyOutcome = S.Union([
  S.TaggedStruct("Verified", {
    crateSourceHash: S.String,
    leanBundleHash: S.String,
    extractionDigest: S.String,
    crateSpecHash: S.String,
    verifiedFunctions: S.Array(S.String),
    vectorsChecked: S.Int.check(S.isGreaterThanOrEqualTo(0)),
    vectorPolicy: ConformanceVectorPolicy,
    vectorsDigest: S.optionalKey(C.Sha256Digest),
    coverage: Coverage,
    wasmChecked: S.Boolean,
    kernelVersion: S.String,
    leancheckerModules: S.Array(S.String),
    diagnostics: S.optionalKey(S.Array(CrateDiagnostic)),
    toolchainProvenance: VerifiedToolchainProvenance,
    replayReport: S.optionalKey(LeancheckerReplayReport),
  }).check(
    S.makeFilter((o) => {
      const checked = o.vectorPolicy !== "none";
      return (
        (checked === o.vectorsChecked > 0 &&
          checked === (o.vectorsDigest !== undefined)) ||
        "vector evidence must match vectorPolicy"
      );
    })
  ),
  S.TaggedStruct("Rejected", {
    stage: CrateRealizationStage,
    reason: S.String,
    extractionDigest: S.optionalKey(S.String),
    concreteDisagreements: S.Array(Disagreement),
    coverage: S.optionalKey(Coverage),
    diagnostics: S.optionalKey(S.Array(CrateDiagnostic)),
    replayReport: S.optionalKey(LeancheckerReplayReport),
  }),
]);
export type CrateVerifyOutcome = typeof CrateVerifyOutcome.Type;

export const CrateVerifySummary = S.Struct({
  ...Hdr,
  command: S.Literal("verify"),
  workspace: S.String,
  outcome: CrateVerifyOutcome,
});
export type CrateVerifySummary = typeof CrateVerifySummary.Type;

export interface CliResult {
  readonly output: string;
  readonly exitCode: 0 | 1 | 2;
  readonly audit?: CrateAuditSummary | undefined;
  readonly verify?: CrateVerifySummary | undefined;
  readonly traceDiff?: TraceDiffReceiptWithCoverage | undefined;
  readonly declaredTraceDiff?: DeclaredTraceSuiteReport | undefined;
  readonly traceAudit?: TraceSeamAuditResult | undefined;
}

const loadCfg = E.fnUntraced(function* (cwd: string, exp: string | undefined) {
  const file = path.resolve(cwd, exp ?? C.PROOFSEAM_CONFIG_FILE);
  const st = lst(file);
  if (!st && exp === undefined) {
    const pair = validateConfigPairAt({ cwd });
    if (Res.isFailure(pair))
      return yield* cliFormatOps.fail(
        pair.failure.code === "io" ? "io" : "config",
        pair.failure.message
      );
    return undefined;
  }
  if (!st)
    return yield* cliFormatOps.fail("config", `Config not found: ${exp ?? ""}`);
  if (!st.isFile())
    return yield* cliFormatOps.fail(
      "config",
      `Config is not a regular file: ${file}`
    );
  const pair = validateConfigPairAt({ cwd, jsonFile: file });
  if (Res.isFailure(pair))
    return yield* cliFormatOps.fail(
      pair.failure.code === "io" ? "io" : "config",
      pair.failure.message
    );
  const raw = yield* cliFormatOps.readText(file, "Config");
  const dec = C.decodeProofseamConfig(raw);
  if (Res.isFailure(dec))
    return yield* cliFormatOps.fail(
      "config",
      `Invalid config ${file}: ${dec.failure.message}`
    );
  return dec.success;
});

const encAudit = S.encodeEffect(S.fromJsonString(CrateAuditSummary));
const encVerify = S.encodeEffect(S.fromJsonString(CrateVerifySummary));
const decVerify = S.decodeUnknownEffect(CrateVerifyOutcome);

type SetRes = (r: CliResult) => void;
const useRes = <X>(r: Res.Result<X, string>) => cliFormatOps.useRes(r);

export const resolveExpectedPins = (i: {
  readonly config: ExpectedToolchainPins | undefined;
  readonly flags: ExpectedToolchainPins;
}): Res.Result<ExpectedToolchainPins, string> => {
  const { config, flags } = i;
  const clash = (a: string | undefined, b: string | undefined) =>
    a !== undefined && b !== undefined && a !== b;
  if (clash(config?.charonCommit, flags.charonCommit))
    return Res.fail(
      "--expected-charon-commit disagrees with realize.toolchainPins.charonCommit"
    );
  if (clash(config?.aeneasVersion, flags.aeneasVersion))
    return Res.fail(
      "--expected-aeneas-version disagrees with realize.toolchainPins.aeneasVersion"
    );
  return Res.succeed({
    charonCommit: config?.charonCommit ?? flags.charonCommit,
    aeneasVersion: config?.aeneasVersion ?? flags.aeneasVersion,
  });
};

const auditCmd = (set: SetRes, snapshot?: C.ProofseamConfig) =>
  Command.make(
    "audit",
    {
      ...cliFormatOps.auditFlags,
      allowCrateType: cliFormatOps.manyFlag(
        "allow-crate-type",
        C.AllowedCrateType
      ),
    },
    (cfg) =>
      E.gen(function* () {
        yield* cliFormatOps.chkFmt(cfg);
        const auditTimeoutMs = yield* useRes(
          parseAuditTimeoutMs(cliFormatOps.ov(cfg.auditTimeoutMs))
        );
        const cwd = path.resolve(cliFormatOps.ov(cfg.cwd) ?? ".");
        const config =
          snapshot ?? (yield* loadCfg(cwd, cliFormatOps.ov(cfg.config)));
        const gate = cfg.gate || config?.mode === "gate";
        const tgts = cliHelperOps.resolveAuditTargets({
          cwd,
          dArg: cliFormatOps.ov(cfg.crateDir),
          allowExternal: cfg.allowExternal,
          es: config?.realize?.crates ?? [],
        });
        if (tgts.length === 0)
          return yield* cliFormatOps.fail(
            "usage",
            "audit needs CRATE_DIR or realize.crates in proofseam.json"
          );
        const flagAllow = {
          allowedNoStdDeps: yield* useRes(
            Res.all(A.map(cfg.allowDep, parseAllowedDepFlag))
          ),
          allowedFeatures: cfg.allowFeature,
          allowedCrateTypes: cfg.allowCrateType,
        };
        const planned = yield* useRes(
          Res.all(
            A.map(tgts, (t) =>
              Res.map(
                mergeCrateAllowlists([t.entry ?? {}, flagAllow]),
                (allowlist) => ({ ...t, allowlist })
              )
            )
          )
        );
        const crateResults = yield* E.forEach(
          planned,
          (t) =>
            E.gen(function* () {
              const trimWorkspace =
                cfg.trimWorkspace || t.entry?.trimWorkspace === true;
              const excludeCfgTest =
                cfg.excludeCfgTest || t.entry?.excludeCfgTest === true;
              const { ctrl, candidateReport } =
                yield* cliHelperOps.runSingleCrateControl({
                  cwd,
                  dir: t.dir,
                  trimWorkspace,
                  excludeCfgTest,
                  maxFileBytes: t.entry?.maxFileBytes,
                  allowExternal: t.ext,
                  allowlist: t.allowlist,
                  auditTimeoutMs,
                });
              const infraOrTimeout =
                ctrl.status === "TIMEOUT" || ctrl.status === "INFRA_ERROR";
              const report = infraOrTimeout ? undefined : candidateReport;
              const resolved: CrateAuditReport =
                report ??
                cliHelperOps.rejectedCrateReport({
                  dir: t.dir,
                  trimWorkspace,
                  excludeCfgTest,
                  maxFileBytes: t.entry?.maxFileBytes,
                  allowlist: t.allowlist,
                  errorTail: ctrl.errorTail,
                });
              return { report: resolved, infraOrTimeout };
            }),
          { concurrency: 1 }
        );
        const crates = A.map(crateResults, (x) => x.report);
        const hasInfraOrTimeout = A.some(crateResults, (x) => x.infraOrTimeout);
        const ok = A.every(crates, (c) => c.verdict === "pass");
        const s: CrateAuditSummary = {
          tool: "proofseam-realize",
          command: "audit",
          mode: gate ? "gate" : "advisory",
          ok,
          blocking: gate && !ok,
          crates,
        };
        const output = yield* cliFormatOps.fmt(
          s,
          cfg.json,
          cfg.markdown,
          encAudit,
          cliFormatOps.auditMd,
          cliFormatOps.auditTxt
        );
        let exitCode: 0 | 1 | 2 = 0;
        if (s.blocking) exitCode = 2;
        else if (hasInfraOrTimeout) exitCode = 1;
        set({ output, exitCode, audit: s });
      })
  );

const verifyCmd = (set: SetRes) =>
  Command.make("verify", cliFormatOps.verifyFlags, (cfg) =>
    E.gen(function* () {
      yield* cliFormatOps.chkFmt(cfg);
      const cwd = path.resolve(cliFormatOps.ov(cfg.cwd) ?? ".");
      const config = yield* loadCfg(cwd, cliFormatOps.ov(cfg.config));
      const gate = cfg.gate || config?.mode === "gate";
      const expectedToolchainPins = yield* useRes(
        resolveExpectedPins({
          config: config?.realize?.toolchainPins,
          flags: {
            charonCommit: cliFormatOps.ov(cfg.expectedCharonCommit),
            aeneasVersion: cliFormatOps.ov(cfg.expectedAeneasVersion),
          },
        })
      );
      const rawReq = yield* cliFormatOps.readText(
        path.resolve(cwd, cfg.request),
        "Request"
      );
      const req = cliFormatOps.decJson(rawReq);
      if (Res.isFailure(req))
        return yield* cliFormatOps.fail(
          "usage",
          `Request is not JSON: ${cfg.request}`
        );
      const raw0 = yield* runCrateRustRealization({
        workspaceRoot: path.resolve(cwd, cfg.workspace),
        request: cliFormatOps.withFlags(
          req.success,
          cfg.trimWorkspace,
          cfg.excludeCfgTest
        ),
        config: { expectedToolchainPins },
      });
      const outcome = yield* decVerify(raw0).pipe(
        E.mapError((e) => cliFormatOps.fail("encode", String(e)))
      );
      const ok = outcome._tag === "Verified";
      const s: CrateVerifySummary = {
        tool: "proofseam-realize",
        command: "verify",
        mode: gate ? "gate" : "advisory",
        ok,
        blocking: gate && !ok,
        workspace: cfg.workspace,
        outcome,
      };
      const output = yield* cliFormatOps.fmt(
        s,
        cfg.json,
        cfg.markdown,
        encVerify,
        cliFormatOps.verifyMd,
        cliFormatOps.verifyTxt
      );
      set({ output, exitCode: s.blocking ? 2 : 0, verify: s });
    })
  );

const traceDiffCmd = (set: SetRes) =>
  Command.make(
    "trace-diff",
    {
      ...cliFormatOps.traceDiffFlags,
      requireStateRevisit: cliFormatOps.bFlag("require-state-revisit"),
    },
    (cfg) =>
      E.gen(function* () {
        yield* cliFormatOps.chkFmt(cfg);
        const configArg = cliFormatOps.ov(cfg.config);
        const nameArg = cliFormatOps.ov(cfg.name);
        if (configArg !== undefined) {
          const hasLegacy = cliHelperOps.hasLegacyTraceDiffFlags(cfg);
          if (hasLegacy)
            return yield* cliFormatOps.fail(
              "usage",
              "--config cannot be combined with legacy trace-diff flags"
            );
          const cwd = path.resolve(cliFormatOps.ov(cfg.cwd) ?? ".");
          const configPath = path.resolve(cwd, configArg);
          const st = lst(configPath);
          if (!st)
            return yield* cliFormatOps.fail(
              "io",
              `Config not found: ${configArg}`
            );
          if (!st.isFile())
            return yield* cliFormatOps.fail(
              "config",
              `Config is not a regular file: ${configPath}`
            );
          const pair = validateConfigPairAt({ cwd, tomlFile: configPath });
          if (Res.isFailure(pair))
            return yield* cliFormatOps.fail(
              pair.failure.code,
              pair.failure.message
            );
          const source = yield* cliFormatOps.readText(configPath, "Config");
          const report = yield* runDeclaredTraceSuite({
            source,
            configPath: configArg,
            cwd,
            name: nameArg,
          }).pipe(E.mapError((e) => cliFormatOps.fail(e.code, e.message)));
          const output = cliFormatOps.fmtT(
            report,
            cfg.json,
            cfg.markdown,
            formatDeclaredTraceMarkdown,
            formatDeclaredTraceText
          );
          set({
            output,
            exitCode: report.ok ? 0 : 1,
            declaredTraceDiff: report,
          });
          return;
        }
        if (nameArg !== undefined)
          return yield* cliFormatOps.fail("usage", "--name requires --config");
        const parsed = yield* cliHelperOps.parseTraceDiffNumericOpts(cfg);
        const { minTicks, maxTicks, timeoutMs, auditTimeoutMs, tol } = parsed;
        const [seamId, seed, cwd] = [
          cliFormatOps.ov(cfg.seam) ?? "default",
          cliFormatOps.ov(cfg.seed),
          path.resolve(cliFormatOps.ov(cfg.cwd) ?? "."),
        ];
        const { ref, port, neg } = yield* cliHelperOps.resolveTraceDiffSides({
          cfg,
          cwd,
          seed,
          maxTicks,
          timeoutMs,
          auditTimeoutMs,
        });
        const { receipt, vector } = diffTraceDetailed(ref.steps, port.steps, {
          seamId,
          reference: ref.entry,
          port: port.entry,
          tolerance: tol,
          ...(minTicks === undefined ? {} : { expectedMinTicks: minTicks }),
          ...(maxTicks === undefined ? {} : { maxTicks }),
          ...(seed === undefined ? {} : { seed }),
          ...(cfg.requireStateRevisit
            ? { coverage: { requireStateRevisit: true } }
            : {}),
          negativeControl: neg
            ? { portSteps: neg.steps, port: neg.entry }
            : undefined,
        });
        yield* cliHelperOps.writeTraceDiffOutputs({
          cwd,
          outReceipt: cliFormatOps.ov(cfg.outReceipt),
          outVector: cliFormatOps.ov(cfg.outVector),
          receipt,
          vector,
        });
        const output = cliFormatOps.fmtT(
          receipt,
          cfg.json,
          cfg.markdown,
          formatTraceDiffMarkdown,
          formatTraceDiffText
        );
        set({
          output,
          exitCode: receipt.verdict === "equivalent" ? 0 : 1,
          traceDiff: receipt,
        });
      })
  );

const traceAuditCmd = (set: SetRes) =>
  Command.make("trace-audit", cliFormatOps.traceAuditFlags, (cfg) =>
    E.gen(function* () {
      yield* cliFormatOps.chkFmt(cfg);
      const auditTimeoutMs = yield* useRes(
        parseAuditTimeoutMs(cliFormatOps.ov(cfg.auditTimeoutMs))
      );
      const cwd = path.resolve(cliFormatOps.ov(cfg.cwd) ?? ".");
      const text = yield* cliFormatOps.readText(
        path.resolve(cwd, cfg.manifest),
        "Manifest"
      );
      const man = Res.flatMap(
        Res.mapError(C.parseStrictJson(text), (e) => e.message),
        (m) => decodeTraceSeamCoverageManifest(m)
      );
      if (Res.isFailure(man))
        return yield* cliFormatOps.fail(
          "config",
          `Invalid trace seam manifest ${cfg.manifest}: ${man.failure}`
        );
      const timeoutCfg = {
        ...(auditTimeoutMs === undefined ? {} : { timeoutMs: auditTimeoutMs }),
        maxTimeoutRetries: 0 as const,
      };
      const { receiptEntries, receiptRefusals } =
        yield* cliHelperOps.collectTraceAuditReceipts({
          cwd,
          receipts: cfg.receipts,
          timeoutCfg,
        });
      const live = cliHelperOps.hashManifestEntrypoints(cwd, man.success.seams);
      const isolated = yield* auditTraceSeamCoverageIsolatedWithConfig({
        requirements: man.success.seams,
        receipts: A.map(receiptEntries, (e) => e.value),
        live,
        timeoutConfig: timeoutCfg,
      });
      const mergedRefusals = [...isolated.audit.refusals, ...receiptRefusals];
      const report: TraceSeamAuditResult = {
        ...isolated.audit,
        ok: isolated.audit.ok && receiptRefusals.length === 0,
        refusals: mergedRefusals,
      };
      const output = cliFormatOps.fmtT(
        report,
        cfg.json,
        cfg.markdown,
        formatTraceAuditMarkdown,
        formatTraceAuditText
      );
      set({ output, exitCode: report.ok ? 0 : 1, traceAudit: report });
    })
  );

const execute = E.fn("Realize.runCli")(function* (
  av: ReadonlyArray<string>,
  snapshot?: C.ProofseamConfig
): E.fn.Return<CliResult, RealizeCliError> {
  yield* useRes(extractUniqueAuditTimeoutFlag(av));
  let result: CliResult | undefined;
  let helpPath: ReadonlyArray<string> | undefined;
  let ver: string | undefined;
  const set: SetRes = (r) => (result = r);
  const cmd = Command.make("proofseam-realize").pipe(
    Command.withSubcommands([
      auditCmd(set, snapshot),
      verifyCmd(set),
      traceDiffCmd(set),
      traceAuditCmd(set),
    ])
  );
  const presenter = CliOutput.Presenter.of({
    present: (ev) =>
      E.sync(() => {
        if (ev._tag === "Help" && ev.reason === "Requested")
          helpPath = ev.commandPath;
        else if (ev._tag === "Version") ver = ev.version;
      }),
  });
  const context = yield* cliHelperOps.CLI_CTX;
  yield* Command.runWith(cmd, { version: "1.0.0", renderErrors: false })(
    av
  ).pipe(
    E.provideService(CliOutput.Presenter, presenter),
    E.provideContext(context),
    E.mapError((e) =>
      CliError.isCliError(e)
        ? cliFormatOps.fail("usage", cliFormatOps.fmtCliErr(e))
        : e
    )
  );
  if (result) return result;
  if (ver !== undefined) return { output: ver, exitCode: 0 };
  if (helpPath) return { output: cliFormatOps.usageFor(helpPath), exitCode: 0 };
  return yield* cliFormatOps.fail("usage", `Missing subcommand\n${USAGE}`);
});

export const runCli = (av: ReadonlyArray<string>) => execute(av);
export const runSnapshotAudit = ({
  cwd,
  crates,
  auditTimeoutMs,
}: {
  cwd: string;
  crates: NonNullable<C.ProofseamConfig["realize"]>["crates"];
  auditTimeoutMs: number | undefined;
}) =>
  execute(
    [
      "audit",
      "--gate",
      "--cwd",
      cwd,
      ...(auditTimeoutMs === undefined
        ? []
        : ["--audit-timeout-ms", String(auditTimeoutMs)]),
    ],
    {
      version: 1,
      mode: "gate",
      realize: { crates: A.map(crates, (crate) => ({ path: crate.path })) },
    }
  );
