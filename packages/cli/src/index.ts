import { NodeServices } from "@effect/platform-node";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import { Argument, CliError, CliOutput, Command, Flag } from "effect/cli";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Layer from "effect/Layer";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import * as Az from "./analyze.ts";
import * as B from "./boundary-gate.ts";
import { CACHE_USAGE, executeCache } from "./cache.ts";
import * as Ch from "./cli-check.ts";
import * as Cmd from "./cli-commands.ts";
import * as Sh from "./cli-shared.ts";
import * as Cov from "./coverage.ts";
import * as Env from "./env.ts";
import { runFormalCommand } from "./formal-runner.ts";
import * as Kv from "./known-violations.ts";
import * as Lk from "./lock-command.ts";
import * as M from "./mcp.ts";
import { runProfile } from "./profile.ts";
import * as Sz from "./strict-zero.ts";
import * as Tui from "./tui.ts";
import { VERIFY_DEPS_USAGE, verifyDepFlags } from "./verify-deps.ts";

export {
  type AnalyzeBaselineSummary,
  AnalyzeCliError,
  AnalyzeCodeGroup,
  AnalyzeErrorKind,
  AnalyzeFinding,
  AnalyzeFix,
  AnalyzeLang,
  AnalyzeMode,
  type AnalyzeOptions,
  AnalyzeReport,
  applyTextEdits,
  DiagnosticRemediation,
  encodeAnalyzeReport,
  planSourceFixes,
  remediationForCode,
  renderAnalyzeReport,
  resolveAnalyzeCliMode,
  runAnalyzeReport,
} from "./analyze.ts";
export {
  CLI_DIAGNOSTIC_CODES,
  evaluateBoundaryGate,
  explainCliDiagnostic,
  formatCliExplain,
} from "./boundary-gate.ts";
export {
  CACHE_USAGE,
  CacheAction,
  cacheEntryPath,
  CacheReport,
  computeKey,
  computeMerkleCacheEntryHash,
  decodeMerkleCacheKey,
  decodeMerkleCacheKeyInput,
  decodeVerificationReceipt,
  DEFAULT_MERKLE_CACHE_DIR,
  formatMerkleDagError,
  getCachedReceipt,
  type LookupCachedReceiptInput,
  MERKLE_CACHE_ENTRY_SCHEMA_VERSION,
  MerkleCacheInvalidReason,
  MerkleCacheKeyInput,
  MerkleCacheLookupResult,
  MerkleCacheStoreError,
  MerkleCacheStoreErrorCode,
  MerkleCacheVerifyResult,
  MerkleReceiptCacheEntry,
  putCachedReceipt,
  type PutCachedReceiptInput,
  type PutCachedReceiptResult,
  verifyCachedReceipt,
} from "./cache.ts";
export {
  leanLibRoots,
  loadConfig,
  renderCheck,
  runCheck,
  type RunCheckInput,
} from "./cli-check.ts";
export type { CliResult } from "./cli-commands.ts";
export type { LoadedConfig } from "./config.ts";
export {
  ANALYZE_USAGE,
  CHECK_USAGE,
  CheckReport,
  type CliServices,
  DeclaredCheckKind,
  DeclaredCheckOutcome,
  GATE_USAGE,
  GateError,
  GateName,
  GateReport,
  LOCK_USAGE,
  MCP_USAGE,
  ProofseamCliError,
  Tier,
  TierOutcome,
  TIERS,
  VERIFY_USAGE,
  VerifyAntiTheaterReport,
  VerifyAssayReport,
  VerifyImmutabilityRefusal,
  VerifyRefusal,
  WATCH_USAGE,
} from "./cli-shared.ts";
export {
  COVERAGE_USAGE,
  CoverageCliError,
  CoverageErrorKind,
  type CoverageOptions,
  type CoverageRunResult,
  encodeCoverageReport,
  runCoverageReport,
} from "./coverage.ts";
export {
  ENV_USAGE,
  EnvBinary,
  EnvBinaryName,
  EnvReport,
  inspectEnv,
  renderEnv,
  shellQuote,
} from "./env.ts";
export { readGovernanceFileStatus } from "./contract-gates.ts";
export { LockReport } from "./lock-command.ts";
export {
  computeContractLockDigest,
  ContractLockManifest,
  ContractLockVerdict,
  decodeContractLockManifestJson,
  evaluateContractLock,
  lockPackageScript,
  lockWorkflow,
  makeContractLockManifest,
  pinWorkflow,
} from "@proofseam/core/contract";
export {
  callMcpTool,
  handleMcpLine,
  handleMcpMessage,
  type JsonRpcResponse,
  MCP_PROTOCOL_VERSION,
  MCP_TOOLS,
  type McpToolCallResult,
  type McpToolDefinition,
  runMcpServer,
} from "./mcp.ts";
export {
  activeInspectorKind,
  assuranceLedger,
  buildCheckSnapshot,
  emptySnapshot,
  formatDuration,
  inspectMerkleCache,
  ProofseamWatchTui,
  RunVerification,
  shouldLaunchTui,
  WatchEvents,
  WatchMsg,
  WatchSnapshot,
} from "./tui.ts";

export const packageName = "@proofseam/cli";
export const USAGE = `proofseam <command> [...args]

Commands:
  check [--cwd DIR] [--config PATH] [--audit-timeout-ms MS] [--json] [--tui] [--strict] [--strict-zero]  run every enabled tier
  profile [PATH] [--json] [--strict]         list modeled fragments and scan Rust and JS/TS
  watch [--cwd DIR] [--config PATH] [--cache-dir DIR] [--json]  live watch TUI (non-TTY safe)
  analyze [--cwd DIR] [--lang ts|rust|auto] [--include GLOB]... [--exclude GLOB]... [--math-path GLOB]... [--preview] [--fix] [--dry-run] [--baseline init|update] [--strict-zero] [--json]  scan, fix, and ratchet seam diagnostics
  coverage [--cwd DIR] [--config PATH] [--specs PATH] [--seam-manifest PATH] [--json]  detect unseamed exported boundaries fail-closed
  formal [--gpu] [--mutate]                  delegate to @milkenjoyer/formal
  realize audit|verify|trace-* ...           delegate to proofseam-realize
  trace-diff --config PATH [--name NAME] | --ref-* ... --port-* ...  lockstep trace diff (realize trace-diff)
  trace-audit --manifest PATH [RECEIPT...]   trace seam receipt gate
  witness ...                                delegate to proofseam-witness
  verify MODULE [--project DIR] [--base-receipt PATH] ...  kernel-check a Lean module
  gate anti-theater|transcript|quorum|boundary|immutability|contract-lock|coverage-drop|seam-manifest|decision-lock|planted-fault|zero-magic-constant|refinement-precondition|adversarial-revert-cost|host-premise-witness|env-binding|test-receipt-integrity|cache-scope-key|config-parity|targeted-mutation ...  validate a contract/boundary gate
  gate stateful-drift [INPUT] [--known-violations FILE]  check persisted states or bounded event traces
  lock [WORKFLOW]... [--check|--update] ...  write, update, or check a contract-lock manifest
  cache key|put|get|verify ...               Merkle content-hash receipt cache
  env [--cwd DIR] [--json]                   inspect pinned Lean/Cargo/kernel toolchain binaries
  mcp                                        run MCP JSON-RPC 2.0 diagnostics server on stdio
  help                                       print this help

check reads proofseam.json when present. Without it, formal runs when
formal/specs.json or specs.json exists and verifier runs when
lean/lakefile.toml exists; realize and witness run only when declared.
verifier.leanRoots names Lake projects at other paths, such as formal/lean.
Exit 0 on success, 1 on usage, IO, or config error, 2 on a failed tier.
trace-diff and trace-audit exit 1 on a non-equivalent verdict or refused seam.`;

const cf = (code: Sh.ProofseamCliError["code"], message: string) =>
  Sh.fail({ code, message });
const SUB_USAGES = new Map([
  [
    "check",
    `${Sh.CHECK_USAGE}
--strict rejects UNDECIDED and OUTSIDE_PROFILE outcomes and runs without the TUI.
--strict-zero and --strict are independent and can be used together.`,
  ],
  [
    "profile",
    "proofseam profile [PATH] [--json] [--strict]\nScan Rust and JS/TS sources. Exit 2 under --strict for OUTSIDE_PROFILE.",
  ],
  ["watch", Sh.WATCH_USAGE],
  ["analyze", Sh.ANALYZE_USAGE],
  ["coverage", Cov.COVERAGE_USAGE],
  ["verify", `${Sh.VERIFY_USAGE}\n${VERIFY_DEPS_USAGE}`],
  ["gate", Sh.GATE_USAGE],
  ["lock", Sh.LOCK_USAGE],
  ["cache", CACHE_USAGE],
  ["env", Env.ENV_USAGE],
  ["mcp", Sh.MCP_USAGE],
]);
const BUILTINS = new Set(["help", "--help", "-h", ...SUB_USAGES.keys()]);
const optS = (n: string) => Flag.String(n).pipe(Flag.optional);
const boolF = (n: string) => Flag.Boolean(n).pipe(Flag.withDefault(false));
const optA = (n: string) => Argument.String(n).pipe(Argument.optional);

interface State {
  result?: Cmd.CliResult;
  helpPath?: ReadonlyArray<string>;
}
const put = (st: State, r: Cmd.CliResult) =>
  E.sync(() => {
    st.result = r;
  });
const tap = (st: State) => (r: Cmd.CliResult) => put(st, r);

export const runCli = E.fn("Proofseam.runCli")(function* (
  av: ReadonlyArray<string>
): E.fn.Return<Cmd.CliResult, Sh.ProofseamCliError, Sh.CliServices> {
  if (av.length === 0) return yield* cf("usage", `Missing command\n${USAGE}`);
  if (av.length === 1 && av[0] === "--version")
    return { output: Sh.CLI_VERSION, exitCode: 0 };
  const first = av[0] ?? "";
  if (!BUILTINS.has(first))
    return yield* cf("usage", `Unknown command: ${first}\n${USAGE}`);
  const strictZeroExt = Sz.extractStrictZeroFlag(av);
  if (R.isFailure(strictZeroExt))
    return yield* cf("usage", strictZeroExt.failure);
  const strictZero = strictZeroExt.success.enabled;
  if (strictZero && !Sz.STRICT_ZERO_ACCEPTED_COMMANDS.has(first))
    return yield* cf(
      "usage",
      "--strict-zero is only supported on analyze, check, and witness analyze"
    );
  const stripped = strictZero ? strictZeroExt.success.args : av;
  const end = stripped.indexOf("--");
  const strict =
    (first === "check" || first === "profile") &&
    A.contains(end < 0 ? stripped : stripped.slice(0, end), "--strict");
  const tokens = yield* Sh.validateCliTokens(
    strict
      ? A.filter(stripped, (a, i) => a !== "--strict" || (end >= 0 && i > end))
      : stripped
  );
  const st: State = {};
  const g = O.getOrUndefined;
  const runCheckCmd = (c: {
    readonly cwd: O.Option<string>;
    readonly config: O.Option<string>;
    readonly json: boolean;
    readonly tui?: boolean;
    readonly checkEmitters?: boolean;
    readonly assay?: ReadonlyArray<string>;
    readonly assaySamples?: O.Option<string>;
    readonly auditTimeoutMs?: O.Option<string>;
  }) =>
    E.gen(function* () {
      if (strictZero && c.tui === true)
        return yield* cf(
          "usage",
          "--strict-zero cannot be combined with --tui"
        );
      if (strictZero && O.isSome(c.assaySamples ?? O.none()))
        return yield* cf(
          "usage",
          "--strict-zero cannot be combined with --assay-samples"
        );
      if (strictZero && (c.assay?.length ?? 0) > 0)
        return yield* cf(
          "usage",
          "--strict-zero cannot be combined with --assay"
        );
      if (strictZero && O.isSome(c.auditTimeoutMs ?? O.none()))
        return yield* cf(
          "usage",
          "--strict-zero cannot be combined with --audit-timeout-ms"
        );
      const assayTargets = yield* Cmd.parseNameList({
        flag: "--assay",
        raw: c.assay ?? [],
      });
      const samples = yield* Cmd.parseAssaySamples(
        g(c.assaySamples ?? O.none())
      );
      const timeoutRes = Sh.parseAuditTimeoutMs(
        g(c.auditTimeoutMs ?? O.none())
      );
      if (R.isFailure(timeoutRes))
        return yield* cf("usage", timeoutRes.failure);
      const check = yield* Ch.runCheck({
        strict,
        strictZero,
        samples,
        auditTimeoutMs: timeoutRes.success,
        cwd: g(c.cwd) ?? ".",
        config: g(c.config),
        checkEmitters: c.checkEmitters,
        assayTargets,
      });
      const output = c.json
        ? yield* Ch.encCheck(check).pipe(
            E.mapError((e) => cf("encode", String(e)))
          )
        : Ch.renderCheck(check);
      st.result = { output, exitCode: check.ok ? 0 : 2, check };
    });
  const checkFlags = {
    cwd: optS("cwd"),
    config: optS("config"),
    auditTimeoutMs: optS("audit-timeout-ms"),
    json: boolF("json"),
  };
  const rootCmd = Command.make("proofseam").pipe(
    Command.withSubcommands([
      Command.make("help", {}, () => put(st, { output: USAGE, exitCode: 0 })),
      Command.make("mcp", {}, () =>
        put(st, { output: Sh.MCP_USAGE, exitCode: 0 })
      ),
      Command.make("env", { cwd: optS("cwd"), json: boolF("json") }, (c) =>
        Env.executeEnv(c).pipe(E.tap(tap(st)))
      ),
      Command.make(
        "profile",
        { target: optA("path"), json: boolF("json") },
        (c) => runProfile(g(c.target), c.json, strict).pipe(E.tap(tap(st)))
      ),
      Command.make(
        "check",
        {
          ...checkFlags,
          tui: boolF("tui"),
          checkEmitters: boolF("check-emitters"),
          assay: Flag.String("assay").pipe(Flag.atLeast(0)),
          assaySamples: optS("assay-samples"),
        },
        runCheckCmd
      ),
      Command.make(
        "watch",
        { ...checkFlags, cacheDir: optS("cache-dir") },
        runCheckCmd
      ),
      Command.make(
        "verify",
        {
          moduleName: optA("module"),
          project: optS("project"),
          source: optS("source"),
          cwd: optS("cwd"),
          sandbox: optS("sandbox"),
          specHash: optS("spec-hash"),
          baseReceipt: optS("base-receipt"),
          baseStatements: optS("base-statements"),
          closureDigest: optS("closure-digest"),
          patchDigest: optS("patch-digest"),
          antiTheater: optS("anti-theater"),
          show: boolF("show"),
          allowEmpty: boolF("allow-empty"),
          theorem: Flag.String("theorem").pipe(Flag.atLeast(0)),
          forbidDecl: Flag.String("forbid-decl").pipe(Flag.atLeast(0)),
          deps: verifyDepFlags,
          assay: Flag.String("assay").pipe(Flag.atLeast(0)),
          checkEmitters: boolF("check-emitters"),
          assaySamples: optS("assay-samples"),
          auditTimeoutMs: optS("audit-timeout-ms"),
          json: boolF("json"),
        },
        (c) => Cmd.executeVerify(c).pipe(E.tap(tap(st)))
      ),
      Command.make(
        "gate",
        {
          name: optA("gate"),
          inputArg: optA("input"),
          inputFlag: optS("input"),
          knownViolations: optS("known-violations"),
          baseReceipt: optS("base-receipt"),
          headReceipt: optS("head-receipt"),
          baseStatements: optS("base-statements"),
          headStatements: optS("head-statements"),
          closureDigest: optS("closure-digest"),
          patchDigest: optS("patch-digest"),
          manifest: optS("manifest"),
          baseManifest: optS("base-manifest"),
          observed: optS("observed"),
          cwd: optS("cwd"),
          replace: Flag.String("replace").pipe(Flag.atLeast(0)),
          json: boolF("json"),
        },
        (c) => Cmd.executeGate(c).pipe(E.tap(tap(st)))
      ),
      Command.make(
        "lock",
        {
          workflows: Argument.String("workflow").pipe(Argument.variadic()),
          check: boolF("check"),
          update: boolF("update"),
          manifest: optS("manifest"),
          baseManifest: optS("base-manifest"),
          observed: optS("observed"),
          cwd: optS("cwd"),
          script: Flag.String("script").pipe(Flag.atLeast(0)),
          governance: Flag.String("governance").pipe(Flag.atLeast(0)),
          replace: Flag.String("replace").pipe(Flag.atLeast(0)),
          allowContinueOnError: boolF("allow-continue-on-error"),
          json: boolF("json"),
        },
        (c) => Lk.executeLock(c).pipe(E.tap(tap(st)))
      ),
      Command.make(
        "cache",
        {
          action: optA("action"),
          inputArg: optA("input"),
          inputFlag: optS("input"),
          key: optS("key"),
          dag: optS("dag"),
          cacheKey: optS("cache-key"),
          receipt: optS("receipt"),
          cacheDir: optS("cache-dir"),
          json: boolF("json"),
        },
        (c) => executeCache(c).pipe(E.tap(tap(st)))
      ),
      Command.make(
        "coverage",
        {
          cwd: optS("cwd"),
          config: optS("config"),
          specs: optS("specs"),
          seamManifest: optS("seam-manifest"),
          json: boolF("json"),
        },
        (c) =>
          E.gen(function* () {
            const ran = yield* Cov.runCoverageReport({
              cwd: g(c.cwd) ?? ".",
              config: g(c.config),
              specs: g(c.specs),
              seamManifest: g(c.seamManifest),
            }).pipe(
              E.mapError((e) =>
                cf(
                  e.code === "usage" ||
                    e.code === "io" ||
                    e.code === "config" ||
                    e.code === "encode"
                    ? e.code
                    : "schema",
                  e.message
                )
              )
            );
            const output = c.json
              ? yield* Cov.encodeCoverageReport(ran.report).pipe(
                  E.mapError((e) => cf("encode", e.message))
                )
              : W.renderCoverageReport(ran.report);
            st.result = {
              output,
              exitCode: ran.exitCode,
              coverage: ran.report,
            };
          })
      ),
      Command.make(
        "analyze",
        {
          cwd: optS("cwd"),
          lang: optS("lang"),
          preview: boolF("preview"),
          fix: boolF("fix"),
          dryRun: boolF("dry-run"),
          baseline: optS("baseline"),
          include: Flag.String("include").pipe(Flag.atLeast(0)),
          exclude: Flag.String("exclude").pipe(Flag.atLeast(0)),
          mathPath: Flag.String("math-path").pipe(Flag.atLeast(0)),
          json: boolF("json"),
        },
        (c) =>
          E.gen(function* () {
            const bm = g(c.baseline);
            if (strictZero && bm !== undefined)
              return yield* cf(
                "usage",
                "--strict-zero cannot be combined with --baseline"
              );
            if (bm !== undefined && bm !== "init" && bm !== "update")
              return yield* cf("usage", `Invalid --baseline: ${bm}`);
            const lang = g(c.lang);
            if (lang !== undefined && !S.is(Az.AnalyzeLang)(lang))
              return yield* cf(
                "usage",
                `Invalid --lang: ${lang} (expected ts, rust, or auto)`
              );
            const ran = yield* Az.runAnalyzeReport({
              cwd: g(c.cwd) ?? ".",
              ...(lang === undefined ? {} : { lang }),
              preview: c.preview,
              fix: c.fix,
              dryRun: c.dryRun,
              strictZero,
              baselineMode: bm,
              ...(c.include.length > 0 ? { include: c.include } : {}),
              ...(c.exclude.length > 0 ? { exclude: c.exclude } : {}),
              ...(c.mathPath.length > 0 ? { mathPaths: c.mathPath } : {}),
            }).pipe(
              E.mapError((e) =>
                cf(
                  e.code === "usage" || e.code === "io" || e.code === "config"
                    ? e.code
                    : "schema",
                  e.message
                )
              )
            );
            const output = c.json
              ? yield* Az.encodeAnalyzeReport(ran.report).pipe(
                  E.mapError((e) => cf("encode", e.message))
                )
              : Az.renderAnalyzeReport(ran.report);
            st.result = { output, exitCode: ran.exitCode, analyze: ran.report };
          })
      ),
    ])
  );
  yield* E.scoped(
    E.gen(function* () {
      const term = yield* Layer.build(Sh.cliTerminalLayer);
      yield* Command.runWith(rootCmd, {
        version: Sh.CLI_VERSION,
        renderErrors: false,
      })(tokens).pipe(
        E.provideService(CliOutput.Presenter, {
          present: (ev) =>
            E.sync(() => {
              if (ev._tag === "Help" && ev.reason === "Requested")
                st.helpPath = ev.commandPath;
            }),
        }),
        E.provide(term)
      );
    })
  ).pipe(
    E.mapError((e) =>
      S.is(Sh.ProofseamCliError)(e)
        ? e
        : cf("usage", CliError.isCliError(e) ? Sh.cliErrMessage(e) : String(e))
    )
  );
  if (st.helpPath !== undefined)
    return {
      output: SUB_USAGES.get(st.helpPath[1] ?? "") ?? USAGE,
      exitCode: 0,
    };
  return st.result ?? (yield* cf("usage", `Missing command\n${USAGE}`));
});

const emit = <Err>(
  ex: Exit.Exit<{ readonly output: string; readonly exitCode: number }, Err>,
  label: string
) => {
  if (Exit.isSuccess(ex)) {
    process.stdout.write(`${ex.value.output}\n`);
    return ex.value.exitCode;
  }
  process.stderr.write(`${label}: ${String(Cause.squash(ex.cause))}\n`);
  return 1;
};
const withKnown = async <
  X extends { readonly output: string; readonly exitCode: number },
  Err,
>(
  label: string,
  rest: ReadonlyArray<string>,
  exec: (args: ReadonlyArray<string>) => E.Effect<X, Err>,
  apply: (
    res: X,
    file: string | undefined,
    args: ReadonlyArray<string>
  ) => R.Result<
    { readonly output: string; readonly exitCode: number },
    { readonly message: string }
  >
) => {
  const ext = Kv.extractKnownViolationsFlag(rest);
  if (R.isFailure(ext)) {
    process.stderr.write(`${label}: ${ext.failure}\n`);
    return 1;
  }
  const ex = await E.runPromiseExit(exec(ext.success.args));
  if (Exit.isFailure(ex)) return emit(ex, label);
  const app = apply(ex.value, ext.success.file, ext.success.args);
  if (R.isFailure(app)) {
    process.stderr.write(`${label}: ${app.failure.message}\n`);
    return 1;
  }
  return emit(Exit.succeed(app.success), label);
};
const flagVal = (rest: ReadonlyArray<string>, name: string) => {
  for (let i = 0; i < rest.length; i += 1) {
    const a = rest[i] ?? "";
    if (a === "--") break;
    if (a === name) return rest[i + 1];
    if (T.startsWith(`${name}=`)(a)) return T.slice(name.length + 1)(a);
  }
  return undefined;
};

const emitStrictZeroRefusal = (
  command: string,
  json: boolean,
  refusals: ReadonlyArray<string>,
  baseline: typeof Sz.StrictBaseline.Type,
  identity: typeof Sz.ConfigIdentity.Type,
  analysis?: W.AnalysisReport
): number => {
  const message = A.join(refusals, "\n");
  const output = json
    ? Sh.encJson({
        tool: "proofseam-witness",
        command,
        scannedFiles: 0,
        findings: [],
        ...analysis,
        ...identity,
        baseline,
        ok: false,
        strictZero: true,
        refusals,
        message,
      })
    : A.join([message, Sz.describeConfig(identity)], "\n");
  process.stdout.write(`${output}\n`);
  return 2;
};

export const main = async (av: ReadonlyArray<string>): Promise<number> => {
  const [cmd, ...rest] = av;
  const strictZeroExt = Sz.extractStrictZeroFlag(rest);
  if (R.isFailure(strictZeroExt)) {
    process.stderr.write(`${cmd ?? "proofseam"}: ${strictZeroExt.failure}\n`);
    return 1;
  }
  const hasStrictZero = strictZeroExt.success.enabled;
  const wantsTui =
    !hasStrictZero &&
    (cmd === "watch" || (cmd === "check" && A.contains(rest, "--tui"))) &&
    !A.some(rest, (a) => a === "--help" || a === "-h") &&
    Tui.shouldLaunchTui({
      tui: true,
      json: A.contains(rest, "--json"),
      isTTY: process.stdout.isTTY === true,
    }) &&
    Exit.isSuccess(E.runSyncExit(Sh.validateCliTokens(av)));
  if (wantsTui) {
    const tuiTimeout = Sh.parseAuditTimeoutMs(
      flagVal(rest, "--audit-timeout-ms")
    );
    if (R.isFailure(tuiTimeout)) {
      process.stderr.write(`${cmd}: ${tuiTimeout.failure}\n`);
      return 1;
    }
    const host = await import("./tui-host.ts");
    return host.launchTui({
      watch: cmd === "watch",
      cwd: flagVal(rest, "--cwd") ?? ".",
      config: flagVal(rest, "--config"),
      cacheDir: flagVal(rest, "--cache-dir"),
      auditTimeoutMs: tuiTimeout.success,
    });
  }
  if (
    hasStrictZero &&
    (cmd === "formal" ||
      cmd === "realize" ||
      cmd === "trace-audit" ||
      cmd === "trace-diff" ||
      cmd === "mcp")
  ) {
    process.stderr.write(
      `${cmd}: --strict-zero is only supported on analyze, check, and witness analyze\n`
    );
    return 1;
  }
  if (cmd === "formal")
    return E.runPromise(
      runFormalCommand({ argv: rest, cwd: "." }).pipe(
        E.provide(NodeServices.layer)
      )
    );
  if (cmd === "realize") {
    const Rl = await import("@proofseam/core/realize/cli");
    return emit(await E.runPromiseExit(Rl.runCli(rest)), "realize");
  }
  if (cmd === "trace-audit") {
    const Rl = await import("@proofseam/core/realize/cli");
    return emit(await E.runPromiseExit(Rl.runCli([cmd, ...rest])), cmd);
  }
  if (cmd === "trace-diff") {
    const end = rest.indexOf("--");
    const head = end < 0 ? rest : rest.slice(0, end);
    const hasFlag = (name: string) =>
      A.some(head, (a) => a === name || T.startsWith(`${name}=`)(a));
    if (hasFlag("--config") && hasFlag("--known-violations")) {
      process.stderr.write(
        "trace-diff: --config cannot be combined with --known-violations\n"
      );
      return 1;
    }
    const Rl = await import("@proofseam/core/realize/cli");
    return withKnown(
      cmd,
      rest,
      (a) => Rl.runCli([cmd, ...a]),
      (result, file, args) =>
        file === undefined
          ? R.succeed(result)
          : Kv.applyTraceDiffKnownViolations({ result, file, args })
    );
  }
  if (cmd === "witness") {
    if (hasStrictZero) {
      const cleanArgs = strictZeroExt.success.args;
      const conflict = Sz.findWitnessStrictZeroConflict(cleanArgs);
      if (conflict !== undefined) {
        process.stderr.write(`witness: ${conflict}\n`);
        return 1;
      }
      const json = A.contains(cleanArgs, "--json");
      if (
        A.some(
          cleanArgs,
          (a) => a === "--help" || a === "-h" || a === "--version"
        )
      )
        return emit(
          await E.runPromiseExit(W.runCli(cleanArgs, true)),
          "witness"
        );
      const dirs = A.filter(
        cleanArgs,
        (a) => a === "--cwd" || T.startsWith("--cwd=")(a)
      );
      const dir = flagVal(cleanArgs, "--cwd");
      if (
        dirs.length > 1 ||
        (dirs.length === 1 &&
          (dir === undefined || dir === "" || T.startsWith("--")(dir)))
      ) {
        process.stderr.write("witness: expected one value for --cwd\n");
        return 1;
      }
      const cwd = dir ?? ".";
      const inspected = await E.runPromiseExit(
        Sz.inspectStrictZeroEnvironment(cwd)
      );
      if (Exit.isFailure(inspected))
        return emit(Exit.failCause(inspected.cause), "witness");
      const pre = inspected.value;
      if (pre.refusals.length > 0)
        return emitStrictZeroRefusal(
          "analyze",
          json,
          pre.refusals,
          pre.baseline,
          pre.identity
        );
      const ex = await E.runPromiseExit(W.runCli(cleanArgs, true));
      if (Exit.isFailure(ex)) return emit(ex, "witness");
      const after = R.try(() =>
        Sz.finishBaseline({ root: cwd, report: ex.value.analysis })
      );
      if (R.isFailure(after)) {
        process.stderr.write("witness: unable to inspect baseline\n");
        return 1;
      }
      const refusals = [...Sz.verifyWitnessResult(ex.value.analysis)];
      if (after.success.existed)
        refusals.push("Remove baseline entry under --strict-zero");
      if (json) {
        const parsed = Sh.decJson(ex.value.output);
        if (R.isFailure(parsed))
          refusals.push(
            "Malformed JSON output from witness analyze under --strict-zero"
          );
        else refusals.push(...Sz.verifyWitnessResult(parsed.success));
      }
      if (refusals.length > 0 || ex.value.exitCode !== 0) {
        const deduped = A.dedupe(
          refusals.length > 0
            ? refusals
            : [
                `witness analyze exited with status ${String(ex.value.exitCode)}`,
              ]
        );
        return emitStrictZeroRefusal(
          "analyze",
          json,
          deduped,
          after.success,
          pre.identity,
          ex.value.analysis
        );
      }
      return emit(
        Exit.succeed({
          output: json
            ? Sh.encJson({ ...ex.value.analysis, ...pre.identity })
            : `${ex.value.output}\n${Sz.describeConfig(pre.identity)}`,
          exitCode: 0,
        }),
        "witness"
      );
    }
    const code = rest[1] ?? "";
    if (
      rest[0] === "explain" &&
      rest.length === 2 &&
      !T.startsWith("-")(code)
    ) {
      const hit = B.explainCliDiagnostic(code);
      return emit(
        O.isSome(hit)
          ? Exit.succeed({ output: B.formatCliExplain(hit.value), exitCode: 0 })
          : Exit.fail(
              W.WitnessError.make({ message: `Unknown diagnostic: ${code}` })
            ),
        "witness"
      );
    }
    return withKnown(
      "witness",
      rest,
      (a) => W.runCli(a),
      (result, file, args) =>
        Kv.applyWitnessKnownViolations({
          result,
          json: A.contains(args, "--json"),
          ...(file === undefined ? {} : { file }),
        })
    );
  }
  if (cmd === "mcp" && rest.length === 0) return M.runMcpServer();
  return emit(
    await runCli(av).pipe(E.provide(NodeServices.layer), E.runPromiseExit),
    "proofseam"
  );
};
