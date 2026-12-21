import { NodeServices } from "@effect/platform-node";
import { runFormalCli } from "@milkenjoyer/formal/cli";
import * as R from "@proofseam/core/realize/cli";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import { Argument, CliError, CliOutput, Command, Flag } from "effect/cli";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Layer from "effect/Layer";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  encodeAnalyzeReport,
  renderAnalyzeReport,
  runAnalyzeReport,
} from "./analyze.ts";
import * as B from "./boundary-gate.ts";
import { CACHE_USAGE, executeCache } from "./cache.ts";
import { encCheck, renderCheck, runCheck } from "./cli-check.ts";
import { type CliResult, executeGate, executeVerify } from "./cli-commands.ts";
import {
  ANALYZE_USAGE,
  CHECK_USAGE,
  GATE_USAGE,
  MCP_USAGE,
  VERIFY_USAGE,
} from "./cli-shared.ts";
import {
  cliErrMessage,
  fail as failObj,
  ProofseamCliError,
  validateCliTokens,
} from "./cli-shared.ts";
import { type CliServices, cliTerminalLayer } from "./cli-shared.ts";
import {
  applyTraceDiffKnownViolations,
  applyWitnessKnownViolations,
  extractKnownViolationsFlag,
} from "./known-violations.ts";
import * as M from "./mcp.ts";

export {
  AnalyzeCliError,
  AnalyzeCodeGroup,
  AnalyzeErrorKind,
  AnalyzeFinding,
  AnalyzeFix,
  AnalyzeMode,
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
export type { AnalyzeBaselineSummary, AnalyzeOptions } from "./analyze.ts";
export {
  callMcpTool,
  handleMcpLine,
  handleMcpMessage,
  MCP_PROTOCOL_VERSION,
  MCP_TOOLS,
  runMcpServer,
} from "./mcp.ts";
export type {
  JsonRpcResponse,
  McpToolCallResult,
  McpToolDefinition,
} from "./mcp.ts";
export {
  CLI_DIAGNOSTIC_CODES,
  evaluateBoundaryGate,
  explainCliDiagnostic,
  formatCliExplain,
} from "./boundary-gate.ts";
export {
  CACHE_USAGE,
  CacheAction,
  CacheReport,
  cacheEntryPath,
} from "./cache.ts";
export { computeKey, computeMerkleCacheEntryHash } from "./cache.ts";
export { decodeMerkleCacheKey, decodeMerkleCacheKeyInput } from "./cache.ts";
export {
  decodeVerificationReceipt,
  DEFAULT_MERKLE_CACHE_DIR,
} from "./cache.ts";
export { formatMerkleDagError, getCachedReceipt } from "./cache.ts";
export {
  MERKLE_CACHE_ENTRY_SCHEMA_VERSION,
  MerkleCacheInvalidReason,
} from "./cache.ts";
export { MerkleCacheKeyInput, MerkleCacheLookupResult } from "./cache.ts";
export { MerkleCacheStoreError, MerkleCacheStoreErrorCode } from "./cache.ts";
export { MerkleCacheVerifyResult, MerkleReceiptCacheEntry } from "./cache.ts";
export { putCachedReceipt, verifyCachedReceipt } from "./cache.ts";
export type {
  LookupCachedReceiptInput,
  PutCachedReceiptInput,
} from "./cache.ts";
export type { PutCachedReceiptResult } from "./cache.ts";
export {
  ANALYZE_USAGE,
  CHECK_USAGE,
  GATE_USAGE,
  MCP_USAGE,
  VERIFY_USAGE,
} from "./cli-shared.ts";
export { CheckReport, GateError, GateName, GateReport } from "./cli-shared.ts";
export { ProofseamCliError, Tier, TierOutcome, TIERS } from "./cli-shared.ts";
export {
  leanLibRoots,
  loadConfig,
  renderCheck,
  runCheck,
} from "./cli-check.ts";
export type { CliServices } from "./cli-shared.ts";
export type { LoadedConfig, RunCheckInput } from "./cli-check.ts";
export type { CliResult } from "./cli-commands.ts";

const fail = (code: ProofseamCliError["code"], message: string) =>
  failObj({ code, message });

export const packageName = "@proofseam/cli";

export const USAGE = `proofseam <command> [...args]

Commands:
  check [--cwd DIR] [--config PATH] [--json]  run every enabled tier
  analyze [--cwd DIR] [--preview] [--fix] [--dry-run] [--baseline init|update] [--json]  scan, fix, and ratchet seam diagnostics
  formal [--gpu] [--mutate]                  delegate to @milkenjoyer/formal
  realize audit|verify|trace-* ...           delegate to proofseam-realize
  trace-diff --ref-* ... --port-* ...        lockstep trace diff (realize trace-diff)
  trace-audit --manifest PATH [RECEIPT...]   trace seam receipt gate
  witness ...                                delegate to proofseam-witness
  verify MODULE [--project DIR] ...          kernel-check a Lean module
  gate anti-theater|transcript|quorum|boundary ...  validate a contract/boundary gate
  gate stateful-drift [INPUT] [--known-violations FILE]  check persisted states or bounded event traces
  cache key|put|get|verify ...               Merkle content-hash receipt cache
  mcp                                        run MCP JSON-RPC 2.0 diagnostics server on stdio
  help                                       print this help

check reads proofseam.json when present. Without it, formal runs when
formal/specs.json or specs.json exists and verifier runs when
lean/lakefile.toml exists; realize and witness run only when declared.
Exit 0 on success, 1 on usage, IO, or config error, 2 on a failed tier.
trace-diff and trace-audit exit 1 on a non-equivalent verdict or refused seam.`;

const usageFor = (sub: string | undefined): string => {
  switch (sub ?? "") {
    case "check":
      return CHECK_USAGE;
    case "analyze":
      return ANALYZE_USAGE;
    case "verify":
      return VERIFY_USAGE;
    case "gate":
      return GATE_USAGE;
    case "cache":
      return CACHE_USAGE;
    case "mcp":
      return MCP_USAGE;
    default:
      return USAGE;
  }
};

interface CliDispatchState {
  result?: CliResult;
  helpPath?: ReadonlyArray<string>;
}

const tapResult = (state: CliDispatchState) => (r: CliResult) =>
  E.sync(() => {
    state.result = r;
  });

export const runCli = E.fn("Proofseam.runCli")(function* (
  av: ReadonlyArray<string>
): E.fn.Return<CliResult, ProofseamCliError, CliServices> {
  if (av.length === 0) return yield* fail("usage", `Missing command\n${USAGE}`);
  if (av.length === 1 && av[0] === "--version")
    return { output: "1.0.2", exitCode: 0 };
  const first = av[0] ?? "";
  if (
    ![
      "help",
      "--help",
      "-h",
      "check",
      "analyze",
      "verify",
      "gate",
      "cache",
      "mcp",
    ].includes(first)
  )
    return yield* fail("usage", `Unknown command: ${first}\n${USAGE}`);
  const tokens = yield* validateCliTokens(av);
  const state: CliDispatchState = {};
  const helpCmd = Command.make("help", {}, () =>
    E.sync(() => {
      state.result = { output: USAGE, exitCode: 0 };
    })
  );
  const checkCmd = Command.make(
    "check",
    {
      cwd: Flag.String("cwd").pipe(Flag.optional),
      config: Flag.String("config").pipe(Flag.optional),
      json: Flag.Boolean("json").pipe(Flag.withDefault(false)),
    },
    (cfg) =>
      E.gen(function* () {
        const report = yield* runCheck({
          cwd: Option.getOrUndefined(cfg.cwd) ?? ".",
          config: Option.getOrUndefined(cfg.config),
        });
        const output = cfg.json
          ? yield* encCheck(report).pipe(
              E.mapError((e) => fail("encode", String(e)))
            )
          : renderCheck(report);
        state.result = {
          output,
          exitCode: report.ok ? 0 : 2,
          check: report,
        };
      })
  );
  const verifyCmd = Command.make(
    "verify",
    {
      moduleName: Argument.String("module").pipe(Argument.optional),
      project: Flag.String("project").pipe(Flag.optional),
      source: Flag.String("source").pipe(Flag.optional),
      cwd: Flag.String("cwd").pipe(Flag.optional),
      sandbox: Flag.String("sandbox").pipe(Flag.optional),
      specHash: Flag.String("spec-hash").pipe(Flag.optional),
      show: Flag.Boolean("show").pipe(Flag.withDefault(false)),
      theorem: Flag.String("theorem").pipe(Flag.atLeast(0)),
      json: Flag.Boolean("json").pipe(Flag.withDefault(false)),
    },
    (cfg) => executeVerify(cfg).pipe(E.tap(tapResult(state)))
  );
  const gateCmd = Command.make(
    "gate",
    {
      name: Argument.String("gate").pipe(Argument.optional),
      inputArg: Argument.String("input").pipe(Argument.optional),
      inputFlag: Flag.String("input").pipe(Flag.optional),
      knownViolations: Flag.String("known-violations").pipe(Flag.optional),
      json: Flag.Boolean("json").pipe(Flag.withDefault(false)),
    },
    (cfg) => executeGate(cfg).pipe(E.tap(tapResult(state)))
  );
  const cacheCmd = Command.make(
    "cache",
    {
      action: Argument.String("action").pipe(Argument.optional),
      inputArg: Argument.String("input").pipe(Argument.optional),
      inputFlag: Flag.String("input").pipe(Flag.optional),
      key: Flag.String("key").pipe(Flag.optional),
      dag: Flag.String("dag").pipe(Flag.optional),
      cacheKey: Flag.String("cache-key").pipe(Flag.optional),
      receipt: Flag.String("receipt").pipe(Flag.optional),
      cacheDir: Flag.String("cache-dir").pipe(Flag.optional),
      json: Flag.Boolean("json").pipe(Flag.withDefault(false)),
    },
    (cfg) => executeCache(cfg).pipe(E.tap(tapResult(state)))
  );
  const analyzeCmd = Command.make(
    "analyze",
    {
      cwd: Flag.String("cwd").pipe(Flag.optional),
      preview: Flag.Boolean("preview").pipe(Flag.withDefault(false)),
      fix: Flag.Boolean("fix").pipe(Flag.withDefault(false)),
      dryRun: Flag.Boolean("dry-run").pipe(Flag.withDefault(false)),
      baseline: Flag.String("baseline").pipe(Flag.optional),
      json: Flag.Boolean("json").pipe(Flag.withDefault(false)),
    },
    (cfg) =>
      E.gen(function* () {
        const bmRaw = Option.getOrUndefined(cfg.baseline);
        if (bmRaw !== undefined && bmRaw !== "init" && bmRaw !== "update")
          return yield* fail("usage", `Invalid --baseline: ${bmRaw}`);
        const ran = yield* runAnalyzeReport({
          cwd: Option.getOrUndefined(cfg.cwd) ?? ".",
          preview: cfg.preview,
          fix: cfg.fix,
          dryRun: cfg.dryRun,
          baselineMode: bmRaw,
        }).pipe(
          E.mapError((e) => {
            const code: ProofseamCliError["code"] =
              e.code === "usage" || e.code === "io" || e.code === "config"
                ? e.code
                : "schema";
            return fail(code, e.message);
          })
        );
        const output = cfg.json
          ? yield* encodeAnalyzeReport(ran.report).pipe(
              E.mapError((e) => fail("encode", e.message))
            )
          : renderAnalyzeReport(ran.report);
        state.result = {
          output,
          exitCode: ran.exitCode,
          analyze: ran.report,
        };
      })
  );
  const mcpCmd = Command.make("mcp", {}, () =>
    E.sync(() => {
      state.result = { output: MCP_USAGE, exitCode: 0 };
    })
  );
  const rootCmd = Command.make("proofseam").pipe(
    Command.withSubcommands([
      helpCmd,
      checkCmd,
      analyzeCmd,
      verifyCmd,
      gateCmd,
      cacheCmd,
      mcpCmd,
    ])
  );
  yield* E.scoped(
    E.gen(function* () {
      const termServices = yield* Layer.build(cliTerminalLayer);
      yield* Command.runWith(rootCmd, {
        version: "1.0.2",
        renderErrors: false,
      })(tokens).pipe(
        E.provideService(CliOutput.Presenter, {
          present: (event) =>
            E.sync(() => {
              if (event._tag === "Help" && event.reason === "Requested")
                state.helpPath = event.commandPath;
            }),
        }),
        E.provide(termServices)
      );
    })
  ).pipe(
    E.mapError((e) => {
      if (S.is(ProofseamCliError)(e)) return e;
      if (CliError.isCliError(e)) return fail("usage", cliErrMessage(e));
      return fail("usage", String(e));
    })
  );
  if (state.helpPath !== undefined)
    return { output: usageFor(state.helpPath[1]), exitCode: 0 };
  if (state.result === undefined)
    return yield* fail("usage", `Missing command\n${USAGE}`);
  return state.result;
});

type Emit = (
  exit: Exit.Exit<
    { readonly output: string; readonly exitCode: number },
    unknown
  >,
  label: string
) => number;

const emit: Emit = (exit, label) => {
  if (Exit.isSuccess(exit)) {
    const { output, exitCode } = exit.value;
    process.stdout.write(`${output}\n`);
    return exitCode;
  }
  process.stderr.write(`${label}: ${String(Cause.squash(exit.cause))}\n`);
  return 1;
};

const runFormal = (rest: ReadonlyArray<string>) =>
  E.acquireUseRelease(
    E.sync(() => {
      const code = process.exitCode;
      process.exitCode = 0;
      return code;
    }),
    () =>
      E.map(
        E.promise(() => runFormalCli(rest)),
        () => Number(process.exitCode)
      ),
    (code) =>
      E.sync(() => {
        process.exitCode = code;
      })
  );

export const main = async (av: ReadonlyArray<string>): Promise<number> => {
  const [command, ...rest] = av;
  if (command === "formal") return E.runPromise(runFormal(rest));
  if (command === "realize")
    return emit(await E.runPromiseExit(R.runCli(rest)), "realize");
  if (command === "trace-diff" || command === "trace-audit") {
    if (command !== "trace-diff")
      return emit(
        await E.runPromiseExit(R.runCli([command, ...rest])),
        command
      );
    const extracted = extractKnownViolationsFlag(rest);
    if (Result.isFailure(extracted)) {
      process.stderr.write(`trace-diff: ${extracted.failure}\n`);
      return 1;
    }
    const exit = await E.runPromiseExit(
      R.runCli([command, ...extracted.success.args])
    );
    if (Exit.isFailure(exit)) return emit(exit, command);
    if (extracted.success.file === undefined) return emit(exit, command);
    const applied = applyTraceDiffKnownViolations({
      result: exit.value,
      file: extracted.success.file,
      args: extracted.success.args,
    });
    if (Result.isFailure(applied)) {
      process.stderr.write(`trace-diff: ${applied.failure.message}\n`);
      return 1;
    }
    return emit(Exit.succeed(applied.success), command);
  }
  if (command === "witness") {
    const code = rest[1] ?? "";
    if (
      rest[0] === "explain" &&
      rest.length === 2 &&
      !Str.startsWith("-")(code)
    ) {
      const hit = B.explainCliDiagnostic(code);
      return emit(
        Option.isSome(hit)
          ? Exit.succeed({ output: B.formatCliExplain(hit.value), exitCode: 0 })
          : Exit.fail(
              W.WitnessError.make({ message: `Unknown diagnostic: ${code}` })
            ),
        "witness"
      );
    }
    const extracted = extractKnownViolationsFlag(rest);
    if (Result.isFailure(extracted)) {
      process.stderr.write(`witness: ${extracted.failure}\n`);
      return 1;
    }
    const exit = await E.runPromiseExit(W.runCli(extracted.success.args));
    if (Exit.isFailure(exit)) return emit(exit, "witness");
    const applied = applyWitnessKnownViolations({
      result: exit.value,
      json: A.contains(extracted.success.args, "--json"),
      ...(extracted.success.file === undefined
        ? {}
        : { file: extracted.success.file }),
    });
    if (Result.isFailure(applied)) {
      process.stderr.write(`witness: ${applied.failure.message}\n`);
      return 1;
    }
    return emit(Exit.succeed(applied.success), "witness");
  }
  if (command === "mcp" && rest.length === 0) return M.runMcpServer();
  return emit(
    await runCli(av).pipe(E.provide(NodeServices.layer), E.runPromiseExit),
    "proofseam"
  );
};
