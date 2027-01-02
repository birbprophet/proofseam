import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import { Argument, Command, Flag } from "effect/cli";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as T from "effect/String";

import * as B from "./boundary-gate.ts";
import { CACHE_USAGE, executeCache } from "./cache.ts";
import * as Cmd from "./cli-commands.ts";
import * as Sh from "./cli-shared.ts";
import * as Cov from "./coverage.ts";
import * as Env from "./env.ts";
import * as Kv from "./known-violations.ts";
import * as Lk from "./lock-command.ts";
import { runProfile } from "./profile.ts";
import { executeSeamRun, SEAM_RUN_USAGE } from "./seam-runner.ts";
import * as Sz from "./strict-zero.ts";
import * as Tui from "./tui.ts";
import { VERIFY_DEPS_USAGE, verifyDepFlags } from "./verify-deps.ts";

export const SUB_USAGES = new Map([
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
  ["seam-run", SEAM_RUN_USAGE],
  ["env", Env.ENV_USAGE],
  ["mcp", Sh.MCP_USAGE],
]);

export const BUILTINS = new Set(["help", "--help", "-h", ...SUB_USAGES.keys()]);

export const optS = (n: string) => Flag.String(n).pipe(Flag.optional);
export const boolF = (n: string) =>
  Flag.Boolean(n).pipe(Flag.withDefault(false));
const optA = (n: string) => Argument.String(n).pipe(Argument.optional);

export interface CliState {
  result?: Cmd.CliResult;
  helpPath?: ReadonlyArray<string>;
}

const put = (st: CliState, r: Cmd.CliResult) =>
  E.sync(() => {
    st.result = r;
  });
const tap = (st: CliState) => (r: Cmd.CliResult) => put(st, r);

const buildSimpleSubcommands = (input: {
  readonly st: CliState;
  readonly usage: string;
  readonly strict: boolean;
}) => {
  const { st, usage, strict } = input;
  const g = O.getOrUndefined;
  return [
    Command.make("help", {}, () => put(st, { output: usage, exitCode: 0 })),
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
      "seam-run",
      {
        manifest: optS("manifest"),
        cwd: optS("cwd"),
        baseDir: optS("base-dir"),
        changed: Flag.String("changed").pipe(Flag.atLeast(0)),
        cacheDir: optS("cache-dir"),
        jobs: optS("jobs"),
        seamTimeoutMs: optS("seam-timeout-ms"),
        totalTimeoutMs: optS("total-timeout-ms"),
        full: boolF("full"),
        noCache: boolF("no-cache"),
        json: boolF("json"),
      },
      (c) => executeSeamRun(c).pipe(E.tap(tap(st)))
    ),
  ];
};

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
  baseline: Sz.StrictBaseline,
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

const maybeLaunchTui = async (input: {
  readonly av: ReadonlyArray<string>;
  readonly cmd: string | undefined;
  readonly rest: ReadonlyArray<string>;
  readonly hasStrictZero: boolean;
}): Promise<number | undefined> => {
  const { av, cmd, rest, hasStrictZero } = input;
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
  if (!wantsTui) return undefined;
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
};

const finishStrictZeroWitness = async (input: {
  readonly cleanArgs: ReadonlyArray<string>;
  readonly cwd: string;
  readonly json: boolean;
  readonly pre: Sz.StrictSnapshot;
}): Promise<number> => {
  const { cleanArgs, cwd, json, pre } = input;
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
        : [`witness analyze exited with status ${String(ex.value.exitCode)}`]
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
};

const runNormalWitness = async (
  rest: ReadonlyArray<string>
): Promise<number> => {
  const code = rest[1] ?? "";
  if (rest[0] === "explain" && rest.length === 2 && !T.startsWith("-")(code)) {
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
};

export const cliIndexOps = {
  buildSimpleSubcommands,
  emit,
  withKnown,
  flagVal,
  maybeLaunchTui,
  finishStrictZeroWitness,
  runNormalWitness,
};
