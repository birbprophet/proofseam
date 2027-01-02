import { NodeServices } from "@effect/platform-node";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import { CliError, CliOutput, Command, Flag } from "effect/cli";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Layer from "effect/Layer";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import * as Az from "./analyze.ts";
import * as Ch from "./cli-check.ts";
import * as Cmd from "./cli-commands.ts";
import * as Sh from "./cli-shared.ts";
import * as Cov from "./coverage.ts";
import { runFormalCommand } from "./formal-runner.ts";
import {
  boolF,
  BUILTINS,
  cliIndexOps,
  type CliState,
  optS,
  SUB_USAGES,
} from "./index-helpers.ts";
import * as Kv from "./known-violations.ts";
import * as M from "./mcp.ts";
import * as Sz from "./strict-zero.ts";

export * from "./index-exports.ts";

const {
  buildSimpleSubcommands,
  emit,
  withKnown,
  flagVal,
  maybeLaunchTui,
  finishStrictZeroWitness,
  runNormalWitness,
} = cliIndexOps;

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
  gate anti-theater|transcript|quorum|boundary|immutability|contract-lock|coverage-drop|seam-manifest|decision-lock|planted-fault|zero-magic-constant|refinement-precondition|adversarial-revert-cost|host-premise-witness|env-binding|test-receipt-integrity|cache-scope-key|config-parity|targeted-mutation|mutation-uniqueness|arch-seams ...  validate a contract/boundary gate
  gate stateful-drift [INPUT] [--known-violations FILE]  check persisted states or bounded event traces
  lock [WORKFLOW]... [--check|--update] ...  write, update, or check a contract-lock manifest
  cache key|put|get|verify ...               Merkle content-hash receipt cache
  seam-run [--manifest PATH] [--cwd DIR] [--base-dir DIR] [--changed PATH]... [--jobs N] [--json]  incremental symbol-anchored parallel seam runner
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
  const st: CliState = {};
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
      ...buildSimpleSubcommands({ st, usage: USAGE, strict }),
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

export const main = async (av: ReadonlyArray<string>): Promise<number> => {
  const [cmd, ...rest] = av;
  const strictZeroExt = Sz.extractStrictZeroFlag(rest);
  if (R.isFailure(strictZeroExt)) {
    process.stderr.write(`${cmd ?? "proofseam"}: ${strictZeroExt.failure}\n`);
    return 1;
  }
  const hasStrictZero = strictZeroExt.success.enabled;
  const tuiExit = await maybeLaunchTui({ av, cmd, rest, hasStrictZero });
  if (tuiExit !== undefined) return tuiExit;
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
      return finishStrictZeroWitness({
        cleanArgs,
        cwd,
        json,
        pre: inspected.value,
      });
    }
    return runNormalWitness(rest);
  }
  if (cmd === "mcp" && rest.length === 0) return M.runMcpServer();
  return emit(
    await runCli(av).pipe(E.provide(NodeServices.layer), E.runPromiseExit),
    "proofseam"
  );
};
