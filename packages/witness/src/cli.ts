#!/usr/bin/env node
import * as p from "node:path";

import { NodeServices } from "@effect/platform-node";
import * as C from "@proofseam/contract";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import { Argument, CliError, CliOutput, Command, Flag } from "effect/cli";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Layer from "effect/Layer";
import * as Option from "effect/Option";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as W from "./index.ts";

const HELP = `proofseam-witness BASE HEAD [--project DIR] [--lean-path PATH] [--spec-root PREFIX] [--timeout MS] [--json] [--gate]
  [--pr-title TEXT] [--pr-body TEXT] or --immutability [--theorem NAME]
proofseam-witness analyze [--cwd DIR] [--preview | --baseline init|update]
proofseam-witness explain CODE

Use --base PATH and --head PATH in place of positional paths.
Exit 0 on success, 1 on error, 2 on a blocked gate or failed analysis.`;

const VALUE_FLAGS = new Set(
  Str.split(" ")(
    "--base --head --project --pr-title --pr-body --lean-path --theorem --spec-root --baseline --cwd --timeout"
  )
);
const BOOL_FLAGS = new Set(
  Str.split(" ")(
    "--json --gate --immutability --preview --baseline-init --baseline-update"
  )
);
const FREE_FLAGS = new Set(["--pr-title", "--pr-body"]);

const fail = (message: string) => W.WitnessError.make({ message });
const encW = S.encodeEffect(S.fromJsonString(W.WitnessReport));
const encI = S.encodeEffect(S.fromJsonString(W.StatementImmutabilityReport));
const toJ = <X>(f: (x: X) => E.Effect<string, S.SchemaError>, r: X) =>
  f(r).pipe(E.mapError((e) => fail(String(e))));
const fmtI = (r: W.StatementImmutabilityReport) => {
  const hd = `### Proofseam Statement Immutability: \`${r.immutable ? "IMMUTABLE" : "VIOLATED"}\` (${r.immutable ? "PASS" : "BLOCK"})\nMode: \`${r.mode}\` | Toolchain: \`${r.toolchain}\` | Checked: \`${String(r.checkedCount)}\` | Elapsed: \`${String(r.durationMs)}ms\``;
  if (r.violations.length === 0)
    return `${hd}\n\nAll base theorem hashes match.`;
  const row = (v: W.TheoremHashEntry) =>
    `| \`${v.name}\` | \`${v.status}\` | \`${v.baseHash ?? "-"}\` | \`${v.headHash ?? "-"}\` |`;
  return `${hd}\n\n| Theorem | Status | Base Hash | Head Hash |\n| --- | --- | --- | --- |\n${A.join(A.map(r.violations, row), "\n")}`;
};

export interface CliResult {
  readonly output: string;
  readonly exitCode: number;
  readonly report?: W.WitnessReport | undefined;
  readonly immutReport?: W.StatementImmutabilityReport | undefined;
}

const parseTimeout = (raw?: string): number | string | undefined => {
  if (raw === undefined) return undefined;
  if (!/^[1-9]\d*$/.test(raw)) return raw;
  const n = Number(raw);
  return Number.isSafeInteger(n) && n > 0 && n <= W.MAX_TIMEOUT_MS ? n : raw;
};

const normalizeArgv = (
  av: ReadonlyArray<string>
): E.Effect<ReadonlyArray<string>, W.WitnessError> => {
  const out: Array<string> = [];
  for (let i = 0; i < av.length; i += 1) {
    const a = av[i] ?? "";
    if (a === "--") {
      out.push(...av.slice(i));
      break;
    }
    if (
      a !== "-h" &&
      a.length > 1 &&
      Str.startsWith("-")(a) &&
      !Str.startsWith("--")(a)
    )
      return E.fail(fail(`Unknown: ${a}`));
    if (Str.startsWith("--")(a)) {
      const eq = Str.indexOf("=")(a);
      if (eq._tag === "Some") {
        const k = Str.slice(0, eq.value)(a);
        const v = Str.slice(eq.value + 1)(a);
        if (!VALUE_FLAGS.has(k) || BOOL_FLAGS.has(k))
          return E.fail(fail(`Unknown: ${a}`));
        if (v === "" && !FREE_FLAGS.has(k) && k !== "--spec-root")
          return E.fail(fail(`Unknown: ${a}`));
        out.push(a);
        continue;
      }
      if (VALUE_FLAGS.has(a)) {
        const nx = av[i + 1];
        if (nx === undefined) return E.fail(fail(`Unknown: ${a}`));
        const free = FREE_FLAGS.has(a);
        if (!free && Str.startsWith("--")(nx))
          return E.fail(fail(`Unknown: ${a}`));
        if (!free && a !== "--spec-root" && nx === "")
          return E.fail(fail(`Unknown: ${a}`));
        if (free || (Str.startsWith("-")(nx) && !Str.startsWith("--")(nx))) {
          out.push(`${a}=${nx}`);
          i += 1;
          continue;
        }
        out.push(a, nx);
        i += 1;
        continue;
      }
      if (a !== "--help" && a !== "--version" && !BOOL_FLAGS.has(a))
        return E.fail(fail(`Unknown: ${a}`));
    }
    out.push(a);
  }
  return E.succeed(out);
};

const SHARED_FLAGS = {
  base: Flag.String("base").pipe(Flag.optional),
  head: Flag.String("head").pipe(Flag.optional),
  project: Flag.String("project").pipe(Flag.optional),
  prTitle: Flag.String("pr-title").pipe(Flag.optional),
  prBody: Flag.String("pr-body").pipe(Flag.optional),
  leanPath: Flag.String("lean-path").pipe(Flag.atLeast(0)),
  theorem: Flag.String("theorem").pipe(Flag.atLeast(0)),
  specRoot: Flag.String("spec-root").pipe(Flag.atLeast(0)),
  baseline: Flag.String("baseline").pipe(Flag.optional),
  cwd: Flag.String("cwd").pipe(Flag.optional),
  timeout: Flag.String("timeout").pipe(Flag.optional),
  json: Flag.Boolean("json").pipe(Flag.withDefault(false)),
  gate: Flag.Boolean("gate").pipe(Flag.withDefault(false)),
  immutability: Flag.Boolean("immutability").pipe(Flag.withDefault(false)),
  preview: Flag.Boolean("preview").pipe(Flag.withDefault(false)),
  baselineInit: Flag.Boolean("baseline-init").pipe(Flag.withDefault(false)),
  baselineUpdate: Flag.Boolean("baseline-update").pipe(Flag.withDefault(false)),
} as const;

const cliErrorText = (e: CliError.CliError): string => {
  if (e._tag === "ShowHelp" && e.errors.length > 0)
    return e.errors[0]?.message ?? e.message;
  return e.message;
};

interface WitnessRunState {
  result?: CliResult;
  helpRequested: boolean;
  versionRequested?: string;
}

export const runCli = E.fn("Witness.runCli")(function* (
  av: ReadonlyArray<string>
): E.fn.Return<CliResult, W.WitnessError> {
  const norm = yield* normalizeArgv(av);
  const state: WitnessRunState = {
    helpRequested: false,
  };

  const rootParent = Command.make("proofseam-witness", {
    baseArg: Argument.String("base").pipe(Argument.optional),
    headArg: Argument.String("head").pipe(Argument.optional),
  }).pipe(Command.withSharedFlags(SHARED_FLAGS));

  const explainCmd = Command.make(
    "explain",
    {
      code: Argument.String("code").pipe(Argument.optional),
    },
    (cfg) =>
      E.gen(function* () {
        const code = Option.getOrUndefined(cfg.code);
        const rec = code ? C.explainDiagnostic(code) : undefined;
        if (!rec || rec._tag === "None")
          return yield* fail(`Unknown diagnostic: ${code ?? ""}`);
        state.result = { output: C.formatExplain(rec.value), exitCode: 0 };
      })
  );

  const analyzeCmd = Command.make("analyze", {}, () =>
    E.gen(function* () {
      const f = yield* rootParent;
      const bmOpt = Option.getOrUndefined(f.baseline);
      const count =
        Number(bmOpt !== undefined) +
        Number(f.baselineInit) +
        Number(f.baselineUpdate);
      if (count > 1) return yield* fail("Unknown: --baseline");
      let bm = bmOpt;
      if (bm === undefined && f.baselineInit) bm = "init";
      else if (bm === undefined && f.baselineUpdate) bm = "update";
      if (bm !== undefined && bm !== "init" && bm !== "update")
        return yield* fail(`Invalid --baseline: ${bm}`);
      const operation = yield* W.resolveAnalyzeOperation({
        preview: f.preview,
        baselineMode: bm,
      }).pipe(E.mapError((e) => fail(e.message)));
      state.result = yield* W.runAnalyze({
        cwd: Option.getOrUndefined(f.cwd) ?? ".",
        operation,
      }).pipe(E.mapError((e) => fail(String(e))));
    })
  );

  const rootCmd = rootParent.pipe(
    Command.withHandler((cfg) =>
      E.gen(function* () {
        const timeoutMs = parseTimeout(Option.getOrUndefined(cfg.timeout));
        if (typeof timeoutMs === "string")
          return yield* fail(`Invalid --timeout: ${timeoutMs}`);
        const badRoot = W.invalidSpecRoot(cfg.specRoot);
        if (badRoot !== undefined)
          return yield* fail(`Invalid --spec-root: ${badRoot}`);
        const basePath =
          Option.getOrUndefined(cfg.base) ?? Option.getOrUndefined(cfg.baseArg);
        const headPath =
          Option.getOrUndefined(cfg.head) ?? Option.getOrUndefined(cfg.headArg);
        if (!basePath || !headPath) return yield* fail("Need --base --head");
        const lps = A.flatMap(cfg.leanPath, (v) =>
          A.filter(Str.split(p.delimiter)(v), Boolean)
        );
        const thms = A.flatMap(cfg.theorem, (v) =>
          A.filter(Str.split(",")(v), Boolean)
        );
        if (cfg.theorem.length > 0 && thms.length === 0)
          return yield* fail("Invalid --theorem");
        const req = {
          basePath,
          headPath,
          projectDir: Option.getOrUndefined(cfg.project),
          leanPaths: lps.length > 0 ? lps : undefined,
          specRoots: cfg.specRoot.length > 0 ? cfg.specRoot : undefined,
          prTitle: Option.getOrUndefined(cfg.prTitle),
          prBody: Option.getOrUndefined(cfg.prBody),
          timeoutMs,
        };
        if (cfg.immutability) {
          const t = thms.length > 0 ? thms : undefined;
          const r = yield* W.verifyStatementImmutability({
            ...req,
            theorems: t,
          });
          const output = cfg.json ? yield* toJ(encI, r) : fmtI(r);
          state.result = {
            immutReport: r,
            output,
            exitCode: cfg.gate && !r.immutable ? 2 : 0,
          };
          return;
        }
        const report = yield* W.diffLeanSpecs(req);
        const output = cfg.json
          ? yield* toJ(encW, report)
          : W.renderPrReport(report);
        state.result = {
          report,
          output,
          exitCode: cfg.gate && report.blocking ? 2 : 0,
        };
      })
    ),
    Command.withSubcommands([analyzeCmd, explainCmd])
  );

  yield* E.scoped(
    E.gen(function* () {
      const services = yield* Layer.build(NodeServices.layer);
      yield* Command.runWith(rootCmd, {
        version: "1.0.0",
        renderErrors: false,
      })(norm).pipe(
        E.provideService(CliOutput.Presenter, {
          present: (event) =>
            E.sync(() => {
              if (event._tag === "Help" && event.reason === "Requested")
                state.helpRequested = true;
              else if (event._tag === "Version")
                state.versionRequested = event.version;
            }),
        }),
        E.provide(services)
      );
    })
  ).pipe(
    E.mapError((e) => {
      if (S.is(W.WitnessError)(e)) return e;
      if (CliError.isCliError(e)) return fail(`Unknown: ${cliErrorText(e)}`);
      return fail(String(e));
    })
  );

  if (state.versionRequested !== undefined)
    return { exitCode: 0, output: state.versionRequested };
  if (state.helpRequested) return { exitCode: 0, output: HELP };
  if (state.result === undefined) return yield* fail("Need --base --head");
  return state.result;
});

if (import.meta.main) {
  const ex = await E.runPromiseExit(runCli(process.argv.slice(2)));
  const ok = Exit.isSuccess(ex);
  const em = ok ? "" : String(Cause.squash(ex.cause));
  const out = ok ? `${ex.value.output}\n` : `witness: ${em}\n`;
  (ok ? process.stdout : process.stderr).write(out);
  process.exitCode = ok ? ex.value.exitCode : 1;
}
