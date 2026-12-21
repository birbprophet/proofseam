import * as fs from "node:fs";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import * as A from "effect/Array";
import { Argument, CliError, CliOutput, Command, Flag } from "effect/cli";
import * as E from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Option from "effect/Option";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Scope from "effect/Scope";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { auditRustCrate, CrateAuditReport } from "./crate-audit.ts";
import { writeAtomicFile } from "./proc.ts";
import { runCrateRustRealization } from "./rust-crate-exec.ts";
import { LeancheckerReplayReport } from "./rust-crate-lean.ts";
import { CrateRealizationStage } from "./rust-crate-prepare.ts";
import { CrateDiagnostic } from "./rust-diagnostics.ts";
import { ToolchainProvenance } from "./rust-toolchain.ts";
import {
  auditTraceSeamCoverage,
  formatTraceAuditMarkdown,
  formatTraceAuditText,
  formatTraceDiffMarkdown,
  formatTraceDiffText,
} from "./trace-audit.ts";
import {
  diffTraceDetailed,
  hashEntrypointFile,
  parseTraceJsonl,
  runTraceCommand,
  type TraceSideSteps,
} from "./trace-diff.ts";

export class RealizeCliError extends S.TaggedError<
  RealizeCliError,
  { readonly brand: unique symbol }
>()("RealizeCliError", {
  code: S.Literals(["usage", "io", "config", "audit", "encode", "trace"]),
  message: S.String,
}) {}

const fail = (code: RealizeCliError["code"], message: string) =>
  RealizeCliError.make({ code, message });

export const USAGE = `proofseam-realize audit [CRATE_DIR] [--trim-workspace] [--exclude-cfg-test] [--json | --markdown] [--gate]
  [--config PATH] [--cwd DIR] [--allow-external]
proofseam-realize verify WORKSPACE_DIR --request PATH [--trim-workspace] [--exclude-cfg-test] [--json | --markdown] [--gate]
  [--config PATH] [--cwd DIR]
audit runs a static no_std crate audit with no Lean, Charon, or Aeneas toolchain.
Without CRATE_DIR, audit checks every realize.crates entry in proofseam.json.
CRATE_DIR must stay inside --cwd with no symlinked path components unless --allow-external is set.
proofseam-realize trace-diff (--ref-trace PATH | --ref-cmd CMD) (--port-trace PATH | --port-cmd CMD) ...
proofseam-realize trace-audit --manifest PATH [RECEIPT...] [--cwd DIR] [--json | --markdown]
Exit 0 on success, 1 on usage, IO, or config error, 2 on a blocked gate.
trace-diff and trace-audit exit 1 on a non-equivalent verdict or a refused seam.`;

export const TRACE_DIFF_USAGE = `proofseam-realize trace-diff (--ref-trace PATH | --ref-cmd CMD) (--port-trace PATH | --port-cmd CMD)
  [--seam ID] [--ref-entry PATH] [--port-entry PATH] [--negative-control-trace PATH | --negative-control-cmd CMD]
  [--negative-control-entry PATH] [--tolerance exact|ulp:N|abs:E] [--float32]
  [--field-tolerance PREFIX=SPEC,...] [--min-ticks N] [--max-ticks N] [--seed S] [--timeout-ms N]
  [--out-receipt PATH] [--out-vector PATH] [--cwd DIR] [--json | --markdown]
Steps both traces in lockstep and compares actions, then state, then events at every tick.
Traces are JSONL: one {"tick","state","actions"?,"events"?} object per line.
CMD runs without a shell; its stdout must be a JSONL trace. --seed and --max-ticks reach
commands as PROOFSEAM_TRACE_SEED and PROOFSEAM_TRACE_MAX_TICKS.
--ref-entry and --port-entry bind the receipt to entrypoint file digests for trace-audit.
The failing vector records minimal differing state key paths and the preceding action.
An optional negative control must diverge; otherwise the check fails with VACUOUS_CHECK and exit 1.
--negative-control is an alias for --negative-control-trace.
Exit 0 only on an equivalent verdict; 1 on a diverged or incomplete verdict or any error.`;

export const TRACE_AUDIT_USAGE = `proofseam-realize trace-audit --manifest PATH [RECEIPT...] [--cwd DIR] [--json | --markdown]
Checks that every seam in the manifest has an intact, fresh, equivalent trace-diff receipt.
Exit 0 when every seam passes; 1 on any refusal or error.`;

const Coverage = S.Struct({
  policy: S.Literals(["strict", "disclose"]),
  definedFunctions: S.Array(S.String),
  provenFunctions: S.Array(S.String),
  uncoveredFunctions: S.Array(S.String),
  missingProvenFunctions: S.Array(S.String),
});
const Disagreement = S.Struct({
  caseId: C.CaseId,
  inputJson: S.String,
  expectedJson: S.String,
  rustOutputJson: S.String,
  leanOutputJson: S.String,
});
export const CrateVerifyOutcome = S.Union([
  S.TaggedStruct("Verified", {
    crateSourceHash: S.String,
    leanBundleHash: S.String,
    extractionDigest: S.String,
    crateSpecHash: S.String,
    verifiedFunctions: S.Array(S.String),
    vectorsChecked: S.Number,
    coverage: Coverage,
    wasmChecked: S.Boolean,
    kernelVersion: S.String,
    leancheckerModules: S.Array(S.String),
    diagnostics: S.optionalKey(S.Array(CrateDiagnostic)),
    toolchainProvenance: S.optionalKey(ToolchainProvenance),
    replayReport: S.optionalKey(LeancheckerReplayReport),
  }),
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

const Header = {
  tool: S.Literal("proofseam-realize"),
  mode: C.ProofseamMode,
  ok: S.Boolean,
  blocking: S.Boolean,
};
export const CrateAuditSummary = S.Struct({
  ...Header,
  command: S.Literal("audit"),
  crates: S.Array(CrateAuditReport),
});
export type CrateAuditSummary = typeof CrateAuditSummary.Type;
export const CrateVerifySummary = S.Struct({
  ...Header,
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
  readonly traceDiff?: C.TraceDiffReceipt | undefined;
  readonly traceAudit?: C.TraceSeamAuditReport | undefined;
}

const readText = (file: string, what: string) =>
  E.try({
    try: () => fs.readFileSync(file, "utf8"),
    catch: () => fail("io", `${what} unreadable: ${file}`),
  });

const loadConfig = E.fnUntraced(function* (
  cwd: string,
  explicit: string | undefined
) {
  const file = path.resolve(cwd, explicit ?? C.PROOFSEAM_CONFIG_FILE);
  const st = fs.lstatSync(file, { throwIfNoEntry: false });
  if (st === undefined && explicit === undefined) return undefined;
  if (st === undefined)
    return yield* fail("config", `Config not found: ${explicit ?? ""}`);
  if (!st.isFile())
    return yield* fail("config", `Config is not a regular file: ${file}`);
  const raw = yield* readText(file, "Config");
  const dec = C.decodeProofseamConfig(raw);
  if (Result.isFailure(dec))
    return yield* fail(
      "config",
      `Invalid config ${file}: ${dec.failure.message}`
    );
  return dec.success;
});

const norm = (p: string) =>
  Str.replace(/\/+$/u, "")(path.posix.normalize(p)) || ".";

const code = (s: string) => `\`${Str.replaceAll("`", "'")(s)}\``;
const verdictOf = (blocking: boolean, mode: C.ProofseamMode) => {
  if (blocking) return "BLOCK";
  return mode === "gate" ? "PASS" : "ADVISORY";
};
const list = (xs: ReadonlyArray<string>) =>
  xs.length === 0 ? "-" : A.join(A.map(xs, code), ", ");

const auditMarkdown = (s: CrateAuditSummary) => {
  const head = `### Proofseam Crate Audit: \`${s.ok ? "PASS" : "REJECTED"}\` (${verdictOf(s.blocking, s.mode)})\nMode: \`${s.mode}\` | Crates: \`${String(s.crates.length)}\``;
  const row = (r: CrateAuditReport) =>
    `| ${code(r.crate)} | ${code(r.crateName ?? "-")} | \`${r.verdict}\` | \`${String(r.fileCount)}\` | \`${String(r.targetFunctions.length)}/${String(r.functions.length)}\` |`;
  const table = `| Crate | Name | Verdict | Files | Target fns |\n| --- | --- | --- | --- | --- |\n${A.join(A.map(s.crates, row), "\n")}`;
  const issues = A.flatMap(s.crates, (r) =>
    A.map(r.issues, (i) => `- ${code(r.crate)}: ${code(i)}`)
  );
  return issues.length === 0
    ? `${head}\n\n${table}`
    : `${head}\n\n${table}\n\n**Issues**\n${A.join(issues, "\n")}`;
};

const auditText = (s: CrateAuditSummary) =>
  A.join(
    [
      ...A.flatMap(s.crates, (r) => [
        `audit: ${r.crate} (${r.crateName ?? "unknown"}) ${r.verdict}`,
        `  edition: ${r.edition ?? "-"} | workspace: ${r.workspaceRoot ?? "-"} | files: ${String(r.fileCount)}`,
        `  target functions: ${String(r.targetFunctions.length)}/${String(r.functions.length)} | excluded: ${r.excludedFunctions.length === 0 ? "-" : A.join(r.excludedFunctions, ", ")}`,
        ...A.map(r.issues, (i) => `  issue: ${i}`),
      ]),
      `mode: ${s.mode} | ok: ${String(s.ok)} | blocking: ${String(s.blocking)}`,
    ],
    "\n"
  );

const verifyMarkdown = (s: CrateVerifySummary) => {
  const o = s.outcome;
  const head = `### Proofseam Crate Verify: \`${o._tag === "Verified" ? "VERIFIED" : "REJECTED"}\` (${verdictOf(s.blocking, s.mode)})\nMode: \`${s.mode}\` | Workspace: ${code(s.workspace)}`;
  return o._tag === "Verified"
    ? `${head}\n\nVerified: ${list(o.verifiedFunctions)} | Vectors: \`${String(o.vectorsChecked)}\` | Spec: \`${o.crateSpecHash}\``
    : `${head}\n\nStage: \`${o.stage}\` | Reason: ${code(o.reason)}`;
};

const verifyText = (s: CrateVerifySummary) => {
  const o = s.outcome;
  const line =
    o._tag === "Verified"
      ? `verify: ${s.workspace} verified ${String(o.verifiedFunctions.length)} functions, ${String(o.vectorsChecked)} vectors`
      : `verify: ${s.workspace} rejected at ${o.stage}: ${o.reason}`;
  return `${line}\nmode: ${s.mode} | ok: ${String(s.ok)} | blocking: ${String(s.blocking)}`;
};

const encAudit = S.encodeEffect(S.fromJsonString(CrateAuditSummary));
const encVerify = S.encodeEffect(S.fromJsonString(CrateVerifySummary));
const decVerify = S.decodeUnknownEffect(CrateVerifyOutcome);
const decJson = S.decodeUnknownResult(S.fromJsonString(S.Unknown));
const JsonObject = S.Record(S.String, S.Unknown);
const asObject = S.decodeUnknownOption(JsonObject);
const render = <X>(
  value: X,
  json: boolean,
  md: boolean,
  enc: (x: X) => E.Effect<string, S.SchemaError>,
  markdown: (x: X) => string,
  text: (x: X) => string
) => {
  if (json)
    return enc(value).pipe(E.mapError((e) => fail("encode", String(e))));
  return E.succeed(md ? markdown(value) : text(value));
};
const withFlags = (body: unknown, trim: boolean, noTest: boolean): unknown => {
  const obj = asObject(body);
  if (obj._tag === "None" || (!trim && !noTest)) return body;
  const manifest = asObject(obj.value["crateManifest"]);
  if (manifest._tag === "None") return body;
  return {
    ...obj.value,
    crateManifest: {
      ...manifest.value,
      ...(trim ? { workspaceSubset: true } : {}),
      ...(noTest ? { excludeCfgTest: true } : {}),
    },
  };
};

const INT = /^(?:0|[1-9]\d*)$/u;
const DECIMAL = /^(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?$/u;
const intOption = (
  raw: string | undefined,
  name: string,
  min: number
): Result.Result<number | undefined, string> => {
  if (raw === undefined) return Result.succeed(undefined);
  const n = Number(raw);
  return INT.test(raw) && Number.isSafeInteger(n) && n >= min
    ? Result.succeed(n)
    : Result.fail(`${name} must be an integer >= ${String(min)}: ${raw}`);
};

const fieldTolerance = (
  spec: string,
  float32: boolean
): Result.Result<C.TraceFieldTolerance, string> => {
  const [mode, value, precision, ...rest] = Str.split(":")(spec);
  const bad = Result.fail(`Invalid tolerance: ${spec}`);
  if (rest.length > 0) return bad;
  if (mode === "exact" && value === undefined)
    return float32
      ? Result.fail("--float32 needs a ulp tolerance")
      : Result.succeed({ mode: "exact" });
  if (
    mode === "abs" &&
    value !== undefined &&
    precision === undefined &&
    DECIMAL.test(value)
  )
    return float32
      ? Result.fail("--float32 needs a ulp tolerance")
      : Result.succeed({ mode: "abs", epsilon: Number(value) });
  if (mode !== "ulp" || value === undefined || !INT.test(value)) return bad;
  if (precision !== undefined && precision !== "f32" && precision !== "f64")
    return bad;
  const maxUlps = Number(value);
  if (!Number.isSafeInteger(maxUlps)) return bad;
  const p = float32 ? "f32" : precision;
  return Result.succeed(
    p === undefined
      ? { mode: "ulp", maxUlps }
      : { mode: "ulp", maxUlps, precision: p }
  );
};

const decodeTolerance = S.decodeUnknownResult(C.TraceTolerance);
const parseTolerance = (
  base: string,
  float32: boolean,
  fields: string | undefined
): Result.Result<C.TraceTolerance, string> => {
  const head = fieldTolerance(base, float32);
  if (Result.isFailure(head)) return head;
  const entries: Array<readonly [string, C.TraceFieldTolerance]> = [];
  for (const item of fields === undefined ? [] : Str.split(",")(fields)) {
    const eq = Option.getOrElse(Str.indexOf("=")(item), () => -1);
    const prefix = Str.trim(eq < 0 ? "" : Str.slice(0, eq)(item));
    if (prefix === "")
      return Result.fail(`Invalid --field-tolerance entry: ${item}`);
    const t = fieldTolerance(Str.slice(eq + 1)(item), false);
    if (Result.isFailure(t)) return t;
    entries.push([prefix, t.success]);
  }
  const full =
    entries.length === 0
      ? head.success
      : { ...head.success, fieldTolerances: R.fromEntries(entries) };
  return Result.mapError(decodeTolerance(full), (e) => e.message);
};

const traceFileSide = E.fnUntraced(function* (
  cwd: string,
  file: string,
  entry: string | undefined,
  label: string
) {
  const text = yield* readText(path.resolve(cwd, file), `${label} trace`);
  const steps = yield* E.fromResult(parseTraceJsonl(text)).pipe(
    E.mapError((e) => fail("trace", `${label} trace ${file}: ${e.message}`))
  );
  if (entry === undefined) {
    const side: TraceSideSteps = {
      entry: { entrypoint: file, digest: C.sha256Digest(text) },
      steps,
    };
    return side;
  }
  const digest = hashEntrypointFile(cwd, entry);
  if (Option.isNone(digest))
    return yield* fail(
      "io",
      `${label} entrypoint is not a regular file: ${entry}`
    );
  const side: TraceSideSteps = {
    entry: { entrypoint: entry, digest: digest.value },
    steps,
  };
  return side;
});

const writeOut = E.fnUntraced(function* (file: string, data: string) {
  const ok = yield* writeAtomicFile({ path: file, data });
  if (!ok) return yield* fail("io", `Could not write ${file}`);
});

const renderTrace = <X>(
  value: X,
  json: boolean,
  md: boolean,
  markdown: (x: X) => string,
  text: (x: X) => string
): string => {
  if (json) return C.encodeTraceJson(value);
  return md ? markdown(value) : text(value);
};

const readJsonFile = E.fnUntraced(function* (file: string, what: string) {
  const text = yield* readText(file, what);
  return C.decodeTraceJson(text);
});

const boolFlag = (name: string) =>
  Flag.Boolean(name).pipe(Flag.withoutNegation, Flag.withDefault(false));

const optStrFlag = (name: string) =>
  Flag.String(name).pipe(Flag.withSchema(S.NonEmptyString), Flag.optional);

const reqStrFlag = (name: string) =>
  Flag.String(name).pipe(Flag.withSchema(S.NonEmptyString));

const optVal = Option.getOrUndefined;

const usageForPath = (commandPath: ReadonlyArray<string>): string => {
  if (A.contains(commandPath, "trace-diff")) return TRACE_DIFF_USAGE;
  if (A.contains(commandPath, "trace-audit")) return TRACE_AUDIT_USAGE;
  return USAGE;
};

const formatCliError = (err: CliError.CliError): string => {
  if (err._tag === "ShowHelp") {
    const doc = usageForPath(err.commandPath);
    if (err.errors.length === 0) return `Missing subcommand\n${doc}`;
    const detail = A.join(
      A.map(err.errors, (e) => e.message),
      "; "
    );
    return `${detail}\n${doc}`;
  }
  return err.message;
};

const makeRealizeCommand = (setResult: (result: CliResult) => void) => {
  const auditCmd = Command.make(
    "audit",
    {
      crateDir: Argument.String("crateDir").pipe(Argument.optional),
      trimWorkspace: boolFlag("trim-workspace"),
      excludeCfgTest: boolFlag("exclude-cfg-test"),
      json: boolFlag("json"),
      markdown: boolFlag("markdown"),
      gate: boolFlag("gate"),
      allowExternal: boolFlag("allow-external"),
      config: optStrFlag("config"),
      cwd: optStrFlag("cwd"),
    },
    (cfg) =>
      E.gen(function* () {
        if (cfg.json && cfg.markdown)
          return yield* fail("usage", "Use only one of --json and --markdown");
        const cwd = path.resolve(optVal(cfg.cwd) ?? ".");
        const config = yield* loadConfig(cwd, optVal(cfg.config));
        const gate = cfg.gate || config?.mode === "gate";
        const mode: C.ProofseamMode = gate ? "gate" : "advisory";
        const entries = config?.realize?.crates ?? [];
        const entryFor = (dir: string) => {
          const key = norm(path.relative(cwd, path.resolve(cwd, dir)));
          return Option.getOrUndefined(
            A.findFirst(entries, (e) => norm(e.path) === key)
          );
        };
        const dirArg = optVal(cfg.crateDir);
        const targets =
          dirArg === undefined
            ? A.map(entries, (e) => ({
                dir: e.path,
                entry: e,
                external: false,
              }))
            : [
                {
                  dir: dirArg,
                  entry: entryFor(dirArg),
                  external: cfg.allowExternal,
                },
              ];
        if (targets.length === 0)
          return yield* fail(
            "usage",
            "audit needs CRATE_DIR or realize.crates in proofseam.json"
          );
        const crates = yield* E.forEach(
          targets,
          (t) =>
            auditRustCrate({
              cwd,
              crateDir: t.dir,
              trimWorkspace:
                cfg.trimWorkspace || t.entry?.trimWorkspace === true,
              excludeCfgTest:
                cfg.excludeCfgTest || t.entry?.excludeCfgTest === true,
              maxFileBytes: t.entry?.maxFileBytes,
              allowExternal: t.external,
            }).pipe(E.mapError((e) => fail("audit", e.message))),
          { concurrency: 1 }
        );
        const ok = A.every(crates, (c) => c.verdict === "pass");
        const summary: CrateAuditSummary = {
          tool: "proofseam-realize",
          command: "audit",
          mode,
          ok,
          blocking: gate && !ok,
          crates,
        };
        const output = yield* render(
          summary,
          cfg.json,
          cfg.markdown,
          encAudit,
          auditMarkdown,
          auditText
        );
        setResult({
          output,
          exitCode: summary.blocking ? 2 : 0,
          audit: summary,
        });
      })
  );

  const verifyCmd = Command.make(
    "verify",
    {
      workspace: Argument.String("workspace"),
      request: reqStrFlag("request"),
      trimWorkspace: boolFlag("trim-workspace"),
      excludeCfgTest: boolFlag("exclude-cfg-test"),
      json: boolFlag("json"),
      markdown: boolFlag("markdown"),
      gate: boolFlag("gate"),
      config: optStrFlag("config"),
      cwd: optStrFlag("cwd"),
    },
    (cfg) =>
      E.gen(function* () {
        if (cfg.json && cfg.markdown)
          return yield* fail("usage", "Use only one of --json and --markdown");
        const cwd = path.resolve(optVal(cfg.cwd) ?? ".");
        const config = yield* loadConfig(cwd, optVal(cfg.config));
        const gate = cfg.gate || config?.mode === "gate";
        const mode: C.ProofseamMode = gate ? "gate" : "advisory";
        const rawReq = yield* readText(
          path.resolve(cwd, cfg.request),
          "Request"
        );
        const req = decJson(rawReq);
        if (Result.isFailure(req))
          return yield* fail("usage", `Request is not JSON: ${cfg.request}`);
        const request = withFlags(
          req.success,
          cfg.trimWorkspace,
          cfg.excludeCfgTest
        );
        const raw0 = yield* runCrateRustRealization({
          workspaceRoot: path.resolve(cwd, cfg.workspace),
          request,
        });
        const outcome = yield* decVerify(raw0).pipe(
          E.mapError((e) => fail("encode", String(e)))
        );
        const ok = outcome._tag === "Verified";
        const summary: CrateVerifySummary = {
          tool: "proofseam-realize",
          command: "verify",
          mode,
          ok,
          blocking: gate && !ok,
          workspace: cfg.workspace,
          outcome,
        };
        const output = yield* render(
          summary,
          cfg.json,
          cfg.markdown,
          encVerify,
          verifyMarkdown,
          verifyText
        );
        setResult({
          output,
          exitCode: summary.blocking ? 2 : 0,
          verify: summary,
        });
      })
  );

  const traceDiffCmd = Command.make(
    "trace-diff",
    {
      refTrace: optStrFlag("ref-trace"),
      portTrace: optStrFlag("port-trace"),
      refCmd: optStrFlag("ref-cmd"),
      portCmd: optStrFlag("port-cmd"),
      seam: optStrFlag("seam"),
      refEntry: optStrFlag("ref-entry"),
      portEntry: optStrFlag("port-entry"),
      negativeControl: optStrFlag("negative-control"),
      negativeControlTrace: optStrFlag("negative-control-trace"),
      negativeControlCmd: optStrFlag("negative-control-cmd"),
      negativeControlEntry: optStrFlag("negative-control-entry"),
      tolerance: optStrFlag("tolerance"),
      fieldTolerance: optStrFlag("field-tolerance"),
      minTicks: optStrFlag("min-ticks"),
      maxTicks: optStrFlag("max-ticks"),
      seed: optStrFlag("seed"),
      timeoutMs: optStrFlag("timeout-ms"),
      outReceipt: optStrFlag("out-receipt"),
      outVector: optStrFlag("out-vector"),
      cwd: optStrFlag("cwd"),
      float32: boolFlag("float32"),
      json: boolFlag("json"),
      markdown: boolFlag("markdown"),
    },
    (cfg) =>
      E.gen(function* () {
        if (cfg.json && cfg.markdown)
          return yield* fail("usage", "Use only one of --json and --markdown");
        const usage = (r: Result.Result<number | undefined, string>) =>
          Result.isFailure(r) ? fail("usage", r.failure) : E.succeed(r.success);
        const minTicks = yield* usage(
          intOption(optVal(cfg.minTicks), "--min-ticks", 1)
        );
        const maxTicks = yield* usage(
          intOption(optVal(cfg.maxTicks), "--max-ticks", 1)
        );
        const timeoutMs = yield* usage(
          intOption(optVal(cfg.timeoutMs), "--timeout-ms", 1)
        );
        const tolerance = parseTolerance(
          optVal(cfg.tolerance) ?? "exact",
          cfg.float32,
          optVal(cfg.fieldTolerance)
        );
        if (Result.isFailure(tolerance))
          return yield* fail("usage", tolerance.failure);
        const seamId = optVal(cfg.seam) ?? "default";
        const seed = optVal(cfg.seed);
        const cwd = path.resolve(optVal(cfg.cwd) ?? ".");
        const side = (key: "ref" | "port", label: string) => {
          const trace = optVal(key === "ref" ? cfg.refTrace : cfg.portTrace);
          const command = optVal(key === "ref" ? cfg.refCmd : cfg.portCmd);
          const entry = optVal(key === "ref" ? cfg.refEntry : cfg.portEntry);
          if ((trace === undefined) === (command === undefined))
            return fail(
              "usage",
              `Use exactly one of --${key}-trace and --${key}-cmd`
            );
          if (trace !== undefined)
            return traceFileSide(cwd, trace, entry, label);
          return runTraceCommand({
            cwd,
            command: command ?? "",
            entry,
            label,
            seed,
            maxTicks,
            timeoutMs,
          }).pipe(E.mapError((e) => fail("trace", e.message)));
        };
        const negTrace =
          optVal(cfg.negativeControl) ?? optVal(cfg.negativeControlTrace);
        const negCmd = optVal(cfg.negativeControlCmd);
        const negEntry = optVal(cfg.negativeControlEntry);
        if (negTrace !== undefined && negCmd !== undefined)
          return yield* fail("usage", "Use one negative control source");
        const [ref, port] = yield* E.all(
          [side("ref", "reference"), side("port", "port")],
          { concurrency: 2 }
        );
        let negative: TraceSideSteps | undefined;
        if (negTrace !== undefined)
          negative = yield* traceFileSide(
            cwd,
            negTrace,
            negEntry,
            "negative control"
          );
        else if (negCmd !== undefined)
          negative = yield* runTraceCommand({
            cwd,
            command: negCmd,
            entry: negEntry,
            label: "negative control",
            seed,
            maxTicks,
            timeoutMs,
          }).pipe(E.mapError((e) => fail("trace", e.message)));
        const { receipt, vector } = diffTraceDetailed(ref.steps, port.steps, {
          seamId,
          reference: ref.entry,
          port: port.entry,
          tolerance: tolerance.success,
          ...(minTicks === undefined ? {} : { expectedMinTicks: minTicks }),
          ...(maxTicks === undefined ? {} : { maxTicks }),
          ...(seed === undefined ? {} : { seed }),
          negativeControl:
            negative === undefined
              ? undefined
              : { portSteps: negative.steps, port: negative.entry },
        });
        const outReceipt = optVal(cfg.outReceipt);
        if (outReceipt !== undefined)
          yield* writeOut(
            path.resolve(cwd, outReceipt),
            `${C.encodeTraceJson(receipt)}\n`
          );
        const outVector = optVal(cfg.outVector);
        if (outVector !== undefined && vector !== null)
          yield* writeOut(
            path.resolve(cwd, outVector),
            `${C.encodeTraceJson(vector)}\n`
          );
        const output = renderTrace(
          receipt,
          cfg.json,
          cfg.markdown,
          formatTraceDiffMarkdown,
          formatTraceDiffText
        );
        setResult({
          output,
          exitCode: receipt.verdict === "equivalent" ? 0 : 1,
          traceDiff: receipt,
        });
      })
  );

  const traceAuditCmd = Command.make(
    "trace-audit",
    {
      receipts: Argument.String("receipts").pipe(Argument.variadic()),
      manifest: reqStrFlag("manifest"),
      cwd: optStrFlag("cwd"),
      json: boolFlag("json"),
      markdown: boolFlag("markdown"),
    },
    (cfg) =>
      E.gen(function* () {
        if (cfg.json && cfg.markdown)
          return yield* fail("usage", "Use only one of --json and --markdown");
        const cwd = path.resolve(optVal(cfg.cwd) ?? ".");
        const raw = yield* readJsonFile(
          path.resolve(cwd, cfg.manifest),
          "Manifest"
        );
        const manifest = Result.flatMap(raw, (m) =>
          Result.mapError(C.decodeTraceSeamManifest(m), (e) => e.message)
        );
        if (Result.isFailure(manifest))
          return yield* fail(
            "config",
            `Invalid trace seam manifest ${cfg.manifest}: ${manifest.failure}`
          );
        const receipts = yield* E.forEach(
          cfg.receipts,
          (p) =>
            readJsonFile(path.resolve(cwd, p), "Receipt").pipe(
              E.map((r) => (Result.isSuccess(r) ? r.success : null))
            ),
          { concurrency: 1 }
        );
        const live = new Map<string, string>();
        for (const seam of manifest.success.seams)
          for (const entry of [seam.referenceEntrypoint, seam.portEntrypoint]) {
            const digest = hashEntrypointFile(cwd, entry);
            if (Option.isSome(digest)) live.set(entry, digest.value);
          }
        const report = auditTraceSeamCoverage(
          manifest.success.seams,
          receipts,
          live
        );
        const output = renderTrace(
          report,
          cfg.json,
          cfg.markdown,
          formatTraceAuditMarkdown,
          formatTraceAuditText
        );
        setResult({
          output,
          exitCode: report.ok ? 0 : 1,
          traceAudit: report,
        });
      })
  );

  return Command.make("proofseam-realize").pipe(
    Command.withSubcommands([auditCmd, verifyCmd, traceDiffCmd, traceAuditCmd])
  );
};

const CLI_CONTEXT = E.runSync(
  Layer.buildWithScope(NodeServices.layer, Scope.makeUnsafe())
);

export const runCli = E.fn("Realize.runCli")(function* (
  av: ReadonlyArray<string>
): E.fn.Return<CliResult, RealizeCliError> {
  let result: CliResult | undefined;
  let helpPath: ReadonlyArray<string> | undefined;
  let versionRequested: string | undefined;
  const cmd = makeRealizeCommand((r) => {
    result = r;
  });
  const presenter = CliOutput.Presenter.of({
    present: (event) =>
      E.sync(() => {
        if (event._tag === "Help" && event.reason === "Requested") {
          helpPath = event.commandPath;
        } else if (event._tag === "Version") {
          versionRequested = event.version;
        }
      }),
  });
  yield* Command.runWith(cmd, { version: "1.0.0", renderErrors: false })(
    av
  ).pipe(
    E.provideService(CliOutput.Presenter, presenter),
    E.provideContext(CLI_CONTEXT),
    E.mapError((err) =>
      CliError.isCliError(err) ? fail("usage", formatCliError(err)) : err
    )
  );
  if (result !== undefined) return result;
  if (versionRequested !== undefined)
    return { output: versionRequested, exitCode: 0 };
  if (helpPath !== undefined)
    return { output: usageForPath(helpPath), exitCode: 0 };
  return yield* fail("usage", `Missing subcommand\n${USAGE}`);
});
