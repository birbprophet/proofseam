import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import * as A from "effect/Array";
import { Argument, CliError, CliOutput, Command, Flag } from "effect/cli";
import * as E from "effect/Effect";
import * as Layer from "effect/Layer";
import * as O from "effect/Option";
import * as R from "effect/Record";
import * as Res from "effect/Result";
import * as S from "effect/Schema";
import * as Scope from "effect/Scope";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { readUtf8Strict } from "../strict-utf8.ts";
import {
  extractUniqueAuditTimeoutFlag,
  parseAuditTimeoutMs,
  truncateDiagnosticTail,
} from "./audit-diagnostics.ts";
import { runIsolatedControl, runIsolatedControls } from "./audit-runner.ts";
import { validateConfigPairAt } from "./config-pair.ts";
import {
  auditRustCrate,
  CrateAuditReport,
  formatCrateAllowlist,
  mergeCrateAllowlists,
  parseAllowedDepFlag,
} from "./crate-audit.ts";
import { lst, writeAtomicFile } from "./proc.ts";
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
  type TraceSeamAuditRefusal,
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
  hashEntrypointFile,
  parseTraceJsonl,
  runTraceCommand,
  type TraceDiffReceiptWithCoverage,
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
  [--config PATH] [--cwd DIR] [--allow-external] [--audit-timeout-ms MS]
  [--allow-dep NAME@=X.Y.Z]... [--allow-feature NAME]... [--allow-crate-type cdylib]...
proofseam-realize verify WORKSPACE_DIR --request PATH [--trim-workspace] [--exclude-cfg-test] [--json | --markdown] [--gate]
  [--config PATH] [--cwd DIR] [--expected-charon-commit SHA] [--expected-aeneas-version VERSION]
audit runs a static no_std crate audit with no Lean, Charon, or Aeneas toolchain.
Without CRATE_DIR, audit checks every realize.crates entry in proofseam.json.
audit refuses every external dependency, feature, and extra crate type that is not allowlisted by a flag
or by allowedNoStdDeps, allowedFeatures, and allowedCrateTypes in the crate's realize.crates entry.
Registry dependencies must set default-features = false unless NAME/default is an allowed feature.
Each report records the merged allowlist and its digest; conflicting version pins are an error.
CRATE_DIR must stay inside --cwd with no symlinked path components unless --allow-external is set.
verify needs at least one conformance vector unless the request sets "vectorPolicy": "none".
"vectorPolicy": "kernel" also has the Lean kernel check each expected value against the spec.
Expected pins also come from realize.toolchainPins in proofseam.json; a flag must agree with the config.
The Charon pin must be the full 40-character lowercase commit; both pins must match exactly.
proofseam-realize trace-diff --config PATH [--name NAME] [--cwd DIR] [--json | --markdown]
proofseam-realize trace-diff (--ref-trace PATH | --ref-cmd CMD) (--port-trace PATH | --port-cmd CMD) ...
proofseam-realize trace-audit --manifest PATH [RECEIPT...] [--cwd DIR] [--audit-timeout-ms MS] [--json | --markdown]
Exit 0 on success, 1 on usage, IO, or config error, 2 on a blocked gate.
trace-diff and trace-audit exit 1 on a non-equivalent verdict or a refused seam.`;

export const TRACE_DIFF_USAGE = `proofseam-realize trace-diff --config PATH [--name NAME] [--cwd DIR] [--json | --markdown]
proofseam-realize trace-diff (--ref-trace PATH | --ref-cmd CMD) (--port-trace PATH | --port-cmd CMD)
  [--seam ID] [--ref-entry PATH] [--port-entry PATH] [--negative-control-trace PATH | --negative-control-cmd CMD]
  [--negative-control-entry PATH] [--tolerance exact|ulp:N|abs:E] [--float32]
  [--field-tolerance PREFIX=SPEC,...] [--min-ticks N] [--max-ticks N] [--seed S] [--timeout-ms N]
  [--audit-timeout-ms MS] [--require-state-revisit] [--out-receipt PATH] [--out-vector PATH] [--cwd DIR] [--json | --markdown]
With --config, runs declared [[trace-diff]] entries from proofseam.toml (or only --name NAME); legacy flags may not be mixed with --config.
Steps both traces in lockstep and compares actions, then state, then events at every tick.
Traces are JSONL: one {"tick","state","actions"?,"events"?} object per line.
CMD runs without a shell; its stdout must be a JSONL trace. --seed and --max-ticks reach
commands as PROOFSEAM_TRACE_SEED and PROOFSEAM_TRACE_MAX_TICKS.
--ref-entry and --port-entry bind the receipt to entrypoint file digests for trace-audit.
--require-state-revisit rejects forward-only traces that never revisit an earlier canonical state.
The failing vector records minimal differing state key paths and the preceding action.
An optional negative control must diverge; otherwise the check fails with VACUOUS_CHECK and exit 1.
--negative-control is an alias for --negative-control-trace.
Exit 0 only on an equivalent verdict; 1 on a diverged or incomplete verdict or any error.`;

export const TRACE_AUDIT_USAGE = `proofseam-realize trace-audit --manifest PATH [RECEIPT...] [--cwd DIR] [--audit-timeout-ms MS] [--json | --markdown]
Checks that every seam in the manifest has an intact, fresh, equivalent trace-diff receipt,
including state-revisit coverage when coverage.requireStateRevisit is enabled.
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

const Hdr = {
  tool: S.Literal("proofseam-realize"),
  mode: C.ProofseamMode,
  ok: S.Boolean,
  blocking: S.Boolean,
};
export const CrateAuditSummary = S.Struct({
  ...Hdr,
  command: S.Literal("audit"),
  crates: S.Array(CrateAuditReport),
});
export type CrateAuditSummary = typeof CrateAuditSummary.Type;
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

const readText = (file: string, what: string) =>
  E.try({
    try: () => readUtf8Strict(file),
    catch: () => fail("io", `${what} unreadable: ${file}`),
  });
const writeOut = (file: string, data: string) =>
  writeAtomicFile({ path: file, data }).pipe(
    E.flatMap((ok) => (ok ? E.void : fail("io", `Could not write ${file}`)))
  );
const loadCfg = E.fnUntraced(function* (cwd: string, exp: string | undefined) {
  const file = path.resolve(cwd, exp ?? C.PROOFSEAM_CONFIG_FILE);
  const st = lst(file);
  if (!st && exp === undefined) {
    const pair = validateConfigPairAt({ cwd });
    if (Res.isFailure(pair))
      return yield* fail(
        pair.failure.code === "io" ? "io" : "config",
        pair.failure.message
      );
    return undefined;
  }
  if (!st) return yield* fail("config", `Config not found: ${exp ?? ""}`);
  if (!st.isFile())
    return yield* fail("config", `Config is not a regular file: ${file}`);
  const pair = validateConfigPairAt({ cwd, jsonFile: file });
  if (Res.isFailure(pair))
    return yield* fail(
      pair.failure.code === "io" ? "io" : "config",
      pair.failure.message
    );
  const raw = yield* readText(file, "Config");
  const dec = C.decodeProofseamConfig(raw);
  if (Res.isFailure(dec))
    return yield* fail(
      "config",
      `Invalid config ${file}: ${dec.failure.message}`
    );
  return dec.success;
});

const norm = (p: string) =>
  Str.replace(/\/+$/u, "")(path.posix.normalize(p)) || ".";
const code = (s: string) => `\`${Str.replaceAll("`", "'")(s)}\``;
const vOf = (b: boolean, m: C.ProofseamMode) => {
  if (b) return "BLOCK";
  return m === "gate" ? "PASS" : "ADVISORY";
};
const list = (xs: ReadonlyArray<string>) =>
  xs.length === 0 ? "-" : A.join(A.map(xs, code), ", ");

const auditMd = (s: CrateAuditSummary) => {
  const head = `### Proofseam Crate Audit: \`${s.ok ? "PASS" : "REJECTED"}\` (${vOf(s.blocking, s.mode)})\nMode: \`${s.mode}\` | Crates: \`${String(s.crates.length)}\``;
  const rows = A.map(
    s.crates,
    (r) =>
      `| ${code(r.crate)} | ${code(r.crateName ?? "-")} | \`${r.verdict}\` | \`${String(r.fileCount)}\` | \`${String(r.targetFunctions.length)}/${String(r.functions.length)}\` |`
  );
  const tbl = `| Crate | Name | Verdict | Files | Target fns |\n| --- | --- | --- | --- | --- |\n${A.join(rows, "\n")}`;
  const iss = A.flatMap(s.crates, (r) =>
    A.map(r.issues, (i) => `- ${code(r.crate)}: ${code(i)}`)
  );
  const allow = A.flatMap(s.crates, (r) => {
    const text = formatCrateAllowlist(r.options.allowlist);
    return text === ""
      ? []
      : [`- ${code(r.crate)}: ${code(text)} (${code(r.allowlistDigest)})`];
  });
  const section = (title: string, rows: ReadonlyArray<string>) =>
    rows.length === 0 ? "" : `\n\n**${title}**\n${A.join(rows, "\n")}`;
  return `${head}\n\n${tbl}${section("Allowlisted", allow)}${section("Issues", iss)}`;
};
const auditTxt = (s: CrateAuditSummary) =>
  A.join(
    [
      ...A.flatMap(s.crates, (r) => [
        `audit: ${r.crate} (${r.crateName ?? "unknown"}) ${r.verdict}`,
        `  edition: ${r.edition ?? "-"} | workspace: ${r.workspaceRoot ?? "-"} | files: ${String(r.fileCount)}`,
        `  target functions: ${String(r.targetFunctions.length)}/${String(r.functions.length)} | excluded: ${r.excludedFunctions.length === 0 ? "-" : A.join(r.excludedFunctions, ", ")}`,
        `  allowlist: ${formatCrateAllowlist(r.options.allowlist) || "-"} | digest: ${r.allowlistDigest}`,
        ...A.map(r.issues, (i) => `  issue: ${i}`),
      ]),
      `mode: ${s.mode} | ok: ${String(s.ok)} | blocking: ${String(s.blocking)}`,
    ],
    "\n"
  );
const verifyMd = (s: CrateVerifySummary) => {
  const o = s.outcome;
  const head = `### Proofseam Crate Verify: \`${o._tag === "Verified" ? "VERIFIED" : "REJECTED"}\` (${vOf(s.blocking, s.mode)})\nMode: \`${s.mode}\` | Workspace: ${code(s.workspace)}`;
  return o._tag === "Verified"
    ? `${head}\n\nVerified: ${list(o.verifiedFunctions)} | Vectors: \`${String(o.vectorsChecked)}\` | Spec: \`${o.crateSpecHash}\``
    : `${head}\n\nStage: \`${o.stage}\` | Reason: ${code(o.reason)}`;
};
const verifyTxt = (s: CrateVerifySummary) => {
  const o = s.outcome;
  const ln =
    o._tag === "Verified"
      ? `verify: ${s.workspace} verified ${String(o.verifiedFunctions.length)} functions, ${String(o.vectorsChecked)} vectors`
      : `verify: ${s.workspace} rejected at ${o.stage}: ${o.reason}`;
  return `${ln}\nmode: ${s.mode} | ok: ${String(s.ok)} | blocking: ${String(s.blocking)}`;
};

const encAudit = S.encodeEffect(S.fromJsonString(CrateAuditSummary));
const encVerify = S.encodeEffect(S.fromJsonString(CrateVerifySummary));
const decVerify = S.decodeUnknownEffect(CrateVerifyOutcome);
const decJson = S.decodeUnknownResult(S.fromJsonString(S.Unknown));
const asObj = S.decodeUnknownOption(S.Record(S.String, S.Unknown));
const fmt = <X>(
  v: X,
  json: boolean,
  md: boolean,
  enc: (x: X) => E.Effect<string, S.SchemaError>,
  mFn: (x: X) => string,
  tFn: (x: X) => string
) =>
  json
    ? enc(v).pipe(E.mapError((e) => fail("encode", String(e))))
    : E.succeed(md ? mFn(v) : tFn(v));
const fmtT = <X>(
  v: X,
  json: boolean,
  md: boolean,
  mFn: (x: X) => string,
  tFn: (x: X) => string
) => {
  if (json) return C.encodeTraceJson(v);
  return md ? mFn(v) : tFn(v);
};
const chkFmt = (c: { readonly json: boolean; readonly markdown: boolean }) =>
  c.json && c.markdown
    ? fail("usage", "Use only one of --json and --markdown")
    : E.void;
const withFlags = (body: unknown, trim: boolean, noTest: boolean): unknown => {
  const obj = asObj(body);
  const man =
    O.isSome(obj) && (trim || noTest)
      ? asObj(obj.value["crateManifest"])
      : O.none();
  return O.isSome(obj) && O.isSome(man)
    ? {
        ...obj.value,
        crateManifest: {
          ...man.value,
          ...(trim ? { workspaceSubset: true } : {}),
          ...(noTest ? { excludeCfgTest: true } : {}),
        },
      }
    : body;
};

const INT = /^(?:0|[1-9]\d*)$/u;
const DEC = /^(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?$/u;
const intOpt = (raw: string | undefined, name: string, min: number) => {
  if (raw === undefined) return Res.succeed(undefined);
  const n = Number(raw);
  return INT.test(raw) && Number.isSafeInteger(n) && n >= min
    ? Res.succeed(n)
    : Res.fail(`${name} must be an integer >= ${String(min)}: ${raw}`);
};
const fTol = (
  spec: string,
  f32: boolean
): Res.Result<C.TraceFieldTolerance, string> => {
  const [mode, val, prec, ...rest] = Str.split(":")(spec);
  if (rest.length > 0) return Res.fail(`Invalid tolerance: ${spec}`);
  if (mode === "exact" && val === undefined)
    return f32
      ? Res.fail("--float32 needs a ulp tolerance")
      : Res.succeed({ mode: "exact" });
  if (
    mode === "abs" &&
    val !== undefined &&
    prec === undefined &&
    DEC.test(val)
  )
    return f32
      ? Res.fail("--float32 needs a ulp tolerance")
      : Res.succeed({ mode: "abs", epsilon: Number(val) });
  const badPrec = prec !== undefined && prec !== "f32" && prec !== "f64";
  if (mode !== "ulp" || val === undefined || !INT.test(val) || badPrec)
    return Res.fail(`Invalid tolerance: ${spec}`);
  const maxUlps = Number(val);
  if (!Number.isSafeInteger(maxUlps))
    return Res.fail(`Invalid tolerance: ${spec}`);
  const p = f32 ? "f32" : prec;
  return Res.succeed(
    p === undefined
      ? { mode: "ulp", maxUlps }
      : { mode: "ulp", maxUlps, precision: p }
  );
};
const decTol = S.decodeUnknownResult(C.TraceTolerance);
const parseTol = (base: string, f32: boolean, fields: string | undefined) => {
  const head = fTol(base, f32);
  if (Res.isFailure(head)) return head;
  const es: Array<readonly [string, C.TraceFieldTolerance]> = [];
  for (const item of fields === undefined ? [] : Str.split(",")(fields)) {
    const eq = O.getOrElse(Str.indexOf("=")(item), () => -1);
    const pfx = Str.trim(eq < 0 ? "" : Str.slice(0, eq)(item));
    if (pfx === "") return Res.fail(`Invalid --field-tolerance entry: ${item}`);
    const t = fTol(Str.slice(eq + 1)(item), false);
    if (Res.isFailure(t)) return t;
    es.push([pfx, t.success]);
  }
  const obj =
    es.length === 0
      ? head.success
      : { ...head.success, fieldTolerances: R.fromEntries(es) };
  return Res.mapError(decTol(obj), (e) => e.message);
};

const fileSide = E.fnUntraced(function* (
  cwd: string,
  file: string,
  entry: string | undefined,
  label: string
) {
  const text = yield* readText(path.resolve(cwd, file), `${label} trace`);
  const steps = yield* E.fromResult(parseTraceJsonl(text)).pipe(
    E.mapError((e) => fail("trace", `${label} trace ${file}: ${e.message}`))
  );
  if (entry === undefined)
    return {
      entry: { entrypoint: file, digest: C.sha256Digest(text) },
      steps,
    } satisfies TraceSideSteps;
  const d = hashEntrypointFile(cwd, entry);
  if (O.isNone(d))
    return yield* fail(
      "io",
      `${label} entrypoint must be a regular file inside the working directory without symbolic links: ${entry}`
    );
  return {
    entry: { entrypoint: entry, digest: d.value },
    steps,
  } satisfies TraceSideSteps;
});

const bFlag = (n: string) =>
  Flag.Boolean(n).pipe(Flag.withoutNegation, Flag.withDefault(false));
const oFlag = (n: string) =>
  Flag.String(n).pipe(Flag.withSchema(S.NonEmptyString), Flag.optional);
const rFlag = (n: string) =>
  Flag.String(n).pipe(Flag.withSchema(S.NonEmptyString));
const manyFlag = <X>(n: string, schema: S.Codec<X, string>) =>
  Flag.String(n).pipe(Flag.withSchema(schema), Flag.atLeast(0));
const ov = O.getOrUndefined;
const usageFor = (p: ReadonlyArray<string>) => {
  if (A.contains(p, "trace-diff")) return TRACE_DIFF_USAGE;
  return A.contains(p, "trace-audit") ? TRACE_AUDIT_USAGE : USAGE;
};
const fmtCliErr = (e: CliError.CliError) =>
  e._tag === "ShowHelp"
    ? `${
        e.errors.length === 0
          ? "Missing subcommand"
          : A.join(
              A.map(e.errors, (x) => x.message),
              "; "
            )
      }\n${usageFor(e.commandPath)}`
    : e.message;
const outFlags = {
  json: bFlag("json"),
  markdown: bFlag("markdown"),
  cwd: oFlag("cwd"),
};
const crateFlags = {
  ...outFlags,
  trimWorkspace: bFlag("trim-workspace"),
  excludeCfgTest: bFlag("exclude-cfg-test"),
  gate: bFlag("gate"),
  config: oFlag("config"),
};

type SetRes = (r: CliResult) => void;
const useRes = <X>(r: Res.Result<X, string>) =>
  Res.isFailure(r) ? fail("usage", r.failure) : E.succeed(r.success);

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
      ...crateFlags,
      crateDir: Argument.String("crateDir").pipe(Argument.optional),
      allowExternal: bFlag("allow-external"),
      auditTimeoutMs: oFlag("audit-timeout-ms"),
      allowDep: manyFlag("allow-dep", S.NonEmptyString),
      allowFeature: manyFlag("allow-feature", C.AllowedCrateFeature),
      allowCrateType: manyFlag("allow-crate-type", C.AllowedCrateType),
    },
    (cfg) =>
      E.gen(function* () {
        yield* chkFmt(cfg);
        const auditTimeoutMs = yield* useRes(
          parseAuditTimeoutMs(ov(cfg.auditTimeoutMs))
        );
        const cwd = path.resolve(ov(cfg.cwd) ?? ".");
        const config = snapshot ?? (yield* loadCfg(cwd, ov(cfg.config)));
        const gate = cfg.gate || config?.mode === "gate";
        const es = config?.realize?.crates ?? [];
        const dArg = ov(cfg.crateDir);
        const tgts =
          dArg === undefined
            ? A.map(es, (e) => ({ dir: e.path, entry: e, ext: false }))
            : [
                {
                  dir: dArg,
                  entry: ov(
                    A.findFirst(
                      es,
                      (e) =>
                        norm(e.path) ===
                        norm(path.relative(cwd, path.resolve(cwd, dArg)))
                    )
                  ),
                  ext: cfg.allowExternal,
                },
              ];
        if (tgts.length === 0)
          return yield* fail(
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
              let candidateReport: CrateAuditReport | undefined;
              const ctrl = yield* runIsolatedControl(
                {
                  id: t.dir,
                  run: () =>
                    auditRustCrate({
                      cwd,
                      crateDir: t.dir,
                      trimWorkspace:
                        cfg.trimWorkspace || t.entry?.trimWorkspace === true,
                      excludeCfgTest:
                        cfg.excludeCfgTest || t.entry?.excludeCfgTest === true,
                      maxFileBytes: t.entry?.maxFileBytes,
                      allowExternal: t.ext,
                      allowlist: t.allowlist,
                    }).pipe(
                      E.map((r) => {
                        candidateReport = r;
                        return {
                          status:
                            r.verdict === "pass"
                              ? ("PASS" as const)
                              : ("FAIL" as const),
                          exitCode: r.verdict === "pass" ? 0 : 1,
                          stderr: A.join(r.issues, "\n"),
                        };
                      }),
                      E.catch((e) =>
                        E.succeed({
                          status: "INFRA_ERROR" as const,
                          exitCode: null,
                          stderr: truncateDiagnosticTail(e.message, {}).text,
                        })
                      )
                    ),
                },
                {
                  ...(auditTimeoutMs === undefined
                    ? {}
                    : { timeoutMs: auditTimeoutMs }),
                  maxTimeoutRetries: 0,
                }
              );
              const infraOrTimeout =
                ctrl.status === "TIMEOUT" || ctrl.status === "INFRA_ERROR";
              const report = infraOrTimeout ? undefined : candidateReport;
              const resolved: CrateAuditReport =
                report ??
                ({
                  crate: t.dir,
                  crateName: null,
                  edition: null,
                  verdict: "rejected",
                  options: {
                    trimWorkspace:
                      cfg.trimWorkspace || t.entry?.trimWorkspace === true,
                    excludeCfgTest:
                      cfg.excludeCfgTest || t.entry?.excludeCfgTest === true,
                    maxFileBytes: t.entry?.maxFileBytes ?? 262_144,
                    maxFiles: 0,
                    maxTotalBytes: 0,
                    maxDepth: 0,
                    allowlist: t.allowlist,
                  },
                  workspaceRoot: null,
                  workspaceTrimmed: false,
                  memberPaths: [],
                  fileCount: 0,
                  crateSourceHash: null,
                  allowlistDigest: "",
                  functions: [],
                  targetFunctions: [],
                  excludedFunctions: [],
                  issues: [ctrl.errorTail],
                  diagnostics: [],
                } satisfies CrateAuditReport);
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
        const output = yield* fmt(
          s,
          cfg.json,
          cfg.markdown,
          encAudit,
          auditMd,
          auditTxt
        );
        let exitCode: 0 | 1 | 2 = 0;
        if (s.blocking) exitCode = 2;
        else if (hasInfraOrTimeout) exitCode = 1;
        set({ output, exitCode, audit: s });
      })
  );

const verifyCmd = (set: SetRes) =>
  Command.make(
    "verify",
    {
      ...crateFlags,
      workspace: Argument.String("workspace"),
      request: rFlag("request"),
      expectedCharonCommit: oFlag("expected-charon-commit"),
      expectedAeneasVersion: oFlag("expected-aeneas-version"),
    },
    (cfg) =>
      E.gen(function* () {
        yield* chkFmt(cfg);
        const cwd = path.resolve(ov(cfg.cwd) ?? ".");
        const config = yield* loadCfg(cwd, ov(cfg.config));
        const gate = cfg.gate || config?.mode === "gate";
        const expectedToolchainPins = yield* useRes(
          resolveExpectedPins({
            config: config?.realize?.toolchainPins,
            flags: {
              charonCommit: ov(cfg.expectedCharonCommit),
              aeneasVersion: ov(cfg.expectedAeneasVersion),
            },
          })
        );
        const rawReq = yield* readText(
          path.resolve(cwd, cfg.request),
          "Request"
        );
        const req = decJson(rawReq);
        if (Res.isFailure(req))
          return yield* fail("usage", `Request is not JSON: ${cfg.request}`);
        const raw0 = yield* runCrateRustRealization({
          workspaceRoot: path.resolve(cwd, cfg.workspace),
          request: withFlags(
            req.success,
            cfg.trimWorkspace,
            cfg.excludeCfgTest
          ),
          config: { expectedToolchainPins },
        });
        const outcome = yield* decVerify(raw0).pipe(
          E.mapError((e) => fail("encode", String(e)))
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
        const output = yield* fmt(
          s,
          cfg.json,
          cfg.markdown,
          encVerify,
          verifyMd,
          verifyTxt
        );
        set({ output, exitCode: s.blocking ? 2 : 0, verify: s });
      })
  );

const traceDiffCmd = (set: SetRes) =>
  Command.make(
    "trace-diff",
    {
      ...outFlags,
      config: oFlag("config"),
      name: oFlag("name"),
      refTrace: oFlag("ref-trace"),
      portTrace: oFlag("port-trace"),
      refCmd: oFlag("ref-cmd"),
      portCmd: oFlag("port-cmd"),
      seam: oFlag("seam"),
      refEntry: oFlag("ref-entry"),
      portEntry: oFlag("port-entry"),
      negativeControl: oFlag("negative-control"),
      negativeControlTrace: oFlag("negative-control-trace"),
      negativeControlCmd: oFlag("negative-control-cmd"),
      negativeControlEntry: oFlag("negative-control-entry"),
      tolerance: oFlag("tolerance"),
      fieldTolerance: oFlag("field-tolerance"),
      minTicks: oFlag("min-ticks"),
      maxTicks: oFlag("max-ticks"),
      seed: oFlag("seed"),
      timeoutMs: oFlag("timeout-ms"),
      auditTimeoutMs: oFlag("audit-timeout-ms"),
      outReceipt: oFlag("out-receipt"),
      outVector: oFlag("out-vector"),
      float32: bFlag("float32"),
      requireStateRevisit: bFlag("require-state-revisit"),
    },
    (cfg) =>
      E.gen(function* () {
        yield* chkFmt(cfg);
        const configArg = ov(cfg.config);
        const nameArg = ov(cfg.name);
        if (configArg !== undefined) {
          const hasLegacy =
            ov(cfg.refTrace) !== undefined ||
            ov(cfg.portTrace) !== undefined ||
            ov(cfg.refCmd) !== undefined ||
            ov(cfg.portCmd) !== undefined ||
            ov(cfg.seam) !== undefined ||
            ov(cfg.refEntry) !== undefined ||
            ov(cfg.portEntry) !== undefined ||
            ov(cfg.negativeControl) !== undefined ||
            ov(cfg.negativeControlTrace) !== undefined ||
            ov(cfg.negativeControlCmd) !== undefined ||
            ov(cfg.negativeControlEntry) !== undefined ||
            ov(cfg.tolerance) !== undefined ||
            ov(cfg.fieldTolerance) !== undefined ||
            ov(cfg.minTicks) !== undefined ||
            ov(cfg.maxTicks) !== undefined ||
            ov(cfg.seed) !== undefined ||
            ov(cfg.timeoutMs) !== undefined ||
            ov(cfg.auditTimeoutMs) !== undefined ||
            ov(cfg.outReceipt) !== undefined ||
            ov(cfg.outVector) !== undefined ||
            cfg.float32 ||
            cfg.requireStateRevisit;
          if (hasLegacy)
            return yield* fail(
              "usage",
              "--config cannot be combined with legacy trace-diff flags"
            );
          const cwd = path.resolve(ov(cfg.cwd) ?? ".");
          const configPath = path.resolve(cwd, configArg);
          const st = lst(configPath);
          if (!st) return yield* fail("io", `Config not found: ${configArg}`);
          if (!st.isFile())
            return yield* fail(
              "config",
              `Config is not a regular file: ${configPath}`
            );
          const pair = validateConfigPairAt({ cwd, tomlFile: configPath });
          if (Res.isFailure(pair))
            return yield* fail(pair.failure.code, pair.failure.message);
          const source = yield* readText(configPath, "Config");
          const report = yield* runDeclaredTraceSuite({
            source,
            configPath: configArg,
            cwd,
            name: nameArg,
          }).pipe(E.mapError((e) => fail(e.code, e.message)));
          const output = fmtT(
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
          return yield* fail("usage", "--name requires --config");
        const minTicks = yield* useRes(
          intOpt(ov(cfg.minTicks), "--min-ticks", 1)
        );
        const maxTicks = yield* useRes(
          intOpt(ov(cfg.maxTicks), "--max-ticks", 1)
        );
        const timeoutMs = yield* useRes(
          intOpt(ov(cfg.timeoutMs), "--timeout-ms", 1)
        );
        const auditTimeoutMs = yield* useRes(
          parseAuditTimeoutMs(ov(cfg.auditTimeoutMs))
        );
        const tol = yield* useRes(
          parseTol(
            ov(cfg.tolerance) ?? "exact",
            cfg.float32,
            ov(cfg.fieldTolerance)
          )
        );
        const [seamId, seed, cwd] = [
          ov(cfg.seam) ?? "default",
          ov(cfg.seed),
          path.resolve(ov(cfg.cwd) ?? "."),
        ];
        const runSide = (
          tr: string | undefined,
          cmd: string | undefined,
          entry: string | undefined,
          label: string
        ) =>
          tr !== undefined
            ? fileSide(cwd, tr, entry, label)
            : runTraceCommand({
                cwd,
                command: cmd ?? "",
                entry,
                label,
                seed,
                maxTicks,
                timeoutMs,
                auditTimeoutMs,
              }).pipe(E.mapError((e) => fail("trace", e.message)));
        const reqSide = (k: "ref" | "port", label: string) => {
          const [tr, cmd, ent] =
            k === "ref"
              ? [ov(cfg.refTrace), ov(cfg.refCmd), ov(cfg.refEntry)]
              : [ov(cfg.portTrace), ov(cfg.portCmd), ov(cfg.portEntry)];
          if ((tr === undefined) === (cmd === undefined))
            return fail(
              "usage",
              `Use exactly one of --${k}-trace and --${k}-cmd`
            );
          return runSide(tr, cmd, ent, label);
        };
        const [nT, nC, nE] = [
          ov(cfg.negativeControl) ?? ov(cfg.negativeControlTrace),
          ov(cfg.negativeControlCmd),
          ov(cfg.negativeControlEntry),
        ];
        if (nT !== undefined && nC !== undefined)
          return yield* fail("usage", "Use one negative control source");
        const [refRes, portRes] = yield* E.all(
          [
            E.result(reqSide("ref", "reference")),
            E.result(reqSide("port", "port")),
          ],
          { concurrency: 2 }
        );
        if (Res.isFailure(refRes) || Res.isFailure(portRes)) {
          const msgs = A.filter(
            [
              Res.isFailure(refRes) ? refRes.failure.message : "",
              Res.isFailure(portRes) ? portRes.failure.message : "",
            ],
            Str.isNonEmpty
          );
          let firstCode: RealizeCliError["code"] = "trace";
          if (Res.isFailure(refRes)) firstCode = refRes.failure.code;
          else if (Res.isFailure(portRes)) firstCode = portRes.failure.code;
          return yield* fail(firstCode, A.join(msgs, "\n"));
        }
        const [ref, port] = [refRes.success, portRes.success];
        const neg =
          nT !== undefined || nC !== undefined
            ? yield* runSide(nT, nC, nE, "negative control")
            : undefined;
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
        const [outR, outV] = [ov(cfg.outReceipt), ov(cfg.outVector)];
        if (outR !== undefined)
          yield* writeOut(
            path.resolve(cwd, outR),
            `${C.encodeTraceJson(receipt)}\n`
          );
        if (outV !== undefined && vector)
          yield* writeOut(
            path.resolve(cwd, outV),
            `${C.encodeTraceJson(vector)}\n`
          );
        const output = fmtT(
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
  Command.make(
    "trace-audit",
    {
      ...outFlags,
      receipts: Argument.String("receipts").pipe(Argument.variadic()),
      manifest: rFlag("manifest"),
      auditTimeoutMs: oFlag("audit-timeout-ms"),
    },
    (cfg) =>
      E.gen(function* () {
        yield* chkFmt(cfg);
        const auditTimeoutMs = yield* useRes(
          parseAuditTimeoutMs(ov(cfg.auditTimeoutMs))
        );
        const cwd = path.resolve(ov(cfg.cwd) ?? ".");
        const text = yield* readText(
          path.resolve(cwd, cfg.manifest),
          "Manifest"
        );
        const man = Res.flatMap(
          Res.mapError(C.parseStrictJson(text), (e) => e.message),
          (m) => decodeTraceSeamCoverageManifest(m)
        );
        if (Res.isFailure(man))
          return yield* fail(
            "config",
            `Invalid trace seam manifest ${cfg.manifest}: ${man.failure}`
          );
        const timeoutCfg = {
          ...(auditTimeoutMs === undefined
            ? {}
            : { timeoutMs: auditTimeoutMs }),
          maxTimeoutRetries: 0 as const,
        };
        const receiptEntries: Array<{
          readonly path: string;
          readonly value: unknown;
        }> = [];
        const receiptRefusals: Array<TraceSeamAuditRefusal> = [];
        if (cfg.receipts.length > 0) {
          const parsedMap = new Map<string, { readonly value: unknown }>();
          const receiptBatch = yield* runIsolatedControls(
            A.map(cfg.receipts, (p, idx) => ({
              id: `receipt:${String(idx)}:${p}`,
              run: () =>
                readText(path.resolve(cwd, p), "Receipt").pipe(
                  E.map((t) => {
                    const parsed = Res.map(
                      C.parseStrictJson(t),
                      C.reviveTraceJson
                    );
                    if (Res.isFailure(parsed)) {
                      return {
                        status: "FAIL" as const,
                        exitCode: 1,
                        stderr: `Receipt parse error (${p}): ${parsed.failure.message}`,
                      };
                    }
                    parsedMap.set(`receipt:${String(idx)}:${p}`, {
                      value: parsed.success,
                    });
                    return {
                      status: "PASS" as const,
                      exitCode: 0,
                    };
                  }),
                  E.catch((e) =>
                    E.succeed({
                      status: "INFRA_ERROR" as const,
                      exitCode: null,
                      stderr: e.message,
                    })
                  )
                ),
            })),
            timeoutCfg
          );
          for (const ctrl of receiptBatch.controls) {
            const parsed = parsedMap.get(ctrl.id);
            if (ctrl.status === "PASS" && parsed !== undefined) {
              receiptEntries.push({
                path: ctrl.id,
                value: parsed.value,
              });
            } else {
              receiptRefusals.push({
                seamId: "*",
                reason: "malformed-receipt",
                message:
                  ctrl.errorTail !== ""
                    ? `${ctrl.id}: ${ctrl.errorTail}`
                    : `${ctrl.id}: ${ctrl.status}`,
              });
            }
          }
        }
        const live = new Map<string, string>();
        for (const s of man.success.seams)
          for (const ent of [s.referenceEntrypoint, s.portEntrypoint]) {
            const d = hashEntrypointFile(cwd, ent);
            if (O.isSome(d)) live.set(ent, d.value);
          }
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
        const output = fmtT(
          report,
          cfg.json,
          cfg.markdown,
          formatTraceAuditMarkdown,
          formatTraceAuditText
        );
        set({ output, exitCode: report.ok ? 0 : 1, traceAudit: report });
      })
  );

const CLI_CTX = E.runSync(
  E.cached(
    E.uninterruptible(
      E.suspend(() =>
        Layer.buildWithScope(NodeServices.layer, Scope.makeUnsafe())
      )
    )
  )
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
  const context = yield* CLI_CTX;
  yield* Command.runWith(cmd, { version: "1.0.0", renderErrors: false })(
    av
  ).pipe(
    E.provideService(CliOutput.Presenter, presenter),
    E.provideContext(context),
    E.mapError((e) =>
      CliError.isCliError(e) ? fail("usage", fmtCliErr(e)) : e
    )
  );
  if (result) return result;
  if (ver !== undefined) return { output: ver, exitCode: 0 };
  if (helpPath) return { output: usageFor(helpPath), exitCode: 0 };
  return yield* fail("usage", `Missing subcommand\n${USAGE}`);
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
