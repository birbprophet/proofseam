import * as path from "node:path";

import * as A from "effect/Array";
import { Argument, type CliError, Flag } from "effect/cli";
import * as E from "effect/Effect";
import * as O from "effect/Option";
import * as R from "effect/Record";
import * as Res from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import { readUtf8Strict } from "../strict-utf8.ts";
import { CrateAuditReport, formatCrateAllowlist } from "./crate-audit.ts";
import { writeAtomicFile } from "./proc.ts";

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

interface AuditSummaryView {
  readonly mode: C.ProofseamMode;
  readonly ok: boolean;
  readonly blocking: boolean;
  readonly crates: ReadonlyArray<CrateAuditReport>;
}

interface VerifySummaryView {
  readonly mode: C.ProofseamMode;
  readonly ok: boolean;
  readonly blocking: boolean;
  readonly workspace: string;
  readonly outcome:
    | {
        readonly _tag: "Verified";
        readonly verifiedFunctions: ReadonlyArray<string>;
        readonly vectorsChecked: number;
        readonly crateSpecHash: string;
      }
    | {
        readonly _tag: "Rejected";
        readonly stage: string;
        readonly reason: string;
      };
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

const norm = (p: string) =>
  Str.replace(/\/+$/u, "")(path.posix.normalize(p)) || ".";
const code = (s: string) => `\`${Str.replaceAll("`", "'")(s)}\``;
const vOf = (b: boolean, m: C.ProofseamMode) => {
  if (b) return "BLOCK";
  return m === "gate" ? "PASS" : "ADVISORY";
};
const list = (xs: ReadonlyArray<string>) =>
  xs.length === 0 ? "-" : A.join(A.map(xs, code), ", ");

const auditMd = (s: AuditSummaryView) => {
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
  const section = (title: string, items: ReadonlyArray<string>) =>
    items.length === 0 ? "" : `\n\n**${title}**\n${A.join(items, "\n")}`;
  return `${head}\n\n${tbl}${section("Allowlisted", allow)}${section("Issues", iss)}`;
};

const auditTxt = (s: AuditSummaryView) =>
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

const verifyMd = (s: VerifySummaryView) => {
  const o = s.outcome;
  const head = `### Proofseam Crate Verify: \`${o._tag === "Verified" ? "VERIFIED" : "REJECTED"}\` (${vOf(s.blocking, s.mode)})\nMode: \`${s.mode}\` | Workspace: ${code(s.workspace)}`;
  return o._tag === "Verified"
    ? `${head}\n\nVerified: ${list(o.verifiedFunctions)} | Vectors: \`${String(o.vectorsChecked)}\` | Spec: \`${o.crateSpecHash}\``
    : `${head}\n\nStage: \`${o.stage}\` | Reason: ${code(o.reason)}`;
};

const verifyTxt = (s: VerifySummaryView) => {
  const o = s.outcome;
  const ln =
    o._tag === "Verified"
      ? `verify: ${s.workspace} verified ${String(o.verifiedFunctions.length)} functions, ${String(o.vectorsChecked)} vectors`
      : `verify: ${s.workspace} rejected at ${o.stage}: ${o.reason}`;
  return `${ln}\nmode: ${s.mode} | ok: ${String(s.ok)} | blocking: ${String(s.blocking)}`;
};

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

export const Coverage = S.Struct({
  policy: S.Literals(["strict", "disclose"]),
  definedFunctions: S.Array(S.String),
  provenFunctions: S.Array(S.String),
  uncoveredFunctions: S.Array(S.String),
  missingProvenFunctions: S.Array(S.String),
});
export const Disagreement = S.Struct({
  caseId: C.CaseId,
  inputJson: S.String,
  expectedJson: S.String,
  rustOutputJson: S.String,
  leanOutputJson: S.String,
});
export const Hdr = {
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

const auditFlags = {
  ...crateFlags,
  crateDir: Argument.String("crateDir").pipe(Argument.optional),
  allowExternal: bFlag("allow-external"),
  auditTimeoutMs: oFlag("audit-timeout-ms"),
  allowDep: manyFlag("allow-dep", S.NonEmptyString),
  allowFeature: manyFlag("allow-feature", C.AllowedCrateFeature),
  allowCrateType: manyFlag("allow-crate-type", C.AllowedCrateType),
};
const verifyFlags = {
  ...crateFlags,
  workspace: Argument.String("workspace"),
  request: rFlag("request"),
  expectedCharonCommit: oFlag("expected-charon-commit"),
  expectedAeneasVersion: oFlag("expected-aeneas-version"),
};
const traceDiffFlags = {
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
};
const traceAuditFlags = {
  ...outFlags,
  receipts: Argument.String("receipts").pipe(Argument.variadic()),
  manifest: rFlag("manifest"),
  auditTimeoutMs: oFlag("audit-timeout-ms"),
};

const useRes = <X>(r: Res.Result<X, string>) =>
  Res.isFailure(r) ? fail("usage", r.failure) : E.succeed(r.success);

export const cliFormatOps = {
  fail,
  readText,
  writeOut,
  norm,
  auditMd,
  auditTxt,
  verifyMd,
  verifyTxt,
  decJson,
  fmt,
  fmtT,
  chkFmt,
  withFlags,
  intOpt,
  parseTol,
  bFlag,
  manyFlag,
  ov,
  usageFor,
  fmtCliErr,
  auditFlags,
  verifyFlags,
  traceDiffFlags,
  traceAuditFlags,
  useRes,
};
