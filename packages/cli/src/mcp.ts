import * as readline from "node:readline";

import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as E from "effect/Effect";
import { dual } from "effect/Function";
import type * as JsonSchema from "effect/JsonSchema";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import {
  AnalyzeLang,
  remediationForCode,
  runAnalyzeReport,
} from "./analyze.ts";
import * as B from "./boundary-gate.ts";
import {
  type AnyRec,
  CLI_VERSION,
  decJson,
  encJson,
  isRec,
  STRICT,
} from "./cli-shared.ts";
import { runCoverageReport } from "./coverage.ts";
import * as Audit from "./mcp-audit.ts";

export const MCP_PROTOCOL_VERSION = "2024-11-05";
const ExplainArgs = S.Struct({ code: S.String });
const AnalyzeArgs = S.Struct({
  cwd: S.optionalKey(S.String),
  lang: S.optionalKey(AnalyzeLang),
  preview: S.optionalKey(S.Boolean),
  fix: S.optionalKey(S.Boolean),
  dryRun: S.optionalKey(S.Boolean),
  baseline: S.optionalKey(S.Literals(["init", "update"])),
  include: S.optionalKey(S.Array(S.String)),
  exclude: S.optionalKey(S.Array(S.String)),
  mathPaths: S.optionalKey(S.Array(S.String)),
});
const CoverageArgs = S.Struct({
  cwd: S.optionalKey(S.String),
  config: S.optionalKey(S.String),
  specs: S.optionalKey(S.String),
  seamManifest: S.optionalKey(S.String),
});
export interface McpToolDefinition {
  readonly name: string;
  readonly description: string;
  readonly inputSchema: JsonSchema.JsonSchema;
}
const def = (
  name: string,
  description: string,
  s: S.Top
): McpToolDefinition => ({
  name,
  description,
  inputSchema: {
    ...S.toJsonSchemaDocument(s).schema,
    additionalProperties: false,
  },
});
export const MCP_TOOLS: ReadonlyArray<McpToolDefinition> = [
  def(
    "proofseam_explain",
    "Return the structured PROOFSEAM_* diagnostic explanation and deterministic Before -> After repair recipe for a diagnostic code.",
    ExplainArgs
  ),
  def(
    "proofseam_analyze",
    "Run proofseam analyze (preview, safe mechanical fix/dry-run, or monotonic baseline ratchet) and return structured PROOFSEAM_* diagnostics with remediation hints.",
    AnalyzeArgs
  ),
  def(
    "proofseam_coverage",
    "Run proofseam coverage to detect unseamed exported TS/JS and Rust boundaries against declared boundary globs fail-closed.",
    CoverageArgs
  ),
  def(
    "proofseam_gate_boundary",
    "Evaluate the transitive seamDependencies boundary gate and return structured PROOFSEAM_* diagnostics with remediation hints.",
    B.BoundaryGateInput
  ),
  def(
    "audit_assumptions",
    "Scan Lean and Rust source dependencies for axiom, opaque and FFI boundaries. Filter by name or ID and attach evidence by returned ID.",
    Audit.AssumptionArgs
  ),
  def(
    "spec_audit",
    "Plan Lean mutations and flag weak specifications. Supply one theorem name or ID to execute the strict sandboxed vacuity gate.",
    Audit.SpecArgs
  ),
];
export interface McpToolCallResult {
  readonly content: ReadonlyArray<{
    readonly type: "text";
    readonly text: string;
  }>;
  readonly structuredContent: Readonly<AnyRec>;
  readonly isError: boolean;
}
export interface JsonRpcResponse {
  readonly jsonrpc: "2.0";
  readonly id: string | number | null;
  readonly result?: unknown;
  readonly error?: {
    readonly code: number;
    readonly message: string;
    readonly data?: unknown;
  };
}

const okRes = (
  payload: Readonly<AnyRec>,
  isError = false
): McpToolCallResult => ({
  content: [{ type: "text", text: encJson(payload) }],
  structuredContent: payload,
  isError,
});
const badArg = (message: string) =>
  okRes({ ok: false, code: "PROOFSEAM_INVALID_ARGUMENT", message }, true);
const handleExplain = (args: unknown) => {
  const d = S.decodeUnknownResult(ExplainArgs)(args, STRICT);
  if (R.isFailure(d)) return badArg(d.failure.message);
  const rec = B.explainCliDiagnostic(d.success.code);
  if (O.isNone(rec))
    return okRes(
      {
        ok: false,
        code: "PROOFSEAM_UNKNOWN_DIAGNOSTIC",
        requestedCode: d.success.code,
        message: `Unknown diagnostic: ${d.success.code}`,
        availableCodes: B.CLI_DIAGNOSTIC_CODES,
      },
      true
    );
  const { code, category, title, summary, before, after } = rec.value;
  const f = { code, category, title, summary, before, after };
  return okRes({
    ok: true,
    ...f,
    remediation: f,
    formatted: B.formatCliExplain(rec.value),
  });
};
const handleAnalyze = (args: unknown) =>
  E.gen(function* () {
    const raw: unknown = args === undefined ? {} : args;
    const d = S.decodeUnknownResult(AnalyzeArgs)(raw, STRICT);
    if (R.isFailure(d)) return badArg(d.failure.message);
    const o = d.success;
    const ran = yield* E.result(
      runAnalyzeReport({
        cwd: o.cwd ?? ".",
        lang: o.lang,
        preview: o.preview,
        fix: o.fix,
        dryRun: o.dryRun,
        baselineMode: o.baseline,
        include: o.include,
        exclude: o.exclude,
        mathPaths: o.mathPaths,
      })
    );
    if (R.isFailure(ran))
      return okRes(
        {
          ok: false,
          code: `PROOFSEAM_ANALYZE_${T.toUpperCase(ran.failure.code)}`,
          errorKind: ran.failure.code,
          message: ran.failure.message,
        },
        true
      );
    return okRes({ ...ran.success.report, exitCode: ran.success.exitCode });
  });
const handleCoverage = (args: unknown) =>
  E.gen(function* () {
    const raw: unknown = args === undefined ? {} : args;
    const d = S.decodeUnknownResult(CoverageArgs)(raw, STRICT);
    if (R.isFailure(d)) return badArg(d.failure.message);
    const o = d.success;
    const ran = yield* E.result(
      runCoverageReport({
        cwd: o.cwd ?? ".",
        config: o.config,
        specs: o.specs,
        seamManifest: o.seamManifest,
      })
    );
    if (R.isFailure(ran))
      return okRes(
        {
          ok: false,
          code: `PROOFSEAM_COVERAGE_${T.toUpperCase(ran.failure.code)}`,
          errorKind: ran.failure.code,
          message: ran.failure.message,
        },
        true
      );
    return okRes({ ...ran.success.report, exitCode: ran.success.exitCode });
  });
const handleBoundary = (args: unknown) => {
  const d = S.decodeUnknownResult(B.BoundaryGateInput)(args, STRICT);
  if (R.isFailure(d)) return badArg(d.failure.message);
  const ev = B.evaluateBoundaryGate(d.success);
  if (R.isFailure(ev))
    return okRes(
      { ok: false, code: "PROOFSEAM_BOUNDARY_ERROR", message: ev.failure },
      true
    );
  const v = ev.success;
  return okRes({
    tool: "proofseam",
    command: "gate",
    gate: "boundary",
    ok: v.accepted,
    accepted: v.accepted,
    reachable: v.reachable,
    allowlist: v.allowlist,
    assuranceDigest: v.assuranceDigest,
    violations: v.violations,
    diagnostics: A.map(v.diagnostics, (x) => ({
      ...x,
      remediation: remediationForCode(x.code),
    })),
    refusals: v.refusals,
  });
};
export const callMcpTool: {
  (
    args: unknown
  ): (name: string) => E.Effect<R.Result<McpToolCallResult, string>>;
  (name: string, args: unknown): E.Effect<R.Result<McpToolCallResult, string>>;
} = dual(2, (name: string, args: unknown) => {
  if (name === "proofseam_explain")
    return E.succeed(R.succeed(handleExplain(args)));
  if (name === "proofseam_analyze")
    return E.map(handleAnalyze(args), R.succeed);
  if (name === "proofseam_coverage")
    return E.map(handleCoverage(args), R.succeed);
  if (name === "proofseam_gate_boundary")
    return E.succeed(R.succeed(handleBoundary(args)));
  if (name === "audit_assumptions" || name === "spec_audit")
    return E.map(Audit.runAudit({ name, raw: args }), (payload) =>
      R.succeed(okRes(payload, "code" in payload))
    );
  return E.succeed(R.fail(`Unknown MCP tool: ${name}`));
});
const rpcOk = (
  id: string | number | null,
  result: unknown
): JsonRpcResponse => ({ jsonrpc: "2.0", id, result });
const rpcErr = (
  id: string | number | null,
  code: number,
  message: string
): JsonRpcResponse => ({ jsonrpc: "2.0", id, error: { code, message } });
const validId = (v: unknown): v is string | number | null =>
  v === null || typeof v === "string" || typeof v === "number";

export const handleMcpMessage = (
  raw: unknown
): E.Effect<JsonRpcResponse | null> =>
  E.gen(function* () {
    if (!isRec(raw) || raw["jsonrpc"] !== "2.0")
      return rpcErr(null, -32600, "Invalid Request");
    const method = raw["method"];
    const hasId = "id" in raw;
    const id = hasId && validId(raw["id"]) ? raw["id"] : null;
    if (typeof method !== "string")
      return hasId ? rpcErr(id, -32600, "Invalid Request") : null;
    if (hasId && !validId(raw["id"]))
      return rpcErr(null, -32600, "Invalid Request");
    if (!hasId) return null;
    if (method === "initialize")
      return rpcOk(id, {
        protocolVersion: MCP_PROTOCOL_VERSION,
        capabilities: { tools: {} },
        serverInfo: { name: "proofseam", version: CLI_VERSION },
      });
    if (method === "ping") return rpcOk(id, {});
    if (method === "tools/list") return rpcOk(id, { tools: MCP_TOOLS });
    if (method === "tools/call") {
      const p = raw["params"];
      if (!isRec(p) || typeof p["name"] !== "string")
        return rpcErr(id, -32602, "Invalid params: expected tool name");
      const called = yield* callMcpTool(p["name"], p["arguments"]);
      return R.isFailure(called)
        ? rpcErr(id, -32602, called.failure)
        : rpcOk(id, called.success);
    }
    return rpcErr(id, -32601, `Method not found: ${method}`);
  });
export const handleMcpLine = (
  line: string
): E.Effect<JsonRpcResponse | null> => {
  const s = T.trim(line);
  if (s === "") return E.succeed(null);
  const p = decJson(s);
  if (R.isFailure(p)) return E.succeed(rpcErr(null, -32700, "Parse error"));
  const raw = p.success;
  const id = isRec(raw) && "id" in raw && validId(raw["id"]) ? raw["id"] : null;
  return handleMcpMessage(raw).pipe(
    E.catchCause((c) =>
      E.succeed(
        rpcErr(id, -32603, `Internal error: ${String(Cause.squash(c))}`)
      )
    )
  );
};
export const runMcpServer = (
  input: {
    readonly stdin?: NodeJS.ReadableStream | undefined;
    readonly stdout?: NodeJS.WritableStream | undefined;
  } = {}
) =>
  E.runPromise(
    E.acquireUseRelease(
      E.sync(() =>
        readline.createInterface({
          input: input.stdin ?? process.stdin,
          crlfDelay: Infinity,
        })
      ),
      (rl) =>
        E.promise(async () => {
          const out = input.stdout ?? process.stdout;
          for await (const line of rl) {
            const res = await E.runPromise(handleMcpLine(line));
            if (res !== null) out.write(`${encJson(res)}\n`);
          }
          return 0;
        }),
      (rl) => E.sync(() => rl.close())
    )
  );
