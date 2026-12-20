import * as readline from "node:readline";

import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import * as E from "effect/Effect";
import { dual } from "effect/Function";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { remediationForCode, runAnalyzeReport } from "./analyze.ts";
import * as B from "./boundary-gate.ts";

export const MCP_PROTOCOL_VERSION = "2024-11-05";

const ExplainArgs = S.Struct({
  code: S.String,
});

const AnalyzeArgs = S.Struct({
  cwd: S.optionalKey(S.String),
  preview: S.optionalKey(S.Boolean),
  fix: S.optionalKey(S.Boolean),
  dryRun: S.optionalKey(S.Boolean),
  baseline: S.optionalKey(S.Literals(["init", "update"])),
});

export interface McpToolDefinition {
  readonly name: string;
  readonly description: string;
  readonly inputSchema: Record<string, unknown>;
}

const schemaOf = (schema: S.Top): Record<string, unknown> => ({
  ...S.toJsonSchemaDocument(schema).schema,
  additionalProperties: false,
});

export const MCP_TOOLS: ReadonlyArray<McpToolDefinition> = [
  {
    name: "proofseam_explain",
    description:
      "Return the structured PROOFSEAM_* diagnostic explanation and deterministic Before -> After repair recipe for a diagnostic code.",
    inputSchema: schemaOf(ExplainArgs),
  },
  {
    name: "proofseam_analyze",
    description:
      "Run proofseam analyze (preview, safe mechanical fix/dry-run, or monotonic baseline ratchet) and return structured PROOFSEAM_* diagnostics with remediation hints.",
    inputSchema: schemaOf(AnalyzeArgs),
  },
  {
    name: "proofseam_gate_boundary",
    description:
      "Evaluate the transitive seamDependencies boundary gate and return structured PROOFSEAM_* diagnostics with remediation hints.",
    inputSchema: schemaOf(B.BoundaryGateInput),
  },
];

export interface McpToolCallResult {
  readonly content: ReadonlyArray<{
    readonly type: "text";
    readonly text: string;
  }>;
  readonly structuredContent: Record<string, unknown>;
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

const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !A.isArray(v);

const strictOpts = { onExcessProperty: "error" } as const;
const encUnknownJson = S.encodeUnknownSync(S.fromJsonString(S.Unknown));
const decJson = S.decodeUnknownResult(S.fromJsonString(S.Unknown));

const toolResult = (
  payload: Record<string, unknown>,
  isError: boolean
): McpToolCallResult => ({
  content: [{ type: "text", text: encUnknownJson(payload) }],
  structuredContent: payload,
  isError,
});

const handleExplain = (args: unknown): McpToolCallResult => {
  const decoded = S.decodeUnknownResult(ExplainArgs)(args, strictOpts);
  if (Result.isFailure(decoded)) {
    return toolResult(
      {
        ok: false,
        code: "PROOFSEAM_INVALID_ARGUMENT",
        message: decoded.failure.message,
      },
      true
    );
  }
  const code = decoded.success.code;
  const recipe = B.explainCliDiagnostic(code);
  if (Option.isNone(recipe)) {
    return toolResult(
      {
        ok: false,
        code: "PROOFSEAM_UNKNOWN_DIAGNOSTIC",
        requestedCode: code,
        message: `Unknown diagnostic: ${code}`,
        availableCodes: B.CLI_DIAGNOSTIC_CODES,
      },
      true
    );
  }
  const r = recipe.value;
  return toolResult(
    {
      ok: true,
      code: r.code,
      category: r.category,
      title: r.title,
      summary: r.summary,
      before: r.before,
      after: r.after,
      remediation: {
        code: r.code,
        category: r.category,
        title: r.title,
        summary: r.summary,
        before: r.before,
        after: r.after,
      },
      formatted: B.formatCliExplain(r),
    },
    false
  );
};

const handleAnalyze = (args: unknown): E.Effect<McpToolCallResult> =>
  E.gen(function* () {
    const decoded = S.decodeUnknownResult(AnalyzeArgs)(
      args === undefined ? {} : args,
      strictOpts
    );
    if (Result.isFailure(decoded)) {
      return toolResult(
        {
          ok: false,
          code: "PROOFSEAM_INVALID_ARGUMENT",
          message: decoded.failure.message,
        },
        true
      );
    }
    const opts = decoded.success;
    const ran = yield* E.result(
      runAnalyzeReport({
        cwd: opts.cwd ?? ".",
        preview: opts.preview,
        fix: opts.fix,
        dryRun: opts.dryRun,
        baselineMode: opts.baseline,
      })
    );
    if (Result.isFailure(ran)) {
      return toolResult(
        {
          ok: false,
          code: `PROOFSEAM_ANALYZE_${Str.toUpperCase(ran.failure.code)}`,
          errorKind: ran.failure.code,
          message: ran.failure.message,
        },
        true
      );
    }
    const { report, exitCode } = ran.success;
    return toolResult({ ...report, exitCode }, false);
  });

const handleGateBoundary = (args: unknown): McpToolCallResult => {
  const decoded = S.decodeUnknownResult(B.BoundaryGateInput)(args, strictOpts);
  if (Result.isFailure(decoded)) {
    return toolResult(
      {
        ok: false,
        code: "PROOFSEAM_INVALID_ARGUMENT",
        message: decoded.failure.message,
      },
      true
    );
  }
  const evaluated = B.evaluateBoundaryGate(decoded.success);
  if (Result.isFailure(evaluated)) {
    return toolResult(
      {
        ok: false,
        code: "PROOFSEAM_BOUNDARY_ERROR",
        message: evaluated.failure,
      },
      true
    );
  }
  const verdict = evaluated.success;
  const diagnostics = A.map(verdict.diagnostics, (d) => ({
    ...d,
    remediation: remediationForCode(d.code),
  }));
  return toolResult(
    {
      tool: "proofseam",
      command: "gate",
      gate: "boundary",
      ok: verdict.accepted,
      accepted: verdict.accepted,
      reachable: verdict.reachable,
      allowlist: verdict.allowlist,
      assuranceDigest: verdict.assuranceDigest,
      violations: verdict.violations,
      diagnostics,
      refusals: verdict.refusals,
    },
    false
  );
};

export const callMcpTool: {
  (
    args: unknown
  ): (name: string) => E.Effect<Result.Result<McpToolCallResult, string>>;
  (
    name: string,
    args: unknown
  ): E.Effect<Result.Result<McpToolCallResult, string>>;
} = dual(
  2,
  (
    name: string,
    args: unknown
  ): E.Effect<Result.Result<McpToolCallResult, string>> => {
    if (name === "proofseam_explain")
      return E.succeed(Result.succeed(handleExplain(args)));
    if (name === "proofseam_analyze")
      return E.map(handleAnalyze(args), Result.succeed);
    if (name === "proofseam_gate_boundary")
      return E.succeed(Result.succeed(handleGateBoundary(args)));
    return E.succeed(Result.fail(`Unknown MCP tool: ${name}`));
  }
);

const rpcOk = (
  id: string | number | null,
  result: unknown
): JsonRpcResponse => ({
  jsonrpc: "2.0",
  id,
  result,
});

const rpcErr = (
  id: string | number | null,
  code: number,
  message: string
): JsonRpcResponse => ({
  jsonrpc: "2.0",
  id,
  error: { code, message },
});

const isValidId = (v: unknown): v is string | number | null =>
  v === null || typeof v === "string" || typeof v === "number";

export const handleMcpMessage = (
  raw: unknown
): E.Effect<JsonRpcResponse | null> =>
  E.gen(function* () {
    if (!isRec(raw) || raw["jsonrpc"] !== "2.0")
      return rpcErr(null, -32600, "Invalid Request");
    const method = raw["method"];
    const hasId = "id" in raw;
    const id = hasId && isValidId(raw["id"]) ? raw["id"] : null;
    if (typeof method !== "string")
      return hasId ? rpcErr(id, -32600, "Invalid Request") : null;
    if (hasId && !isValidId(raw["id"]))
      return rpcErr(null, -32600, "Invalid Request");
    if (!hasId) return null;

    if (method === "initialize") {
      return rpcOk(id, {
        protocolVersion: MCP_PROTOCOL_VERSION,
        capabilities: { tools: {} },
        serverInfo: { name: "proofseam", version: "1.0.0" },
      });
    }
    if (method === "ping") return rpcOk(id, {});
    if (method === "tools/list") return rpcOk(id, { tools: MCP_TOOLS });
    if (method === "tools/call") {
      const params = raw["params"];
      if (!isRec(params) || typeof params["name"] !== "string")
        return rpcErr(id, -32602, "Invalid params: expected tool name");
      const called = yield* callMcpTool(params["name"], params["arguments"]);
      if (Result.isFailure(called)) return rpcErr(id, -32602, called.failure);
      return rpcOk(id, called.success);
    }
    return rpcErr(id, -32601, `Method not found: ${method}`);
  });

export const handleMcpLine = (
  line: string
): E.Effect<JsonRpcResponse | null> => {
  const trimmed = Str.trim(line);
  if (trimmed === "") return E.succeed(null);
  const parsed = decJson(trimmed);
  if (Result.isFailure(parsed))
    return E.succeed(rpcErr(null, -32700, "Parse error"));
  const raw = parsed.success;
  const reqId =
    isRec(raw) && "id" in raw && isValidId(raw["id"]) ? raw["id"] : null;
  return handleMcpMessage(raw).pipe(
    E.catchCause((cause) =>
      E.succeed(
        rpcErr(reqId, -32603, `Internal error: ${String(Cause.squash(cause))}`)
      )
    )
  );
};

export const runMcpServer = (
  input: {
    readonly stdin?: NodeJS.ReadableStream | undefined;
    readonly stdout?: NodeJS.WritableStream | undefined;
  } = {}
): Promise<number> => {
  const stdin = input.stdin ?? process.stdin;
  const stdout = input.stdout ?? process.stdout;
  const program = E.acquireUseRelease(
    E.sync(() =>
      readline.createInterface({ input: stdin, crlfDelay: Infinity })
    ),
    (rl) =>
      E.promise(async () => {
        for await (const line of rl) {
          const res = await E.runPromise(handleMcpLine(line));
          if (res !== null) stdout.write(`${encUnknownJson(res)}\n`);
        }
        return 0;
      }),
    (rl) =>
      E.sync(() => {
        rl.close();
      })
  );
  return E.runPromise(program);
};
