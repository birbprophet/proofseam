import { assert, describe, it } from "@effect/vitest";
import {
  CLI_DIAGNOSTIC_CODES,
  handleMcpLine,
  MCP_PROTOCOL_VERSION,
} from "@proofseam/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { bin, tree } from "./cli-test-helpers.ts";

const encodeJson = S.encodeUnknownSync(S.fromJsonString(S.Unknown));
const send = (payload: unknown) => handleMcpLine(encodeJson(payload));
const call = (id: string | number, name: string, args: unknown) =>
  send({
    jsonrpc: "2.0",
    id,
    method: "tools/call",
    params: { name, arguments: args },
  });
const JsonRec = S.Record(S.String, S.Unknown);
const ToolList = S.Struct({ tools: S.Array(S.Struct({ name: S.String })) });
const ToolCall = S.Struct({
  isError: S.Boolean,
  structuredContent: JsonRec,
});
const ExplainPayload = S.Struct({ code: S.String, formatted: S.String });
const AnalyzePayload = S.Struct({
  ok: S.Boolean,
  fixes: S.Array(S.Unknown),
  findings: S.Array(S.Struct({ code: S.String })),
});
const BoundaryPayload = S.Struct({
  accepted: S.Boolean,
  diagnostics: S.Array(S.Struct({ code: S.String })),
});
const ErrorPayload = S.Struct({ code: S.String });
const RpcId = S.fromJsonString(S.Struct({ id: S.Number }));
const obj = (v: unknown) => S.decodeUnknownSync(JsonRec)(v);
const tool = (res: unknown) => {
  const result = obj(obj(res)["result"]);
  const decoded = S.decodeUnknownSync(ToolCall)(result);
  return { isError: decoded.isError, payload: decoded.structuredContent };
};
describe("proofseam mcp server", () => {
  it.effect("handles lifecycle, tool list, and RPC errors", () =>
    E.gen(function* () {
      const init = yield* send({ jsonrpc: "2.0", id: 1, method: "initialize" });
      assert.deepStrictEqual(init?.result, {
        protocolVersion: MCP_PROTOCOL_VERSION,
        capabilities: { tools: {} },
        serverInfo: { name: "proofseam", version: "1.0.2" },
      });
      assert.isNull(
        yield* send({ jsonrpc: "2.0", method: "notifications/initialized" })
      );
      const ping = yield* send({ jsonrpc: "2.0", id: 2, method: "ping" });
      assert.deepStrictEqual(ping?.result, {});
      const list = yield* send({ jsonrpc: "2.0", id: 3, method: "tools/list" });
      const tools = yield* S.decodeUnknownEffect(ToolList)(list?.result);
      const names = A.map(tools.tools, (t) => t.name);
      assert.deepStrictEqual(names, [
        "proofseam_explain",
        "proofseam_analyze",
        "proofseam_gate_boundary",
      ]);
      assert.strictEqual((yield* handleMcpLine("{bad"))?.error?.code, -32700);
      assert.strictEqual(
        (yield* send({ jsonrpc: "2.0", id: 4, method: "nope" }))?.error?.code,
        -32601
      );
      assert.strictEqual((yield* call(5, "nope", {}))?.error?.code, -32602);
    })
  );

  it.effect("serves explain, analyze, and boundary tools", () =>
    E.gen(function* () {
      for (const code of CLI_DIAGNOSTIC_CODES) {
        const out = tool(yield* call(code, "proofseam_explain", { code }));
        assert.isFalse(out.isError, code);
        const payload = yield* S.decodeUnknownEffect(ExplainPayload)(
          out.payload
        );
        assert.strictEqual(payload.code, code);
        assert.isTrue(Str.includes("Before:")(payload.formatted));
      }
      const unknown = tool(
        yield* call("u", "proofseam_explain", { code: "NO_SUCH" })
      );
      const unknownPayload = yield* S.decodeUnknownEffect(ErrorPayload)(
        unknown.payload
      );
      assert.strictEqual(unknownPayload.code, "PROOFSEAM_UNKNOWN_DIAGNOSTIC");
      const root = tree({
        "src/seam.ts":
          'export const fn = new Function("x", "return x");\nexport const fee = (x: number) => x * 0.05;\n',
      });
      const analyze = tool(
        yield* call(10, "proofseam_analyze", {
          cwd: root,
          preview: true,
          fix: true,
          dryRun: true,
        })
      );
      assert.isFalse(analyze.isError);
      const analyzePayload = yield* S.decodeUnknownEffect(AnalyzePayload)(
        analyze.payload
      );
      assert.isTrue(analyzePayload.ok);
      assert.strictEqual(analyzePayload.fixes.length, 1);
      assert.strictEqual(
        analyzePayload.findings[0]?.code,
        "PROOFSEAM_UNSAFE_CODE"
      );
      const boundary = tool(
        yield* call(11, "proofseam_gate_boundary", {
          cwd: root,
          roots: ["src/seam.ts"],
          seamDependencies: { require: true },
        })
      );
      const boundaryPayload = yield* S.decodeUnknownEffect(BoundaryPayload)(
        boundary.payload
      );
      assert.isFalse(boundaryPayload.accepted);
      assert.isTrue(
        A.some(
          boundaryPayload.diagnostics,
          (d) => d.code === "PROOFSEAM_FLOAT_ARITHMETIC"
        )
      );
      const bad = tool(
        yield* call(12, "proofseam_analyze", { cwd: root, dryRun: true })
      );
      const badPayload = yield* S.decodeUnknownEffect(ErrorPayload)(
        bad.payload
      );
      assert.strictEqual(badPayload.code, "PROOFSEAM_ANALYZE_USAGE");
    })
  );

  it("serves JSON-RPC over stdio", () => {
    const input = A.join(
      [
        encodeJson({ jsonrpc: "2.0", id: 1, method: "initialize" }),
        encodeJson({
          jsonrpc: "2.0",
          id: 2,
          method: "tools/call",
          params: {
            name: "proofseam_explain",
            arguments: { code: "PROOFSEAM_FLOAT_ARITHMETIC" },
          },
        }),
        "",
      ],
      "\n"
    );
    const proc = bin({ args: ["mcp"], input });
    assert.strictEqual(proc.status, 0, proc.stderr);
    assert.strictEqual(proc.stderr, "");
    const lines = Str.split("\n")(Str.trim(proc.stdout));
    assert.strictEqual(lines.length, 2);
    assert.strictEqual(S.decodeSync(RpcId)(lines[1] ?? "{}").id, 2);
  });
});
