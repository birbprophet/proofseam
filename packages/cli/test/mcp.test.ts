import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import { afterEach, assert, describe, it } from "@effect/vitest";
import {
  CLI_DIAGNOSTIC_CODES,
  handleMcpLine,
  MCP_PROTOCOL_VERSION,
  MCP_USAGE,
  runCli,
} from "@proofseam/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const REPO = fileURLToPath(new URL("../../..", import.meta.url));
const CLI = fileURLToPath(new URL("../src/cli.ts", import.meta.url));

const roots: Array<string> = [];
afterEach(() => {
  for (const r of roots.splice(0))
    fs.rmSync(r, { recursive: true, force: true });
});

const tree = (files: Record<string, string>) => {
  const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-mcp-")));
  roots.push(root);
  for (const [rel, text] of Rec.toEntries(files)) {
    fs.mkdirSync(dirname(join(root, rel)), { recursive: true });
    fs.writeFileSync(join(root, rel), text);
  }
  return root;
};

const ToolListSchema = S.Struct({
  tools: S.Array(S.Struct({ name: S.String })),
});

const ToolCallSchema = S.Struct({
  isError: S.Boolean,
  content: S.Array(S.Struct({ type: S.String, text: S.String })),
  structuredContent: S.Record(S.String, S.Unknown),
});

const ExplainPayloadSchema = S.Struct({
  ok: S.Boolean,
  code: S.String,
  formatted: S.String,
});

const ErrorPayloadSchema = S.Struct({
  ok: S.Boolean,
  code: S.String,
});

const AnalyzePayloadSchema = S.Struct({
  ok: S.Boolean,
  appliedFixes: S.Number,
  fixes: S.Array(S.Unknown),
  findings: S.Array(
    S.Struct({
      code: S.String,
      remediation: S.Struct({ after: S.String }),
    })
  ),
});

const BoundaryPayloadSchema = S.Struct({
  ok: S.Boolean,
  accepted: S.Boolean,
  diagnostics: S.Array(
    S.Struct({
      code: S.String,
      remediation: S.Struct({
        code: S.String,
        before: S.String,
        after: S.String,
      }),
    })
  ),
});

const RpcLineSchema = S.fromJsonString(
  S.Struct({
    id: S.Union([S.Number, S.String, S.Null]),
    result: S.Unknown,
  })
);

const UnknownJson = S.fromJsonString(S.Unknown);
const encodeJson = S.encodeUnknownSync(UnknownJson);
const send = (payload: unknown) => handleMcpLine(encodeJson(payload));

describe("proofseam mcp diagnostics server", () => {
  it.effect(
    "handles initialize, notifications, ping, tools/list, and JSON-RPC error codes",
    () =>
      E.gen(function* () {
        const init = yield* send({
          jsonrpc: "2.0",
          id: 1,
          method: "initialize",
          params: {},
        });
        assert.isNotNull(init);
        assert.strictEqual(init.id, 1);
        assert.deepStrictEqual(init.result, {
          protocolVersion: MCP_PROTOCOL_VERSION,
          capabilities: { tools: {} },
          serverInfo: { name: "proofseam", version: "1.0.0" },
        });

        const notif = yield* send({
          jsonrpc: "2.0",
          method: "notifications/initialized",
        });
        assert.isNull(notif);

        const ping = yield* send({ jsonrpc: "2.0", id: "p1", method: "ping" });
        assert.deepStrictEqual(ping?.result, {});

        const list = yield* send({
          jsonrpc: "2.0",
          id: 2,
          method: "tools/list",
        });
        const decodedList = yield* S.decodeUnknownEffect(ToolListSchema)(
          list?.result
        );
        assert.deepStrictEqual(
          A.map(decodedList.tools, (t) => t.name),
          ["proofseam_explain", "proofseam_analyze", "proofseam_gate_boundary"]
        );

        const parseErr = yield* handleMcpLine("{bad json");
        assert.strictEqual(parseErr?.error?.code, -32700);

        const invalidReq = yield* send({ id: 3, method: "ping" });
        assert.strictEqual(invalidReq?.error?.code, -32600);

        const notFound = yield* send({
          jsonrpc: "2.0",
          id: 4,
          method: "unknown/method",
        });
        assert.strictEqual(notFound?.error?.code, -32601);

        const badTool = yield* send({
          jsonrpc: "2.0",
          id: 5,
          method: "tools/call",
          params: { name: "nope", arguments: {} },
        });
        assert.strictEqual(badTool?.error?.code, -32602);
      })
  );

  it.effect(
    "serves proofseam_explain for every PROOFSEAM_* diagnostic code and rejects unknown codes",
    () =>
      E.gen(function* () {
        yield* E.forEach(
          CLI_DIAGNOSTIC_CODES,
          (code) =>
            E.gen(function* () {
              const res = yield* send({
                jsonrpc: "2.0",
                id: code,
                method: "tools/call",
                params: { name: "proofseam_explain", arguments: { code } },
              });
              const out = yield* S.decodeUnknownEffect(ToolCallSchema)(
                res?.result
              );
              assert.isFalse(out.isError, code);
              const payload = yield* S.decodeUnknownEffect(
                ExplainPayloadSchema
              )(out.structuredContent);
              assert.strictEqual(payload.ok, true, code);
              assert.strictEqual(payload.code, code);
              assert.isTrue(Str.includes("Before:")(payload.formatted));
              const contentDecoded = yield* S.decodeEffect(UnknownJson)(
                out.content[0]?.text ?? "{}"
              );
              assert.deepStrictEqual(contentDecoded, out.structuredContent);
            }),
          { concurrency: 1 }
        );

        const unknown = yield* send({
          jsonrpc: "2.0",
          id: "u",
          method: "tools/call",
          params: {
            name: "proofseam_explain",
            arguments: { code: "PROOFSEAM_NO_SUCH_CODE" },
          },
        });
        const uOut = yield* S.decodeUnknownEffect(ToolCallSchema)(
          unknown?.result
        );
        assert.isTrue(uOut.isError);
        const uPayload = yield* S.decodeUnknownEffect(ErrorPayloadSchema)(
          uOut.structuredContent
        );
        assert.strictEqual(uPayload.code, "PROOFSEAM_UNKNOWN_DIAGNOSTIC");
      })
  );

  it.effect(
    "serves proofseam_analyze and proofseam_gate_boundary with remediation hints",
    () =>
      E.gen(function* () {
        const root = tree({
          "src/seam.ts":
            'export const fn = new Function("x", "return x");\nexport const fee = (x: number) => x * 0.05;\n',
        });

        const analyzeDry = yield* send({
          jsonrpc: "2.0",
          id: 10,
          method: "tools/call",
          params: {
            name: "proofseam_analyze",
            arguments: { cwd: root, preview: true, fix: true, dryRun: true },
          },
        });
        const aOut = yield* S.decodeUnknownEffect(ToolCallSchema)(
          analyzeDry?.result
        );
        assert.isFalse(aOut.isError);
        const aPayload = yield* S.decodeUnknownEffect(AnalyzePayloadSchema)(
          aOut.structuredContent
        );
        assert.isTrue(aPayload.ok);
        assert.strictEqual(aPayload.appliedFixes, 0);
        assert.strictEqual(aPayload.fixes.length, 1);
        assert.strictEqual(aPayload.findings[0]?.code, "PROOFSEAM_UNSAFE_CODE");
        assert.isAbove(aPayload.findings[0]?.remediation.after.length ?? 0, 0);

        const boundary = yield* send({
          jsonrpc: "2.0",
          id: 11,
          method: "tools/call",
          params: {
            name: "proofseam_gate_boundary",
            arguments: {
              cwd: root,
              roots: ["src/seam.ts"],
              seamDependencies: { require: true },
            },
          },
        });
        const bOut = yield* S.decodeUnknownEffect(ToolCallSchema)(
          boundary?.result
        );
        assert.isFalse(bOut.isError);
        const bPayload = yield* S.decodeUnknownEffect(BoundaryPayloadSchema)(
          bOut.structuredContent
        );
        assert.isFalse(bPayload.accepted);
        assert.isTrue(
          A.some(
            bPayload.diagnostics,
            (d) =>
              d.code === "PROOFSEAM_FLOAT_ARITHMETIC" &&
              d.remediation.code === "PROOFSEAM_FLOAT_ARITHMETIC" &&
              d.remediation.after.length > 0
          )
        );

        const badAnalyze = yield* send({
          jsonrpc: "2.0",
          id: 12,
          method: "tools/call",
          params: {
            name: "proofseam_analyze",
            arguments: { cwd: root, dryRun: true },
          },
        });
        const baOut = yield* S.decodeUnknownEffect(ToolCallSchema)(
          badAnalyze?.result
        );
        assert.isTrue(baOut.isError);
        const baPayload = yield* S.decodeUnknownEffect(ErrorPayloadSchema)(
          baOut.structuredContent
        );
        assert.strictEqual(baPayload.code, "PROOFSEAM_ANALYZE_USAGE");

        const badArgs = yield* send({
          jsonrpc: "2.0",
          id: 13,
          method: "tools/call",
          params: {
            name: "proofseam_gate_boundary",
            arguments: { extra: true },
          },
        });
        const bgOut = yield* S.decodeUnknownEffect(ToolCallSchema)(
          badArgs?.result
        );
        assert.isTrue(bgOut.isError);
        const bgPayload = yield* S.decodeUnknownEffect(ErrorPayloadSchema)(
          bgOut.structuredContent
        );
        assert.strictEqual(bgPayload.code, "PROOFSEAM_INVALID_ARGUMENT");
      })
  );

  it.effect("validates mcp help flag through runCli", () =>
    E.gen(function* () {
      const help = yield* runCli(["mcp", "--help"]);
      assert.strictEqual(help.exitCode, 0);
      assert.strictEqual(help.output, MCP_USAGE);
    }).pipe(E.provide(NodeServices.layer))
  );

  it("serves newline-delimited JSON-RPC over stdio in proofseam mcp subprocess", () => {
    const input = A.join(
      [
        encodeJson({ jsonrpc: "2.0", id: 1, method: "initialize" }),
        encodeJson({
          jsonrpc: "2.0",
          method: "notifications/initialized",
        }),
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
    const proc = spawnSync("bun", [CLI, "mcp"], {
      cwd: REPO,
      input,
      encoding: "utf8",
      timeout: 60_000,
    });
    assert.strictEqual(proc.status, 0, proc.stderr);
    assert.strictEqual(proc.stderr, "");
    const lines = A.filter(Str.split("\n")(Str.trim(proc.stdout)), Boolean);
    assert.strictEqual(lines.length, 2);
    const r1 = S.decodeSync(RpcLineSchema)(lines[0] ?? "");
    const r2 = S.decodeSync(RpcLineSchema)(lines[1] ?? "");
    assert.strictEqual(r1.id, 1);
    assert.strictEqual(r2.id, 2);
    const r2Out = S.decodeUnknownSync(ToolCallSchema)(r2.result);
    assert.strictEqual(
      S.decodeUnknownSync(ExplainPayloadSchema)(r2Out.structuredContent).code,
      "PROOFSEAM_FLOAT_ARITHMETIC"
    );
  });
});
