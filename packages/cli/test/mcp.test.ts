import { assert, describe, it } from "@effect/vitest";
import {
  CLI_DIAGNOSTIC_CODES,
  handleMcpLine,
  MCP_PROTOCOL_VERSION,
} from "@proofseam/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/Schema";
import * as T from "effect/String";

import * as H from "./cli-test-helpers.ts";

const send = (p: unknown) => handleMcpLine(H.encJson(p));
const call = (id: string | number, name: string, args: unknown) =>
  send({
    jsonrpc: "2.0",
    id,
    method: "tools/call",
    params: { name, arguments: args },
  });
const Rec = S.Record(S.String, S.Unknown);
const obj = S.decodeUnknownSync(Rec);
const dec = <X, I>(s: S.Codec<X, I>) => S.decodeUnknownEffect(s);
const tool = (res: unknown) => {
  const d = S.decodeUnknownSync(
    S.Struct({ isError: S.Boolean, structuredContent: Rec })
  )(obj(obj(res)["result"]));
  return { isError: d.isError, p: d.structuredContent };
};
const ErrP = dec(S.Struct({ code: S.String }));
const ExpP = dec(S.Struct({ code: S.String, formatted: S.String }));
const AzP = dec(
  S.Struct({
    ok: S.Boolean,
    fixes: S.Array(S.Unknown),
    findings: S.Array(S.Struct({ code: S.String })),
  })
);
const BdP = dec(
  S.Struct({
    accepted: S.Boolean,
    diagnostics: S.Array(S.Struct({ code: S.String })),
  })
);
const RpcId = S.fromJsonString(S.Struct({ id: S.Number }));

describe("proofseam mcp server", () => {
  it.effect("handles lifecycle, tool list, and RPC errors", () =>
    E.gen(function* () {
      H.deq(
        (yield* send({ jsonrpc: "2.0", id: 1, method: "initialize" }))?.result,
        {
          protocolVersion: MCP_PROTOCOL_VERSION,
          capabilities: { tools: {} },
          serverInfo: { name: "proofseam", version: "1.0.2" },
        }
      );
      H.eq(
        yield* send({ jsonrpc: "2.0", method: "notifications/initialized" }),
        null
      );
      H.deq(
        (yield* send({ jsonrpc: "2.0", id: 2, method: "ping" }))?.result,
        {}
      );
      const list = yield* dec(
        S.Struct({ tools: S.Array(S.Struct({ name: S.String })) })
      )((yield* send({ jsonrpc: "2.0", id: 3, method: "tools/list" }))?.result);
      H.deq(
        A.map(list.tools, (t) => t.name),
        ["proofseam_explain", "proofseam_analyze", "proofseam_gate_boundary"]
      );
      H.eq((yield* handleMcpLine("{bad"))?.error?.code, -32700);
      H.eq(
        (yield* send({ jsonrpc: "2.0", id: 4, method: "nope" }))?.error?.code,
        -32601
      );
      H.eq((yield* call(5, "nope", {}))?.error?.code, -32602);
    })
  );

  it.effect("serves explain, analyze, and boundary tools", () =>
    E.gen(function* () {
      for (const code of CLI_DIAGNOSTIC_CODES) {
        const o = tool(yield* call(code, "proofseam_explain", { code }));
        const p = yield* ExpP(o.p);
        H.eq(
          !o.isError &&
            p.code === code &&
            H.has({ s: p.formatted, sub: "Before:" }),
          true,
          code
        );
      }
      H.eq(
        (yield* ErrP(
          tool(yield* call("u", "proofseam_explain", { code: "NO_SUCH" })).p
        )).code,
        "PROOFSEAM_UNKNOWN_DIAGNOSTIC"
      );
      const root = H.tree({
        "src/seam.ts":
          'export const fn = new Function("x", "return x");\nexport const fee = (x: number) => x * 0.05;\n',
      });
      const ao = tool(
        yield* call(10, "proofseam_analyze", {
          cwd: root,
          preview: true,
          fix: true,
          dryRun: true,
        })
      );
      const az = yield* AzP(ao.p);
      H.ok(
        !ao.isError &&
          az.ok &&
          az.fixes.length === 1 &&
          az.findings[0]?.code === "PROOFSEAM_UNSAFE_CODE"
      );
      const bd = yield* BdP(
        tool(
          yield* call(11, "proofseam_gate_boundary", {
            cwd: root,
            roots: ["src/seam.ts"],
            seamDependencies: { require: true },
          })
        ).p
      );
      H.ok(
        !bd.accepted &&
          A.some(bd.diagnostics, (d) => d.code === "PROOFSEAM_FLOAT_ARITHMETIC")
      );
      H.eq(
        (yield* ErrP(
          tool(
            yield* call(12, "proofseam_analyze", { cwd: root, dryRun: true })
          ).p
        )).code,
        "PROOFSEAM_ANALYZE_USAGE"
      );
    })
  );

  it("serves JSON-RPC over stdio", () => {
    const input = A.join(
      [
        H.encJson({ jsonrpc: "2.0", id: 1, method: "initialize" }),
        H.encJson({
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
    const p = H.bin({ args: ["mcp"], input });
    const ls = T.split("\n")(T.trim(p.stdout));
    assert.isTrue(
      p.status === 0 && p.stderr === "" && ls.length === 2,
      p.stderr
    );
    assert.strictEqual(S.decodeSync(RpcId)(ls[1] ?? "{}").id, 2);
  });
});
