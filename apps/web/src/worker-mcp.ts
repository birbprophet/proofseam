import { Schema } from "effect";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import { SITE_URL, SUBPAGES } from "./pages.ts";
import records from "./records.json" with { type: "json" };

type ExampleKey = keyof typeof records;

interface ExampleMeta {
  readonly key: ExampleKey;
  readonly chapter: string;
  readonly label: string;
  readonly summary: string;
}

export const EXAMPLE_LIST: readonly ExampleMeta[] = [
  {
    key: "base",
    chapter: "Implication",
    label: "P ↔ Q",
    summary: "Identical biconditional statement.",
  },
  {
    key: "onlyif",
    chapter: "Implication",
    label: "P → Q",
    summary: "Drops the reverse implication Q → P.",
  },
  {
    key: "if",
    chapter: "Implication",
    label: "Q → P",
    summary: "Drops the forward implication P → Q with a witness.",
  },
  {
    key: "limit0",
    chapter: "Bounds",
    label: "y < 8",
    summary: "Original strict upper bound on Nat.",
  },
  {
    key: "limit1",
    chapter: "Bounds",
    label: "y ≤ 8",
    summary: "Relaxes upper bound to include 8.",
  },
  {
    key: "limit2",
    chapter: "Bounds",
    label: "y ≤ 7",
    summary: "Different notation describing the exact same bound on Nat.",
  },
  {
    key: "step0",
    chapter: "Progress",
    label: "n < y",
    summary: "Original strict progress guarantee.",
  },
  {
    key: "step1",
    chapter: "Progress",
    label: "n ≤ y",
    summary: "Allows returning the input unchanged.",
  },
  {
    key: "step2",
    chapter: "Progress",
    label: "y = n + 1",
    summary: "Stronger exact-step theorem.",
  },
];

const EXAMPLE_BY_KEY = new Map<string, ExampleMeta>(
  Arr.map(EXAMPLE_LIST, (item) => [item.key, item] as const)
);

export const SECURITY_HEADERS = {
  "X-Content-Type-Options": "nosniff",
  "Referrer-Policy": "strict-origin-when-cross-origin",
  "Permissions-Policy": "camera=(), microphone=(), geolocation=()",
  "Strict-Transport-Security": "max-age=31536000; includeSubDomains",
} as const;

export const CORS_HEADERS = {
  "Access-Control-Allow-Origin": "*",
  "Access-Control-Allow-Methods": "GET, POST, OPTIONS",
  "Access-Control-Allow-Headers": "Content-Type, Accept",
} as const;

const decodeUnknownJson = Schema.decodeUnknownOption(
  Schema.fromJsonString(Schema.Record(Schema.String, Schema.Unknown))
);
const encodePrettyJson = Schema.encodeSync(
  Schema.fromJsonString(Schema.Unknown, { space: 2 })
);

const McpRequestSchema = Schema.Struct({
  id: Schema.optionalKey(Schema.Unknown),
  method: Schema.String,
  params: Schema.optionalKey(
    Schema.Struct({
      name: Schema.optionalKey(Schema.String),
      arguments: Schema.optionalKey(
        Schema.Record(Schema.String, Schema.Unknown)
      ),
    })
  ),
});
const decodeMcpRequest = Schema.decodeUnknownOption(McpRequestSchema);

const jsonResponse = (
  data: unknown,
  status = 200,
  extra: Readonly<Record<string, string>> = {}
): Response =>
  new Response(encodePrettyJson(data) + "\n", {
    status,
    headers: {
      ...SECURITY_HEADERS,
      ...CORS_HEADERS,
      "Content-Type": "application/json; charset=utf-8",
      "Cache-Control": "public, max-age=300",
      ...extra,
    },
  });

const parseRecordResult = (raw: string): Record<string, unknown> =>
  Option.getOrElse(decodeUnknownJson(raw), () => ({}));

export const listExamplesData = () =>
  Arr.map(EXAMPLE_LIST, (meta) => {
    const record = records[meta.key];
    const parsed = parseRecordResult(record.stdout);
    return {
      key: meta.key,
      chapter: meta.chapter,
      label: meta.label,
      summary: meta.summary,
      verdict: typeof parsed.verdict === "string" ? parsed.verdict : "UNKNOWN",
      blocking: parsed.blocking === true,
      exitCode: record.code,
      url: `${SITE_URL}/api/examples/${meta.key}`,
    };
  });

export const getExampleData = (key: string) => {
  const meta = EXAMPLE_BY_KEY.get(key);
  if (meta === undefined) return undefined;
  const record = records[meta.key];
  return {
    key: meta.key,
    chapter: meta.chapter,
    label: meta.label,
    summary: meta.summary,
    code: record.code,
    base: record.base,
    head: record.head,
    result: parseRecordResult(record.stdout),
  };
};

interface SearchResult {
  readonly title: string;
  readonly url: string;
  readonly kind: string;
  readonly snippet: string;
}

const searchIndex = (): readonly SearchResult[] => [
  {
    title: "Proofseam · Catch silent spec drift",
    url: `${SITE_URL}/`,
    kind: "page",
    snippet:
      "Interactive demo comparing Lean 4 specifications across Implication, Bounds, and Progress.",
  },
  ...Arr.map(SUBPAGES, (page) => ({
    title: page.title,
    url: `${SITE_URL}${page.path}`,
    kind: "page",
    snippet: page.description,
  })),
  ...Arr.map(listExamplesData(), (ex) => ({
    title: `${ex.chapter}: ${ex.label} (${ex.verdict})`,
    url: ex.url,
    kind: "example",
    snippet: `${ex.summary} Exit code ${ex.exitCode}.`,
  })),
];

export const runSearch = (rawQuery: string): readonly SearchResult[] => {
  const q = Str.toLowerCase(Str.trim(rawQuery));
  const entries = searchIndex();
  if (q.length === 0) return entries;
  const terms = Arr.filter(Str.split(/\s+/)(q), (term) => term.length > 0);
  return Arr.filter(entries, (item) => {
    const haystack = Str.toLowerCase(
      `${item.title} ${item.kind} ${item.snippet} ${item.url}`
    );
    return Arr.every(terms, (term) => Str.includes(term)(haystack));
  });
};

const formatSearchMarkdown = (
  query: string,
  results: readonly SearchResult[]
): string => {
  const lines = [
    `# Search Results${query.length > 0 ? `: ${query}` : ""}`,
    "",
    `Found ${results.length} result${results.length === 1 ? "" : "s"}.`,
    "",
    ...Arr.map(
      results,
      (r) => `- [${r.title}](${r.url}) (${r.kind}) — ${r.snippet}`
    ),
    "",
  ];
  return Arr.join(lines, "\n");
};

const MCP_TOOLS = [
  {
    name: "list_examples",
    description:
      "List all recorded Lean 4 specification-drift examples with verdicts and CLI exit codes.",
    annotations: {
      readOnlyHint: true,
      idempotentHint: true,
      destructiveHint: false,
      openWorldHint: false,
    },
    inputSchema: {
      type: "object",
      properties: {},
    },
  },
  {
    name: "get_example",
    description:
      "Fetch base.lean, head.lean, CLI exit code, and full JSON verdict for one recorded example.",
    annotations: {
      readOnlyHint: true,
      idempotentHint: true,
      destructiveHint: false,
      openWorldHint: false,
    },
    inputSchema: {
      type: "object",
      properties: {
        key: {
          type: "string",
          enum: Arr.map(EXAMPLE_LIST, (e) => e.key),
          description: "Recorded example key.",
        },
      },
      required: ["key"],
    },
  },
  {
    name: "search_proofseam",
    description: "Search Proofseam documentation pages and recorded examples.",
    annotations: {
      readOnlyHint: true,
      idempotentHint: true,
      destructiveHint: false,
      openWorldHint: false,
    },
    inputSchema: {
      type: "object",
      properties: {
        query: {
          type: "string",
          description: "Search query string.",
        },
      },
      required: ["query"],
    },
  },
  {
    name: "explain_assurance_rungs",
    description:
      "Explain Proofseam's Differential, SMT-Bounded, and Kernel-Proven assurance rungs.",
    annotations: {
      readOnlyHint: true,
      idempotentHint: true,
      destructiveHint: false,
      openWorldHint: false,
    },
    inputSchema: {
      type: "object",
      properties: {},
    },
  },
] as const;

const ASSURANCE_RUNGS = {
  rungs: [
    {
      name: "Differential",
      establishes:
        "Candidate matches an executable oracle over finite inputs and traces.",
      limit:
        "Does not establish source-level proof or mutation floor on trace-diff alone.",
    },
    {
      name: "SMT-Bounded",
      establishes:
        "Bounded schema, migration, transition, invariant, or arithmetic checks hold in the explored domain.",
      limit: "Unmodeled effects and values outside bounds are not covered.",
    },
    {
      name: "Kernel-Proven",
      establishes:
        "Lean kernel replay evidence over the exact artifact or module.",
      limit: "Single kernel does not satisfy a multi-kernel quorum policy.",
    },
  ],
} as const;

const mcpToolResult = (id: unknown, payload: unknown, isError = false) =>
  jsonResponse({
    jsonrpc: "2.0",
    id,
    result: {
      isError,
      content: [
        {
          type: "text",
          text: encodePrettyJson(payload),
        },
      ],
    },
  });

export const handleMcp = async (request: Request): Promise<Response> => {
  if (request.method === "OPTIONS") {
    return new Response(null, { status: 204, headers: CORS_HEADERS });
  }
  if (request.method !== "POST") {
    return jsonResponse(
      {
        name: "com.proofseam/replay",
        transport: "streamable-http",
        serverCard: `${SITE_URL}/.well-known/mcp/server-card.json`,
        tools: Arr.map(MCP_TOOLS, (t) => t.name),
      },
      200
    );
  }
  let rawBody: unknown;
  try {
    rawBody = await request.json();
  } catch {
    return jsonResponse(
      {
        jsonrpc: "2.0",
        id: null,
        error: { code: -32700, message: "Parse error" },
      },
      400
    );
  }
  const decoded = decodeMcpRequest(rawBody);
  if (Option.isNone(decoded)) {
    return jsonResponse(
      {
        jsonrpc: "2.0",
        id: null,
        error: { code: -32600, message: "Invalid Request" },
      },
      400
    );
  }
  const msg = decoded.value;
  const id = msg.id ?? null;
  const method = msg.method;
  if (method === "notifications/initialized") {
    return new Response(null, { status: 202, headers: CORS_HEADERS });
  }
  if (method === "initialize") {
    return jsonResponse({
      jsonrpc: "2.0",
      id,
      result: {
        protocolVersion: "2025-03-26",
        capabilities: { tools: {} },
        serverInfo: {
          name: "com.proofseam/replay",
          version: "1.0.0",
        },
      },
    });
  }
  if (method === "ping") {
    return jsonResponse({ jsonrpc: "2.0", id, result: {} });
  }
  if (method === "tools/list") {
    return jsonResponse({
      jsonrpc: "2.0",
      id,
      result: { tools: MCP_TOOLS },
    });
  }
  if (method === "tools/call") {
    const toolName = msg.params?.name ?? "";
    const args = msg.params?.arguments ?? {};
    if (toolName === "list_examples") {
      return mcpToolResult(id, { examples: listExamplesData() });
    }
    if (toolName === "get_example") {
      const key = typeof args.key === "string" ? args.key : "";
      const found = getExampleData(key);
      if (found === undefined) {
        return mcpToolResult(
          id,
          { error: `Unknown example key: ${key}` },
          true
        );
      }
      return mcpToolResult(id, found);
    }
    if (toolName === "search_proofseam") {
      const q = typeof args.query === "string" ? args.query : "";
      return mcpToolResult(id, { query: q, results: runSearch(q) });
    }
    if (toolName === "explain_assurance_rungs") {
      return mcpToolResult(id, ASSURANCE_RUNGS);
    }
    return jsonResponse({
      jsonrpc: "2.0",
      id,
      error: { code: -32601, message: `Unknown tool: ${toolName}` },
    });
  }
  return jsonResponse({
    jsonrpc: "2.0",
    id,
    error: { code: -32601, message: `Method not found: ${method}` },
  });
};

export const mcpResponse = { formatSearchMarkdown, jsonResponse };
