import { Schema } from "effect";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import {
  REPO_URL,
  SITE_URL,
  SUBPAGES,
  renderHomeMarkdown,
  renderSubpageMarkdown,
} from "../src/pages.ts";
import records from "../src/records.json" with { type: "json" };

interface AssetsFetcher {
  readonly fetch: (request: Request) => Promise<Response>;
}

interface Env {
  readonly ASSETS: AssetsFetcher;
}

type ExampleKey = keyof typeof records;

interface ExampleMeta {
  readonly key: ExampleKey;
  readonly chapter: string;
  readonly label: string;
  readonly summary: string;
}

const EXAMPLE_LIST: readonly ExampleMeta[] = [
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

const LINK_HEADER = Arr.join(
  [
    '</.well-known/api-catalog>; rel="api-catalog"',
    '</openapi.json>; rel="service-desc"',
    '</.well-known/mcp/server-card.json>; rel="service-desc"',
    '</.well-known/agent-skills/index.json>; rel="describedby"',
    '</.well-known/ai-catalog.json>; rel="ai-catalog"',
    '</llms.txt>; rel="describedby"',
    '</sitemap.xml>; rel="sitemap"',
  ],
  ", "
);

const ROBOTS_TXT = `User-agent: *
Allow: /
Content-Signal: search=yes, ai-input=yes, ai-train=yes

User-agent: GPTBot
Allow: /

User-agent: OAI-SearchBot
Allow: /

User-agent: ChatGPT-User
Allow: /

User-agent: ClaudeBot
Allow: /

User-agent: Claude-User
Allow: /

User-agent: PerplexityBot
Allow: /

User-agent: Google-Extended
Allow: /

User-agent: Applebot-Extended
Allow: /

User-agent: anthropic-ai
Allow: /

User-agent: CCBot
Allow: /

Sitemap: ${SITE_URL}/sitemap.xml
`;

const SECURITY_HEADERS = {
  "X-Content-Type-Options": "nosniff",
  "Referrer-Policy": "strict-origin-when-cross-origin",
  "Permissions-Policy": "camera=(), microphone=(), geolocation=()",
  "Strict-Transport-Security": "max-age=31536000; includeSubDomains",
} as const;

const CORS_HEADERS = {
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

const parseQ = (part: string): number => {
  const match = /;\s*q\s*=\s*([0-9.]+)/i.exec(part);
  if (match === null) return 1;
  const val = Number.parseFloat(match[1]);
  return Number.isFinite(val) ? val : 0;
};

const wantsMarkdown = (accept: string | null): boolean => {
  if (accept === null || accept.length === 0) return false;
  const parts = Arr.map(Str.split(",")(accept), (p) =>
    Str.toLowerCase(Str.trim(p))
  );
  let mdQ = -1;
  let htmlQ = -1;
  for (const part of parts) {
    if (Str.startsWith("text/markdown")(part))
      mdQ = Math.max(mdQ, parseQ(part));
    if (Str.startsWith("text/html")(part))
      htmlQ = Math.max(htmlQ, parseQ(part));
  }
  return mdQ > 0 && mdQ >= htmlQ;
};

const acceptsHtml = (accept: string | null): boolean =>
  accept !== null && Str.includes("text/html")(Str.toLowerCase(accept));

const estimateTokens = (text: string): string =>
  String(Math.max(1, Math.ceil(text.length / 4)));

const withHeaders = (
  response: Response,
  extra: Readonly<Record<string, string>>
): Response => {
  const headers = new Headers(response.headers);
  for (const [k, v] of Rec.toEntries(SECURITY_HEADERS)) {
    if (!headers.has(k)) headers.set(k, v);
  }
  for (const [k, v] of Rec.toEntries(extra)) {
    headers.set(k, v);
  }
  return new Response(response.body, {
    status: response.status,
    statusText: response.statusText,
    headers,
  });
};

const markdownResponse = (
  body: string,
  status = 200,
  extra: Readonly<Record<string, string>> = {}
): Response =>
  new Response(body, {
    status,
    headers: {
      ...SECURITY_HEADERS,
      "Content-Type": "text/markdown; charset=utf-8",
      Vary: "Accept",
      Link: LINK_HEADER,
      "Content-Signal": "search=yes, ai-input=yes, ai-train=yes",
      "x-markdown-tokens": estimateTokens(body),
      "Cache-Control": "public, max-age=300",
      ...extra,
    },
  });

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

const listExamplesData = () =>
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

const getExampleData = (key: string) => {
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
    title: "Proofseam · Compare Lean specifications",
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

const runSearch = (rawQuery: string): readonly SearchResult[] => {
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

const handleMcp = async (request: Request): Promise<Response> => {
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

const subpageByPath = new Map(Arr.map(SUBPAGES, (p) => [p.path, p] as const));

const renderNotFoundMarkdown = (pathname: string): string =>
  Arr.join(
    [
      "# 404 Not Found",
      "",
      `No Proofseam page or API endpoint exists at \`${pathname}\`.`,
      "",
      "## Available entrypoints",
      "",
      "- [Home](https://www.proofseam.com/)",
      "- [Documentation](https://www.proofseam.com/docs)",
      "- [llms.txt](https://www.proofseam.com/llms.txt)",
      "- [OpenAPI 3.1](https://www.proofseam.com/openapi.json)",
      "- [Search](https://www.proofseam.com/.well-known/search?q=proofseam)",
      "- [Recorded examples](https://www.proofseam.com/api/examples)",
      "",
    ],
    "\n"
  );

const escapePath = (value: string): string =>
  Str.replaceAll(
    ">",
    "&gt;"
  )(Str.replaceAll("<", "&lt;")(Str.replaceAll("&", "&amp;")(value)));

const renderNotFoundHtml = (pathname: string): string =>
  `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Not Found · Proofseam</title><meta name="robots" content="noindex"><link rel="icon" href="/favicon.svg" type="image/svg+xml"><style>body{margin:0;background:#070d1b;color:#f2f6ff;font:17px/1.6 system-ui,sans-serif;padding:64px 24px}.wrap{max-width:640px;margin:auto}a{color:#99caff}code{color:#ffaf80}</style></head><body><main class="wrap"><h1>404 Not Found</h1><p>No Proofseam page or endpoint exists at <code>${escapePath(pathname)}</code>.</p><ul><li><a href="/">Home</a></li><li><a href="/docs">Documentation</a></li><li><a href="/llms.txt">llms.txt</a></li><li><a href="/openapi.json">OpenAPI 3.1</a></li><li><a href="/api/examples">Recorded examples API</a></li></ul></main></body></html>`;

const handleApi = (url: URL, request: Request): Response | undefined => {
  const path = url.pathname;
  if (
    request.method === "OPTIONS" &&
    (Str.startsWith("/api/")(path) || path === "/.well-known/search")
  ) {
    return new Response(null, { status: 204, headers: CORS_HEADERS });
  }
  if (path === "/api/status") {
    return jsonResponse({
      name: "proofseam-site",
      version: "1.0.0",
      toolchain: "leanprover/lean4:v4.36.0",
      license: "Apache-2.0",
      repository: REPO_URL,
      examplesCount: EXAMPLE_LIST.length,
      links: {
        openapi: `${SITE_URL}/openapi.json`,
        apiCatalog: `${SITE_URL}/.well-known/api-catalog`,
        mcpServerCard: `${SITE_URL}/.well-known/mcp/server-card.json`,
        llms: `${SITE_URL}/llms.txt`,
      },
    });
  }
  if (path === "/api/examples") {
    return jsonResponse({ examples: listExamplesData() });
  }
  if (Str.startsWith("/api/examples/")(path)) {
    const key = decodeURIComponent(Str.slice("/api/examples/".length)(path));
    const found = getExampleData(key);
    if (found === undefined) {
      return jsonResponse(
        {
          error: `Unknown example key: ${key}`,
          availableKeys: Arr.map(EXAMPLE_LIST, (e) => e.key),
        },
        404
      );
    }
    return jsonResponse(found);
  }
  if (path === "/api/search") {
    const q = url.searchParams.get("q") ?? "";
    return jsonResponse({ query: q, results: runSearch(q) });
  }
  if (path === "/.well-known/search") {
    const q = url.searchParams.get("q") ?? "";
    const results = runSearch(q);
    if (wantsMarkdown(request.headers.get("Accept"))) {
      return markdownResponse(formatSearchMarkdown(q, results), 200, {
        "Accept-Query": "q",
      });
    }
    return jsonResponse({ query: q, results }, 200, { "Accept-Query": "q" });
  }
  return undefined;
};

export default {
  async fetch(request: Request, env: Env): Promise<Response> {
    const url = new URL(request.url);
    const rawPath = url.pathname;
    const path =
      rawPath.length > 1 && Str.endsWith("/")(rawPath)
        ? Str.slice(0, -1)(rawPath)
        : rawPath;
    const accept = request.headers.get("Accept");

    if (path === "/mcp") {
      return handleMcp(request);
    }

    const apiResponse = handleApi(url, request);
    if (apiResponse !== undefined) return apiResponse;

    if (path === "/robots.txt") {
      return new Response(ROBOTS_TXT, {
        status: 200,
        headers: {
          ...SECURITY_HEADERS,
          "Content-Type": "text/plain; charset=utf-8",
          "Cache-Control": "public, max-age=3600",
          "Content-Signal": "search=yes, ai-input=yes, ai-train=yes",
        },
      });
    }

    if (
      path === "/" &&
      (url.searchParams.get("mode") === "agent" || wantsMarkdown(accept))
    ) {
      return markdownResponse(renderHomeMarkdown());
    }

    const subpage = subpageByPath.get(path);
    if (subpage !== undefined && wantsMarkdown(accept)) {
      return markdownResponse(renderSubpageMarkdown(subpage));
    }

    const assetResponse = await env.ASSETS.fetch(request);

    if (assetResponse.status === 404) {
      if (wantsMarkdown(accept) || !acceptsHtml(accept)) {
        return markdownResponse(renderNotFoundMarkdown(rawPath), 404);
      }
      return new Response(renderNotFoundHtml(rawPath), {
        status: 404,
        headers: {
          ...SECURITY_HEADERS,
          "Content-Type": "text/html; charset=utf-8",
          Vary: "Accept",
          Link: LINK_HEADER,
        },
      });
    }

    if (path === "/.well-known/api-catalog") {
      return withHeaders(assetResponse, {
        "Content-Type": "application/linkset+json; charset=utf-8",
        "Cache-Control": "public, max-age=3600",
      });
    }

    if (
      path === "/.well-known/ai-catalog.json" ||
      path === "/.well-known/ard.json" ||
      path === "/.well-known/agent-card.json" ||
      path === "/.well-known/mcp/server-card.json" ||
      path === "/.well-known/mcp.json" ||
      path === "/.well-known/agent-skills/index.json" ||
      path === "/openapi.json"
    ) {
      return withHeaders(assetResponse, {
        "Content-Type": "application/json; charset=utf-8",
        "Cache-Control": "public, max-age=3600",
      });
    }

    if (path === "/llms.txt" || path === "/llms-full.txt") {
      return withHeaders(assetResponse, {
        "Content-Type": "text/plain; charset=utf-8",
        "Cache-Control": "public, max-age=3600",
        "Content-Signal": "search=yes, ai-input=yes, ai-train=yes",
      });
    }

    if (path === "/auth.md") {
      return withHeaders(assetResponse, {
        "Content-Type": "text/markdown; charset=utf-8",
        "Cache-Control": "public, max-age=3600",
        "Content-Signal": "search=yes, ai-input=yes, ai-train=yes",
      });
    }

    const contentType = assetResponse.headers.get("Content-Type") ?? "";
    if (
      Str.includes("text/html")(contentType) ||
      path === "/" ||
      path === "/index.html" ||
      subpage !== undefined
    ) {
      return withHeaders(assetResponse, {
        Link: LINK_HEADER,
        Vary: "Accept",
        "Content-Signal": "search=yes, ai-input=yes, ai-train=yes",
        "Cache-Control": "public, max-age=0, must-revalidate",
      });
    }

    return withHeaders(assetResponse, {});
  },
};
