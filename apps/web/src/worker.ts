import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import {
  REPO_URL,
  SITE_URL,
  SUBPAGES,
  renderHomeMarkdown,
  renderSubpageMarkdown,
} from "./pages.ts";
import {
  CORS_HEADERS,
  EXAMPLE_LIST,
  getExampleData,
  handleMcp,
  listExamplesData,
  mcpResponse,
  runSearch,
  SECURITY_HEADERS,
} from "./worker-mcp.ts";

const { formatSearchMarkdown, jsonResponse } = mcpResponse;

interface AssetsFetcher {
  readonly fetch: (request: Request) => Promise<Response>;
}

interface Env {
  readonly ASSETS: AssetsFetcher;
}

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
