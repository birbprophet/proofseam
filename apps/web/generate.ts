import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { copyFileSync, mkdirSync, readFileSync } from "node:fs";
import { relative } from "node:path";
import { fileURLToPath } from "node:url";

import { NodeServices } from "@effect/platform-node";
import { writeFileAtomic } from "@milkenjoyer/lint/fs-atomic";
import { Effect, Schema } from "effect";
import * as Str from "effect/String";
import { HtmlServer } from "effect/ui/html";

import { BrandView } from "./src/brand.ts";
import { LabView } from "./src/lab.ts";
import {
  REPO_URL,
  SITE_URL,
  SUBPAGES,
  SUBPAGE_CSS,
  renderLlmsTxt,
  renderSubpageHtml,
} from "./src/pages.ts";
import { SiteView } from "./src/site.ts";
import { assertContrast, inlineTokens, token } from "./src/theme.ts";

assertContrast();
const themeColor = token("color-surface");
const gitSha = Str.trim(
  execFileSync("git", ["rev-parse", "HEAD"], {
    encoding: "utf8",
  })
);
const { html } = await Effect.runPromise(
  HtmlServer.renderToHtml(SiteView.component, {})
);
const lab = await Effect.runPromise(
  HtmlServer.renderToHtml(LabView.component, {})
);
const title = "Proofseam · Catch silent spec drift";
const description =
  "Catch weakened proofs, spec drift and unsafe boundaries in Lean 4, Rust and TypeScript. Explore three Lean examples and replay recorded Proofseam CLI results.";
const encodePretty = Schema.encodeSync(
  Schema.fromJsonString(Schema.Unknown, { space: 2 })
);
const encodeJson = Schema.encodeSync(Schema.fromJsonString(Schema.Unknown));
const cliVersion = Schema.decodeSync(
  Schema.fromJsonString(Schema.Struct({ version: Schema.String }))
)(readFileSync("../../packages/cli/package.json", "utf8")).version;
const jsonLd = encodeJson({
  "@context": "https://schema.org",
  "@graph": [
    {
      "@type": "WebSite",
      name: "Proofseam",
      url: `${SITE_URL}/`,
      description,
      potentialAction: {
        "@type": "SearchAction",
        target: `${SITE_URL}/api/search?q={search_term_string}`,
        "query-input": "required name=search_term_string",
      },
    },
    {
      "@type": "SoftwareApplication",
      name: "Proofseam",
      applicationCategory: "DeveloperApplication",
      operatingSystem: "Linux, macOS, Windows",
      url: `${SITE_URL}/`,
      downloadUrl: "https://www.npmjs.com/package/@proofseam/cli",
      softwareVersion: cliVersion,
      license: "https://www.apache.org/licenses/LICENSE-2.0",
      description,
      offers: {
        "@type": "Offer",
        price: "0",
        priceCurrency: "USD",
      },
    },
    {
      "@type": "Organization",
      name: "Proofseam",
      url: `${SITE_URL}/`,
      logo: `${SITE_URL}/favicon.svg`,
      sameAs: [REPO_URL],
      contactPoint: {
        "@type": "ContactPoint",
        contactType: "technical support",
        url: `${REPO_URL}/issues`,
      },
    },
  ],
});

const rootClass = "overflow-x-clip motion-safe:scroll-smooth";
const bodyClass =
  "overflow-x-clip bg-surface text-ink font-space text-body leading-normal tracking-body scheme-dark selection:bg-selection motion-reduce:**:transition-none motion-reduce:**:animate-none motion-reduce:[&_::before]:transition-none motion-reduce:[&_::after]:transition-none";

const writeOut = (path: string, content: string) =>
  Effect.runPromise(
    writeFileAtomic(path, content).pipe(Effect.provide(NodeServices.layer))
  );

await writeOut(
  "index.html",
  `<!doctype html><html lang="en" class="${rootClass}"><head><meta charset="utf-8"><meta name="x-build" content="${gitSha}"><meta name="viewport" content="width=device-width,initial-scale=1"><title>${title}</title><meta name="description" content="${description}"><meta name="robots" content="index, follow"><meta name="theme-color" content="${themeColor}"><meta name="agent:endpoint" content="${SITE_URL}/.well-known/search"><link rel="canonical" href="${SITE_URL}/"><link rel="icon" href="/favicon.svg" type="image/svg+xml"><link rel="icon" href="/favicon.ico" sizes="32x32"><link rel="alternate" type="text/markdown" href="${SITE_URL}/" title="Markdown"><link rel="describedby" href="${SITE_URL}/llms.txt"><link rel="sitemap" type="application/xml" href="${SITE_URL}/sitemap.xml"><link rel="api-catalog" href="${SITE_URL}/.well-known/api-catalog"><link rel="preload" href="/face2.woff2" as="font" type="font/woff2" crossorigin><link rel="preload" href="/face0.woff2" as="font" type="font/woff2" crossorigin><meta property="og:type" content="website"><meta property="og:site_name" content="Proofseam"><meta property="og:title" content="${title}"><meta property="og:description" content="${description}"><meta property="og:url" content="${SITE_URL}/"><meta property="og:image" content="${SITE_URL}/og.png"><meta property="og:image:width" content="1200"><meta property="og:image:height" content="630"><meta property="og:image:alt" content="Proofseam: Compare Lean specifications"><meta name="twitter:card" content="summary_large_image"><meta name="twitter:title" content="${title}"><meta name="twitter:description" content="${description}"><meta name="twitter:image" content="${SITE_URL}/og.png"><script type="application/ld+json">${jsonLd}</script><link rel="stylesheet" href="/src/site.css"></head><body class="${bodyClass}">${Str.replace(html, '<div id="lab-root"></div>', '<div id="lab-root">' + lab.html + "</div>")}<script type="application/json" id="state">${HtmlServer.serializeState(lab.state)}</script><script type="module" src="/src/client.ts"></script></body></html>`
);

const brand = await Effect.runPromise(
  HtmlServer.renderToHtml(BrandView.component, {})
);
const local = (url: URL) => relative(import.meta.dirname, fileURLToPath(url));
const brandCss = local(new URL("./src/brand.css", import.meta.url));
const brandScript = local(new URL("./src/brand-client.ts", import.meta.url));
const brandTitle = "Brand system · Proofseam";
const brandDescription =
  "Proofseam voice, type scale, color roles, corner geometry, motion and controls, with contrast ratios computed from the live tokens.";

await writeOut(
  "brand.html",
  `<!doctype html><html lang="en" class="${rootClass}"><head><meta charset="utf-8"><meta name="x-build" content="${gitSha}"><meta name="viewport" content="width=device-width,initial-scale=1"><title>${brandTitle}</title><meta name="description" content="${brandDescription}"><meta name="robots" content="index, follow"><meta name="theme-color" content="${themeColor}"><link rel="canonical" href="${SITE_URL}/brand"><link rel="icon" href="/favicon.svg" type="image/svg+xml"><link rel="preload" href="/face2.woff2" as="font" type="font/woff2" crossorigin><link rel="preload" href="/face0.woff2" as="font" type="font/woff2" crossorigin><meta property="og:type" content="website"><meta property="og:site_name" content="Proofseam"><meta property="og:title" content="${brandTitle}"><meta property="og:description" content="${brandDescription}"><meta property="og:url" content="${SITE_URL}/brand"><meta property="og:image" content="${SITE_URL}/og.png"><meta name="twitter:card" content="summary_large_image"><link rel="stylesheet" href="/${brandCss}"></head><body class="${bodyClass}">${brand.html}<script type="module" src="/${brandScript}"></script></body></html>`
);

await writeOut("public/llms.txt", renderLlmsTxt());

const skillSourcePath = "../../skills/proofseam/SKILL.md";
const skillRaw = readFileSync(skillSourcePath, "utf8");
const skillDigest = createHash("sha256").update(skillRaw).digest("hex");
const skillBody = Str.replace(/^---\r?\n[\s\S]*?\r?\n---\r?\n+/, "")(skillRaw);
await writeOut("public/llms-full.txt", skillBody);

mkdirSync("public/skills/proofseam", { recursive: true });
copyFileSync(skillSourcePath, "public/skills/proofseam/SKILL.md");

mkdirSync("public/.well-known/agent-skills", { recursive: true });
await writeOut(
  "public/.well-known/agent-skills/index.json",
  encodePretty({
    $schema: "https://schemas.agentskills.io/discovery/0.2.0/schema.json",
    skills: [
      {
        name: "proofseam",
        type: "skill-md",
        description:
          "Hunt implementation bugs and specification drift with the Proofseam CLI or stdio MCP server while respecting fail-closed evidence boundaries.",
        url: "/skills/proofseam/SKILL.md",
        digest: `sha256:${skillDigest}`,
      },
    ],
  }) + "\n"
);

const decodeOpenApi = Schema.decodeUnknownSync(
  Schema.fromJsonString(
    Schema.Struct({
      info: Schema.Struct({ version: Schema.String }),
    })
  )
);
const apiVersion = decodeOpenApi(readFileSync("public/openapi.json", "utf8"))
  .info.version;

mkdirSync("public/.well-known/mcp", { recursive: true });
await writeOut(
  "public/.well-known/mcp/server-card.json",
  encodePretty({
    $schema:
      "https://static.modelcontextprotocol.io/schemas/v1/server-card.schema.json",
    name: "com.proofseam/replay",
    version: apiVersion,
    title: "Proofseam",
    description:
      "Read-only replay of Lean 4 spec-drift examples, assurance rungs, and Proofseam docs search.",
    websiteUrl: SITE_URL,
    icons: [
      {
        src: `${SITE_URL}/favicon.svg`,
        mimeType: "image/svg+xml",
        sizes: ["any"],
      },
    ],
    remotes: [
      {
        type: "streamable-http",
        url: `${SITE_URL}/mcp`,
      },
    ],
    packages: [
      {
        registryType: "npm",
        identifier: "@proofseam/cli",
        version: cliVersion,
        runtimeHint: "npx",
        transport: {
          type: "stdio",
        },
      },
    ],
  }) + "\n"
);

await writeOut(
  "public/.well-known/mcp.json",
  encodePretty({
    $schema:
      "https://static.modelcontextprotocol.io/schemas/v1/server-card.schema.json",
    name: "com.proofseam/replay",
    version: apiVersion,
    title: "Proofseam",
    description:
      "Read-only replay of Lean 4 spec-drift examples, assurance rungs, and Proofseam docs search.",
    websiteUrl: SITE_URL,
    icons: [
      {
        src: `${SITE_URL}/favicon.svg`,
        mimeType: "image/svg+xml",
        sizes: ["any"],
      },
    ],
    remotes: [
      {
        type: "streamable-http",
        url: `${SITE_URL}/mcp`,
      },
    ],
  }) + "\n"
);

await writeOut(
  "public/.well-known/agent-card.json",
  encodePretty({
    name: "Proofseam",
    description:
      "Compare Lean 4 specifications, replay recorded specification-drift verdicts, and inspect assurance rungs for Lean 4, Rust, and TypeScript.",
    url: SITE_URL,
    version: apiVersion,
    documentationUrl: `${SITE_URL}/docs`,
    supportedInterfaces: [
      {
        url: `${SITE_URL}/mcp`,
        protocolBinding: "HTTP+JSON",
        protocolVersion: "1.0",
      },
    ],
    provider: {
      organization: "Proofseam",
      url: REPO_URL,
    },
    capabilities: {
      streaming: false,
      pushNotifications: false,
      stateTransitionHistory: false,
    },
    authentication: {
      schemes: [],
    },
    defaultInputModes: ["text/plain", "application/json"],
    defaultOutputModes: ["text/markdown", "application/json"],
    skills: [
      {
        id: "list-examples",
        name: "List Lean spec-drift examples",
        description:
          "Return all recorded Implication, Bounds, and Progress Lean 4 comparisons with verdicts and exit codes.",
        tags: ["lean4", "spec-drift", "verification"],
      },
      {
        id: "get-example",
        name: "Inspect one recorded witness",
        description:
          "Return base.lean, head.lean, CLI exit code, and full JSON verdict for a recorded case.",
        tags: ["witness", "lean4", "replay"],
      },
      {
        id: "search-proofseam",
        name: "Search Proofseam docs and examples",
        description:
          "Search CLI usage, assurance rungs, exit codes, trust model, and recorded Lean cases.",
        tags: ["docs", "search", "mcp"],
      },
    ],
  }) + "\n"
);

const style = inlineTokens(SUBPAGE_CSS);
for (const page of SUBPAGES) {
  mkdirSync(`public/${page.slug}`, { recursive: true });
  await writeOut(
    `public/${page.slug}/index.html`,
    renderSubpageHtml({ page, buildSha: gitSha, style, themeColor })
  );
}
