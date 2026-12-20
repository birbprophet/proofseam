import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { copyFileSync, mkdirSync, readFileSync } from "node:fs";

import { NodeServices } from "@effect/platform-node";
import { writeFileAtomic } from "@milkenjoyer/lint/fs-atomic";
import { Effect, Schema } from "effect";
import * as Str from "effect/String";
import { HtmlServer } from "effect/ui/html";

import { LabView } from "./src/lab.ts";
import {
  REPO_URL,
  SITE_URL,
  SUBPAGES,
  renderLlmsTxt,
  renderSubpageHtml,
} from "./src/pages.ts";
import { SiteView } from "./src/site.ts";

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
const title = "Proofseam · Compare Lean specifications";
const description =
  "Compare Lean theorems and see which guarantees changed, even when both proofs compile. Explore three examples and replay Proofseam CLI results.";
const encodePretty = Schema.encodeSync(
  Schema.fromJsonString(Schema.Unknown, { space: 2 })
);
const encodeJson = Schema.encodeSync(Schema.fromJsonString(Schema.Unknown));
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
      softwareVersion: "1.0.0",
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
    },
  ],
});

const writeOut = (path: string, content: string) =>
  Effect.runPromise(
    writeFileAtomic(path, content).pipe(Effect.provide(NodeServices.layer))
  );

await writeOut(
  "index.html",
  `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="x-build" content="${gitSha}"><meta name="viewport" content="width=device-width,initial-scale=1"><title>${title}</title><meta name="description" content="${description}"><meta name="robots" content="index, follow"><meta name="theme-color" content="#070d1b"><link rel="canonical" href="${SITE_URL}/"><link rel="icon" href="/favicon.svg" type="image/svg+xml"><link rel="icon" href="/favicon.ico" sizes="32x32"><link rel="alternate" type="text/markdown" href="${SITE_URL}/" title="Markdown"><link rel="describedby" href="${SITE_URL}/llms.txt"><link rel="sitemap" type="application/xml" href="${SITE_URL}/sitemap.xml"><link rel="api-catalog" href="${SITE_URL}/.well-known/api-catalog"><link rel="preload" href="/face2.woff2" as="font" type="font/woff2" crossorigin><link rel="preload" href="/face0.woff2" as="font" type="font/woff2" crossorigin><meta property="og:type" content="website"><meta property="og:site_name" content="Proofseam"><meta property="og:title" content="${title}"><meta property="og:description" content="${description}"><meta property="og:url" content="${SITE_URL}/"><meta property="og:image" content="${SITE_URL}/og.png"><meta property="og:image:width" content="1200"><meta property="og:image:height" content="630"><meta property="og:image:alt" content="Proofseam: Compare Lean specifications"><meta name="twitter:card" content="summary_large_image"><meta name="twitter:title" content="${title}"><meta name="twitter:description" content="${description}"><meta name="twitter:image" content="${SITE_URL}/og.png"><script type="application/ld+json">${jsonLd}</script><link rel="stylesheet" href="/src/site.css"></head><body>${Str.replace(html, '<div id="lab-root"></div>', '<div id="lab-root">' + lab.html + "</div>")}<script type="application/json" id="state">${HtmlServer.serializeState(lab.state)}</script><script type="module" src="/src/client.ts"></script></body></html>`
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

for (const page of SUBPAGES) {
  mkdirSync(`public/${page.slug}`, { recursive: true });
  await writeOut(
    `public/${page.slug}/index.html`,
    renderSubpageHtml({ page, buildSha: gitSha })
  );
}
