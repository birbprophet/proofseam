import { Schema } from "effect";
import * as Arr from "effect/Array";
import * as Str from "effect/String";

export interface SubpageDef {
  readonly slug: string;
  readonly path: string;
  readonly title: string;
  readonly description: string;
  readonly heading: string;
  readonly lead: string;
  readonly sections: readonly {
    readonly heading: string;
    readonly paragraphs: readonly string[];
    readonly bullets?: readonly string[];
    readonly code?: string;
  }[];
}

export const SITE_URL = "https://www.proofseam.com";
export const REPO_URL = "https://github.com/birbprophet/proofseam";

export const MARK_PATH =
  "M0 13h5V8h5V3h5v5h-3v5H7v5H0zm32 0h-5V8h-5V3h-5v5h3v5h5v5h7zM6 22h9v4H6zm11 0h9v4h-9z";

export const SHARE_IMAGE = {
  width: 1200,
  height: 630,
  headline: ["It still compiles.", "It proves less."],
  line: ["Catch silent spec drift", "in Lean 4, Rust and TypeScript."],
} as const;

export type SiteLink = readonly [href: string, label: string];

const PRIMARY_LINKS: readonly SiteLink[] = [
  ["/docs", "Docs"],
  ["/about", "About"],
  ["/pricing", "Pricing"],
  ["/contact", "Contact"],
];

export const FOOTER_LINKS: readonly SiteLink[] = [
  ["/docs", "Docs"],
  ["/brand", "Brand"],
  ["/about", "About"],
  ["/pricing", "Pricing"],
  ["/privacy", "Privacy"],
  ["/contact", "Contact"],
  ["/llms.txt", "llms.txt"],
  ["/openapi.json", "OpenAPI"],
  [REPO_URL, "GitHub ↗"],
];

export const SUBPAGES: readonly SubpageDef[] = [
  {
    slug: "docs",
    path: "/docs",
    title: "Documentation · Proofseam",
    description:
      "CLI commands, assurance rungs, exit codes, stdio and HTTP MCP endpoints, and the read-only Proofseam replay API.",
    heading: "Proofseam Documentation",
    lead: "Run Proofseam locally to detect silent specification drift in Lean 4, Rust, and TypeScript, or query the read-only replay API and MCP server.",
    sections: [
      {
        heading: "Quick start",
        paragraphs: [
          "Run the CLI directly with npm exec or install it globally. No account or API key is required.",
        ],
        code: "npm install -g @proofseam/cli\nnpx -y @proofseam/cli witness base.lean head.lean --gate --json",
      },
      {
        heading: "Assurance rungs",
        paragraphs: [
          "Proofseam separates evidence into three strict rungs. Lower evidence never upgrades itself to a higher rung.",
        ],
        bullets: [
          "Differential: candidate matches an executable oracle over finite inputs and traces (trace-diff, trace-audit, conformance vectors).",
          "SMT-Bounded: bounded schema, migration, transition, invariant, or arithmetic checks hold inside the explored domain (formal, gate stateful-drift).",
          "Kernel-Proven: Lean kernel replay evidence over the exact artifact or module (verify, witness). A single kernel never satisfies a multi-kernel quorum policy.",
        ],
      },
      {
        heading: "Language support",
        paragraphs: [
          "Direct source checks cover TypeScript/JavaScript, Lean 4, and #![no_std] Rust. Other languages plug in as black-box JSONL oracles via trace-diff.",
        ],
        bullets: [
          "TypeScript & JavaScript: analyze flags nondeterminism (Date.now, new Date(), Math.random, crypto.randomUUID) and unsafe code (eval, Function); gate boundary walks transitive imports.",
          "Lean 4: witness compares base and head specifications; verify kernel-checks modules; analyze rejects forbidden proof syntax.",
          "Rust: realize audit checks #![no_std], #![forbid(unsafe_code)] crates; realize verify runs native conformance vectors and an optional wasm32 compilation check.",
          "Other languages: compare executable oracles emitting JSONL via trace-diff.",
        ],
      },
      {
        heading: "Exit codes",
        paragraphs: [
          "Most commands return 0 on pass, 1 on usage/IO/schema/tool error, and 2 on a finding or gate refusal.",
        ],
        bullets: [
          "gate stateful-drift: 0 PASS_SEALED, 1 infra/input error, 2 IMPL_VIOLATION or VACUOUS_CHECK, 3 BOUNDARY_CHANGE; with --known-violations, 0 when every violation is pinned and 2 for new, changed, or stale entries.",
          "formal: 1 findings/execution error, 2 usage error.",
          "trace-diff and trace-audit: 1 divergence, refusal, or error; trace-diff with --known-violations returns 2 for unmatched, changed, or stale entries.",
          "analyze --preview, witness without --gate, and advisory realize exit 0 after a completed run even when findings exist.",
        ],
      },
      {
        heading: "Read-only web API and MCP",
        paragraphs: [
          "The public website hosts a read-only replay API (OpenAPI 3.1 at /openapi.json) and a stateless Streamable HTTP MCP server at /mcp. For local repository auditing, configure the stdio MCP server.",
        ],
        bullets: [
          "GET /api/status — service metadata, Lean toolchain, and example count.",
          "GET /api/examples — list all nine recorded Lean 4 specification-drift examples.",
          "GET /api/examples/{key} — fetch base.lean, head.lean, exit code, and JSON verdict.",
          "GET /api/search?q=... and GET /.well-known/search?q=... — search docs and examples.",
          "POST /mcp — JSON-RPC 2.0 MCP tools: list_examples, get_example, search_proofseam, explain_assurance_rungs.",
          "Discovery manifests: /llms.txt, /llms-full.txt, /.well-known/api-catalog, /.well-known/mcp/server-card.json, /.well-known/agent-card.json, /.well-known/ai-catalog.json, /.well-known/agent-skills/index.json.",
        ],
        code: '{\n  "mcpServers": {\n    "proofseam": {\n      "command": "npx",\n      "args": ["-y", "@proofseam/cli", "mcp"]\n    }\n  }\n}',
      },
    ],
  },
  {
    slug: "about",
    path: "/about",
    title: "About · Proofseam",
    description:
      "How Proofseam checks whether revised Lean 4 theorems, Rust realizations, and TypeScript seams preserve their original guarantees.",
    heading: "About Proofseam",
    lead: "Proofseam catches silent specification drift and weakened guarantees even when every proof compiles and every test passes.",
    sections: [
      {
        heading: "Why Proofseam exists",
        paragraphs: [
          "Proof assistants guarantee that a theorem matches its proof. They do not guarantee that a revised theorem still implies the original one.",
          "When an edit quietly replaces P ↔ Q with P → Q, or cap n < 8 with cap n ≤ 8, both versions typecheck. Proofseam compares base and head specifications directly and reports whether the original guarantee still holds, emitting a concrete witness x* when synthesis succeeds within profile and otherwise reporting the finding without a witness.",
        ],
      },
      {
        heading: "Architecture",
        paragraphs: [
          "The repository enforces a lower-triangular dependency graph across two Effect 4 TypeScript packages, standalone Lean 4 modules, and #![no_std] Rust crates.",
        ],
        bullets: [
          "@proofseam/core — zero internal workspace dependencies; organizes contract (Effect 4 schemas), verifier (kernel and receipt checks), realize (conformance vectors and #![no_std] Rust auditing), and witness (Lean 4/Lake spec-drift synthesis).",
          "@proofseam/cli — composition root for the CLI and stdio MCP server.",
        ],
      },
      {
        heading: "Trust model",
        paragraphs: [
          "Input specifications, external provers, solvers, and AI-generated edits are treated as untrusted evidence producers. Soundness rests on Lean kernel replay under the pinned toolchain and sandboxed execution for untrusted code.",
          "Any tool crash, missing dependency, timeout, malformed artifact, or unresolved specification diff fails closed instead of upgrading an assurance claim.",
        ],
      },
    ],
  },
  {
    slug: "pricing",
    path: "/pricing",
    title: "Pricing · Proofseam",
    description:
      "Proofseam is free and open source under the Apache-2.0 license with no account, API key, or usage fees.",
    heading: "Pricing",
    lead: "Proofseam is free and open source under the Apache-2.0 license.",
    sections: [
      {
        heading: "Open Source — $0",
        paragraphs: [
          "Every package, CLI command, stdio MCP server, and verification tool is published freely under Apache-2.0. There are no paid tiers, seats, usage limits, or accounts.",
        ],
        bullets: [
          "CLI & stdio MCP: $0 forever via npx -y @proofseam/cli.",
          "Source code: public at https://github.com/birbprophet/proofseam.",
          "Public replay API & HTTP MCP at www.proofseam.com: $0, read-only, no API key required.",
          "Compute model: verification runs locally on your own machine or CI runner.",
        ],
      },
    ],
  },
  {
    slug: "privacy",
    path: "/privacy",
    title: "Privacy Policy · Proofseam",
    description:
      "How www.proofseam.com handles requests, analytics, and local CLI data.",
    heading: "Privacy Policy",
    lead: "Proofseam collects no personal data, sets no application cookies, and runs all repository analysis locally on your machine.",
    sections: [
      {
        heading: "Website requests",
        paragraphs: [
          "The public website at www.proofseam.com serves static pages, recorded Lean examples, and read-only discovery endpoints from Cloudflare Workers. The application code does not set cookies, store user accounts, or submit forms to a database.",
          "Cloudflare may record aggregate traffic metrics via Cloudflare Web Analytics and standard edge security logs.",
        ],
      },
      {
        heading: "CLI and MCP usage",
        paragraphs: [
          "When you run @proofseam/cli or the stdio MCP server, your source code, Lean files, and proof receipts stay on your machine. Nothing is uploaded to www.proofseam.com.",
          "Do not send credentials, tokens, or private source code to the public read-only replay API or HTTP MCP endpoint.",
        ],
      },
      {
        heading: "Questions",
        paragraphs: [
          "For privacy questions or data inquiries, open an issue on GitHub at https://github.com/birbprophet/proofseam/issues or see the contact page.",
        ],
      },
    ],
  },
  {
    slug: "contact",
    path: "/contact",
    title: "Contact · Proofseam",
    description:
      "Report bugs, ask questions, or submit private security advisories for Proofseam.",
    heading: "Contact Proofseam",
    lead: "Proofseam is maintained in the open on GitHub. Choose the right channel based on whether your report is public or security-sensitive.",
    sections: [
      {
        heading: "Bugs, features, and questions",
        paragraphs: [
          "Open an issue or pull request at https://github.com/birbprophet/proofseam/issues with the exact CLI command, toolchain version, exit code, and minimal reproducer when applicable.",
        ],
      },
      {
        heading: "Security vulnerabilities",
        paragraphs: [
          "Report suspected vulnerabilities privately through GitHub Security Advisories at https://github.com/birbprophet/proofseam/security/advisories. Do not open a public issue for an unremediated vulnerability.",
          "Include the affected commit, minimal reproducer, environment, expected versus actual behavior, impact, and whether untrusted proof inputs or generated code ran.",
        ],
      },
      {
        heading: "Source and policies",
        paragraphs: ["Repository: https://github.com/birbprophet/proofseam"],
        bullets: [
          "Security policy: https://github.com/birbprophet/proofseam/blob/main/SECURITY.md",
          "Contributing guide: https://github.com/birbprophet/proofseam/blob/main/CONTRIBUTING.md",
          "Trust model: https://github.com/birbprophet/proofseam/blob/main/trust.md",
          "License: Apache-2.0 (https://github.com/birbprophet/proofseam/blob/main/LICENSE)",
        ],
      },
    ],
  },
];

const encodeJson = Schema.encodeSync(Schema.fromJsonString(Schema.Unknown));

const escapeHtml = (value: string): string =>
  Str.replaceAll(
    '"',
    "&quot;"
  )(
    Str.replaceAll(
      ">",
      "&gt;"
    )(Str.replaceAll("<", "&lt;")(Str.replaceAll("&", "&amp;")(value)))
  );

export const renderSubpageMarkdown = (page: SubpageDef): string => {
  const parts: string[] = [`# ${page.heading}`, "", `> ${page.lead}`, ""];
  for (const section of page.sections) {
    parts.push(`## ${section.heading}`, "");
    for (const p of section.paragraphs) {
      parts.push(p, "");
    }
    if (section.bullets !== undefined) {
      for (const b of section.bullets) {
        parts.push(`- ${b}`);
      }
      parts.push("");
    }
    if (section.code !== undefined) {
      parts.push("```text", section.code, "```", "");
    }
  }
  parts.push(
    "## Navigation",
    "",
    "- [Home](https://www.proofseam.com/)",
    "- [Docs](https://www.proofseam.com/docs)",
    "- [About](https://www.proofseam.com/about)",
    "- [Pricing](https://www.proofseam.com/pricing)",
    "- [Privacy](https://www.proofseam.com/privacy)",
    "- [Contact](https://www.proofseam.com/contact)",
    "- [llms.txt](https://www.proofseam.com/llms.txt)",
    "- [OpenAPI 3.1](https://www.proofseam.com/openapi.json)",
    "- [GitHub](https://github.com/birbprophet/proofseam)",
    ""
  );
  return Arr.join(parts, "\n");
};

export const SUBPAGE_CSS =
  '@font-face{font-family:Space;font-weight:400;font-display:swap;src:url(/face0.woff2)}@font-face{font-family:Plex;font-weight:400;font-display:swap;src:url(/face1.woff2)}@font-face{font-family:Space;font-weight:600;font-display:swap;src:url(/face2.woff2)}*{box-sizing:border-box}html{overflow-x:clip}body{overflow-x:clip;margin:0;background:var(--color-surface);color:var(--color-ink);font:var(--text-body)/1.6 Space,sans-serif;letter-spacing:var(--tracking-body);color-scheme:dark}a{color:var(--color-original);text-decoration:none}.wrap a{position:relative;display:inline-flex;align-items:center;min-height:24px}.wrap a::after{content:"";position:absolute;top:50%;left:50%;width:var(--spacing-target);height:var(--spacing-target);translate:-50% -50%}a:focus-visible{outline:2px solid var(--color-focus);outline-offset:4px;box-shadow:0 0 0 4px var(--color-surface)}a:hover{text-decoration:underline;text-underline-offset:4px}.wrap{width:100%;max-width:var(--container-rail);margin:auto;padding:28px var(--spacing-gutter) 64px}nav.top{display:flex;justify-content:space-between;align-items:center;gap:22px 16px;padding-bottom:28px;border-bottom:1px solid var(--color-line);flex-wrap:wrap}.brand{display:inline-flex;align-items:center;gap:9px;color:var(--color-ink);font-size:var(--text-subhead);font-weight:600;letter-spacing:var(--tracking-brand)}.brand svg{width:28px}.links{display:flex;gap:22px 18px;flex-wrap:wrap;font-size:var(--text-ui)}main{padding:36px 0 12px}h1{font-size:var(--text-title);line-height:1.06;letter-spacing:var(--tracking-heading);margin:0 0 16px}.lead{font-size:var(--text-lead);color:var(--color-ink-muted);max-width:48ch;margin:0 0 36px}section{padding:24px 0;border-top:1px solid var(--color-line)}h2{font-size:var(--text-subhead);letter-spacing:var(--tracking-label);margin:0 0 12px}p,li{color:var(--color-ink-muted);max-width:var(--container-measure)}ul{padding-left:20px;margin:10px 0}li{margin:6px 0}pre{background:var(--color-surface-sunken);border:1px solid var(--color-line);border-radius:var(--radius-panel);padding:16px;overflow:auto;font:var(--text-label)/1.6 Plex,monospace;color:var(--color-ink);max-width:100%}footer{margin-top:36px;padding-top:24px;border-top:1px solid var(--color-line);display:flex;justify-content:space-between;flex-wrap:wrap;gap:22px 20px;font-size:var(--text-label);color:var(--color-ink-muted)}';

const renderLinks = (links: readonly SiteLink[]): string =>
  Arr.join(
    Arr.map(
      links,
      ([href, label]) =>
        `<a href="${href}"${Str.startsWith("https:")(href) ? ' target="_blank" rel="noopener"' : ""}>${label}</a>`
    ),
    ""
  );

export const renderShareTags = (input: {
  readonly title: string;
  readonly description: string;
  readonly url: string;
  readonly imageVersion: string;
}): string => {
  const title = escapeHtml(input.title);
  const description = escapeHtml(input.description);
  const image = `${SITE_URL}/og.png?v=${input.imageVersion}`;
  const { width, height, headline, line } = SHARE_IMAGE;
  const alt = escapeHtml(Arr.join(["Proofseam.", ...headline, ...line], " "));
  return `<meta property="og:type" content="website"><meta property="og:site_name" content="Proofseam"><meta property="og:title" content="${title}"><meta property="og:description" content="${description}"><meta property="og:url" content="${input.url}"><meta property="og:image" content="${image}"><meta property="og:image:type" content="image/png"><meta property="og:image:width" content="${width}"><meta property="og:image:height" content="${height}"><meta property="og:image:alt" content="${alt}"><meta name="twitter:card" content="summary_large_image"><meta name="twitter:title" content="${title}"><meta name="twitter:description" content="${description}"><meta name="twitter:image" content="${image}"><meta name="twitter:image:alt" content="${alt}">`;
};

export const renderSubpageHtml = (input: {
  readonly page: SubpageDef;
  readonly buildSha: string;
  readonly style: string;
  readonly themeColor: string;
  readonly imageVersion: string;
}): string => {
  const { page, buildSha, style, themeColor, imageVersion } = input;
  const canonical = `${SITE_URL}${page.path}`;
  const sectionHtml = Arr.join(
    Arr.map(page.sections, (section) => {
      const ps = Arr.join(
        Arr.map(section.paragraphs, (p) => `<p>${escapeHtml(p)}</p>`),
        ""
      );
      const ul =
        section.bullets !== undefined
          ? `<ul>${Arr.join(
              Arr.map(section.bullets, (b) => `<li>${escapeHtml(b)}</li>`),
              ""
            )}</ul>`
          : "";
      const code =
        section.code !== undefined
          ? `<pre><code>${escapeHtml(section.code)}</code></pre>`
          : "";
      return `<section><h2>${escapeHtml(section.heading)}</h2>${ps}${ul}${code}</section>`;
    }),
    ""
  );
  const jsonLd = encodeJson({
    "@context": "https://schema.org",
    "@type": "WebPage",
    name: page.title,
    description: page.description,
    url: canonical,
    isPartOf: { "@type": "WebSite", name: "Proofseam", url: SITE_URL },
  });
  return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="x-build" content="${escapeHtml(buildSha)}"><meta name="viewport" content="width=device-width,initial-scale=1"><title>${escapeHtml(page.title)}</title><meta name="description" content="${escapeHtml(page.description)}"><meta name="robots" content="index, follow"><meta name="theme-color" content="${themeColor}"><link rel="canonical" href="${canonical}"><link rel="icon" href="/favicon.svg" type="image/svg+xml"><link rel="alternate" type="text/markdown" href="${canonical}" title="Markdown"><link rel="preload" href="/face2.woff2" as="font" type="font/woff2" crossorigin><link rel="preload" href="/face0.woff2" as="font" type="font/woff2" crossorigin>${renderShareTags({ title: page.title, description: page.description, url: canonical, imageVersion })}<script type="application/ld+json">${jsonLd}</script><style>${style}</style></head><body><div class="wrap"><header><nav class="top" aria-label="Primary"><a class="brand" href="/"><svg viewBox="0 0 32 30" fill="currentColor" aria-hidden="true"><path d="${MARK_PATH}"/></svg>Proofseam</a><div class="links">${renderLinks(PRIMARY_LINKS)}</div></nav></header><main><h1>${escapeHtml(page.heading)}</h1><p class="lead">${escapeHtml(page.lead)}</p>${sectionHtml}</main><footer><a href="/">← Interactive demo</a><nav aria-label="Footer" class="links">${renderLinks(FOOTER_LINKS)}</nav></footer></div></body></html>`;
};

export const renderLlmsTxt = (): string =>
  Arr.join(
    [
      "# Proofseam",
      "",
      "> Catch silent specification drift and weakened guarantees in Lean 4, Rust, and TypeScript, even when every proof compiles. Free and open source under Apache-2.0.",
      "",
      "## Documentation & Guides",
      "",
      "- [Interactive demo](https://www.proofseam.com/): Compare three recorded Lean 4 specification-drift examples (Implication, Bounds, Progress) and replay Proofseam CLI output.",
      "- [Documentation](https://www.proofseam.com/docs): CLI commands, assurance rungs, exit codes, stdio and HTTP MCP setup, and read-only API reference.",
      "- [Full agent skill guide](https://www.proofseam.com/llms-full.txt): Complete Proofseam workflow, evidence boundaries, and exit-code contract.",
      "- [Agent Skill file](https://www.proofseam.com/skills/proofseam/SKILL.md): Canonical SKILL.md referenced by /.well-known/agent-skills/index.json.",
      "- [Authentication policy](https://www.proofseam.com/auth.md): Public read-only endpoints require no authentication.",
      "",
      "## Machine-Readable Discovery & APIs",
      "",
      "- [OpenAPI 3.1 specification](https://www.proofseam.com/openapi.json): Read-only REST endpoints (`/api/status`, `/api/examples`, `/api/examples/{key}`, `/api/search`, `/.well-known/search`, `POST /mcp`).",
      "- [API Catalog](https://www.proofseam.com/.well-known/api-catalog): RFC 9727 linkset+json catalog of Proofseam endpoints.",
      "- [MCP Server Card](https://www.proofseam.com/.well-known/mcp/server-card.json): Streamable HTTP `/mcp` server and stdio `@proofseam/cli mcp` package descriptor.",
      "- [A2A Agent Card](https://www.proofseam.com/.well-known/agent-card.json): Agent-to-agent capability descriptor.",
      "- [AI Catalog (ARD)](https://www.proofseam.com/.well-known/ai-catalog.json): Unified capability manifest for MCP, skills, A2A, and OpenAPI.",
      "- [Agent Skills Index](https://www.proofseam.com/.well-known/agent-skills/index.json): SHA-256 digest-pinned index of Proofseam skills.",
      "- [Sitemap](https://www.proofseam.com/sitemap.xml): XML sitemap of all public pages and manifests.",
      "",
      "## Trust & Source",
      "",
      "- [About](https://www.proofseam.com/about): Architecture and fail-closed trust model.",
      "- [Pricing](https://www.proofseam.com/pricing): Free and open source ($0, Apache-2.0).",
      "- [Privacy Policy](https://www.proofseam.com/privacy): Zero application cookies; local CLI execution.",
      "- [Contact & Security](https://www.proofseam.com/contact): GitHub issues and private Security Advisories.",
      "- [GitHub repository](https://github.com/birbprophet/proofseam): Source code, Lean 4 proofs, Rust audits, and Effect 4 packages.",
      "",
    ],
    "\n"
  );

export const renderHomeMarkdown = (): string =>
  Arr.join(
    [
      "# Proofseam · Catch silent spec drift",
      "",
      "> It still compiles. It proves less. Proofseam flags weakened theorems, spec drift, and unsafe boundaries that still pass typechecking.",
      "",
      "Catch silent specification drift and weakened guarantees in Lean 4, `#![no_std]` Rust, and Effect 4 TypeScript.",
      "",
      "## Quick start",
      "",
      "```sh",
      "npm install -g @proofseam/cli",
      "npx -y @proofseam/cli witness base.lean head.lean --gate --json",
      "```",
      "",
      "## Recorded interactive examples",
      "",
      "- **Implication** (`base`, `onlyif`, `if`): `P ↔ Q` vs `P → Q` (`SILENT_WEAKENING`, exit 2) and `Q → P` (`SILENT_WEAKENING`, exit 2).",
      "- **Bounds** (`limit0`, `limit1`, `limit2`): `y < 8` vs `y ≤ 8` (`SILENT_WEAKENING`, exit 2) and `y ≤ 7` (equivalent on `Nat`, exit 0).",
      "- **Progress** (`step0`, `step1`, `step2`): `n < y` vs `n ≤ y` (`SILENT_WEAKENING`, exit 2) and `y = n + 1` (stronger, exit 0).",
      "",
      "Fetch any example as JSON: `GET https://www.proofseam.com/api/examples/{key}` or list all at `GET https://www.proofseam.com/api/examples`.",
      "",
      "## Pages & discovery",
      "",
      "- [Documentation](https://www.proofseam.com/docs)",
      "- [About](https://www.proofseam.com/about)",
      "- [Pricing ($0, Apache-2.0)](https://www.proofseam.com/pricing)",
      "- [Privacy Policy](https://www.proofseam.com/privacy)",
      "- [Contact & Security](https://www.proofseam.com/contact)",
      "- [llms.txt](https://www.proofseam.com/llms.txt)",
      "- [llms-full.txt](https://www.proofseam.com/llms-full.txt)",
      "- [OpenAPI 3.1](https://www.proofseam.com/openapi.json)",
      "- [API Catalog](https://www.proofseam.com/.well-known/api-catalog)",
      "- [MCP Server Card](https://www.proofseam.com/.well-known/mcp/server-card.json)",
      "- [A2A Agent Card](https://www.proofseam.com/.well-known/agent-card.json)",
      "- [Agent Skills Index](https://www.proofseam.com/.well-known/agent-skills/index.json)",
      "- [GitHub repository](https://github.com/birbprophet/proofseam)",
      "",
    ],
    "\n"
  );
