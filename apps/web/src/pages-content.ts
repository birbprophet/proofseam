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
          "TypeScript & JavaScript: analyze flags nondeterminism (Date.now, Math.random) and unsafe code (eval, Function); gate boundary walks transitive imports.",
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
          "Keep credentials, tokens, and private source code strictly local; send only public queries to the read-only replay API and HTTP MCP endpoint.",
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
          "Report suspected vulnerabilities privately through GitHub Security Advisories at https://github.com/birbprophet/proofseam/security/advisories, keeping unremediated vulnerabilities out of public issues.",
          "Include the affected commit, minimal reproducer, environment, expected versus actual behavior, impact, and whether untrusted proof inputs or generated code ran.",
        ],
      },
      {
        heading: "Source and policies",
        paragraphs: ["Repository: https://github.com/birbprophet/proofseam"],
        bullets: [
          "Security policy: https://github.com/birbprophet/proofseam/blob/main/SECURITY.md",
          "Contributing guide: https://github.com/birbprophet/proofseam/blob/main/README.md#contributing",
          "Trust model: https://github.com/birbprophet/proofseam/blob/main/SECURITY.md#trust-model",
          "License: Apache-2.0 (https://github.com/birbprophet/proofseam/blob/main/LICENSE)",
        ],
      },
    ],
  },
];
