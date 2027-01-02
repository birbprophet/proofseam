# Auth.md — Proofseam Authentication

Proofseam's public website (`https://www.proofseam.com`), documentation, recorded Lean specification-drift API (`/api/*`), search endpoint (`/.well-known/search`), and read-only HTTP MCP server (`/mcp`) require **no authentication**.

- No API keys, OAuth tokens, bearer credentials, cookies, or accounts are required to read any endpoint.
- The Proofseam CLI (`npx -y @proofseam/cli`) and stdio MCP server (`npx -y @proofseam/cli mcp`) run locally on your machine with no login or hosted service.
- Send only public inputs to `https://www.proofseam.com`, keeping secrets and credentials strictly local.
- To report security vulnerabilities privately, use GitHub Security Advisories for `birbprophet/proofseam` as documented at `https://www.proofseam.com/contact`.
