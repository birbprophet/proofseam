# Stitch Loops (`apps/web` only)

Autonomous Stitch Loops are fenced strictly to `apps/web/**` (`proofseam.com` docs, SEO, accessibility, Core Web Vitals, and conversion telemetry). `.github/workflows/stitch-guard.yml` enforces this on every `stitch/*` branch PR or PR labeled `stitch`.

## Hard Guardrails

- **Path fence (fail-closed):** Allowlist `apps/web/**` only. Hard-ban `packages/**`, `lean/**`, `rust/**`, `formal/**`, `.github/workflows/**`, `package.json`, renames across the fence, symlinks, submodules, and binary diffs.
- **Anti-bloat LOC cap:** Net diff (`additions - deletions`) must be `<= +100` lines; shrink-only PRs preferred.
- **Perf & build lock:** Must pass `vp run web:check`, `vp run web:build`, and `vp run web:test`, keep CSS inlined (no external stylesheet links), and preserve `100/100/100/100` Mobile and Desktop Lighthouse scores.
- **Agent-Native lock:** Preserve `llms.txt`, `llms-full.txt`, `robots.txt`, `sitemap.xml`, `openapi.json`, `_headers`, `.well-known/*` manifests, JSON-LD, canonical links, and WebMCP tools in `apps/web/src/webmcp.ts` (Level 5 `isitagentready.com` / `is-agentic.com`).
- **Hygiene:** Keep source files comment-free (`vp exec no-comments`) and avoid duplicating manifest pins in prose.

## Allowed Live-Metric Triggers

Open a `stitch/*` PR **only** with a measured delta from one of:

1. **Core Web Vitals regression:** Field or Lighthouse trace shows LCP, INP, or CLS drift outside target budgets.
2. **Lighthouse drop:** Mobile or Desktop score drops below `100` on Performance, Accessibility, Best Practices, or SEO.
3. **Agent-Native / SEO drift:** Broken or stale `robots.txt`, `sitemap.xml`, `llms.txt`, `llms-full.txt`, `openapi.json`, `.well-known/*`, JSON-LD, canonical link, or WebMCP tool contract.
4. **Accessibility defect:** Contrast, label/landmark, keyboard/focus, tap-target, or control-overlap failure (`apps/web/scripts/verify-layout.ts`).
5. **Conversion / docs telemetry anomaly:** Dead anchor/link, broken replay or prompt-copy flow, or 404 spike on docs and agent routes.

## Non-Triggers

No open-ended visual restyling, speculative copy churn, refactors without a concrete metric delta, dependency updates, or edits outside `apps/web/**`. Every `stitch/*` PR body must cite the trigger metric, before/after values, net LOC (`<= +100`), and passing verification output.
