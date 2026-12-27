# Proofseam

Catch silent spec drift and weakened guarantees in Lean 4, `#![no_std]` Rust, and Effect 4 TypeScript.

## Invariants

- **Soundness:** never weaken a specification, theorem, guard, kernel check, or baseline to pass. Anything missing, timed out, or unresolved fails closed.
- **Proof-first:** back behavior with Lean proofs, formal models, or property, model-based, and conformance checks. Add no traditional unit tests.
- **No exemptions:** zero `standard.exempt` entries.
- **Comment-free:** authored source files contain no comments.
- **Layer isolation:** `@proofseam/cli` depends on `@proofseam/core`, never the reverse; nothing imports the private `@proofseam/ops` tooling; `lean/` and `rust/` stand alone. `.semguard/rules/core-domain-boundaries.dl` defines the domain boundaries within core.

## Sources of truth

- Checks: `toolchain.manifest.json`, run with `vp exec toolchain lint|guard|verify|ready`.
- Trust boundary: `SECURITY.md`. Formal targets: `specs.json`.
- Version pins, never repeated in prose: `package.json`, `.node-version`, `rust-toolchain.toml`, `rust/Cargo.toml`, `lean/lean-toolchain`, `lean/lakefile.toml`.

## After a task

When you finish a task, file each thing that slowed you down (flaky test, broken script, stale doc) or that you had to work around (an awkward or missing API, poor developer experience) as its own GitHub issue labelled `agent-complaint`; none if nothing did. Say what happened, how to reproduce it, what it cost and any workaround you used. Don't fix it now; a nightly run opens PRs for the safe ones and never merges.

- Comment on an open complaint instead of filing a duplicate. Subagents report to their parent; the nightly run files none.
- No secrets or customer data in an issue. Report security holes to the user, never in an issue.
