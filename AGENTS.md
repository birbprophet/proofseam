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
