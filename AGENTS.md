# Proofseam

Spec-drift witness and verification toolkit for Lean 4, `#![no_std]` Rust, and Effect 4 TypeScript.

## Architecture & Commands

- Packages follow a strict lower-triangular dependency DAG enforced by `tests/axiom1.test.ts` and `.semguard/rules/layer-isolation.dl`:
  - `@proofseam/core` (`packages/core`): cohesive library package organizing the `contract`, `verifier`, `realize`, and `witness` domains under `packages/core/src/<domain>/`, with zero internal workspace dependencies. Within core, `contract` imports no internal domain, `verifier`, `realize`, and `witness` import `contract` only (with shared `packages/core/src/mem.ts` for `verifier` and `witness`), and no domain imports `cli`.
  - `@proofseam/cli` (`packages/cli`): composition root over `@proofseam/core`; `lean/` and `rust/` are standalone toolchain surfaces.
- Authority manifests: `package.json`, `.node-version`, `rust-toolchain.toml`, `rust/Cargo.toml`, `lean/lean-toolchain`, `lean/lakefile.toml`.
- Verification phases live in `toolchain.manifest.json`: `vp exec toolchain lint`, `guard`, `verify`, and `ready`.
- Direct commands: `vp install`, `vp check`, `vp exec no-comments`, `vp exec standard`, `vp exec knip`, `vp run guard:check`, `vp test run`, `vp exec formal`, `vp run rust:check`, `vp run rust:test`, `vp run lean:check`.
- Keep all authored source files comment-free and keep exact dependency and toolchain pins in their manifests rather than duplicating them in prose.
