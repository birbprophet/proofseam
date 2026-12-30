# Proofseam

Catch silent spec drift and weakened guarantees in Lean 4, `#![no_std]` Rust, and Effect 4 TypeScript.

## Invariants

- **Soundness:** never weaken a specification, theorem, guard, kernel check, or baseline to pass. Anything missing, timed out, or unresolved fails closed.
- **Language split:** Rust for hot compute and trusted code; TypeScript with Effect for orchestration.
- **Runners:** public repo; CI runs on GitHub-hosted `ubuntu-latest` only (sole exception: `macos-15` in `kcheck-release.yml`).
- **Proof-first:** back behavior with Lean proofs, formal models, deterministic simulation, or property, model-based, and conformance checks, plus mutation breaks and bug replay (with external sealed-holdout support). Add no traditional unit tests.
- **No waivers or ratchets:** no debt ratchets, no waivers, strict lint in every language (`standard`, `vp check`, `knip`, `no-comments`, `rust:check`, `lean:check`).
- **Executable checks over prose:** delete prose that a check already enforces.
- **CI budget:** target: `ready.yml` within 120s, superseded runs are cancelled (`concurrency.cancel-in-progress`), caches are content-addressed (`hashFiles`).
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

## Design Principles

- Prefer single-engine kernel reductions (`nbe/`) over speculative dual-engine fast paths when both share the trust boundary; a second engine doubles the soundness surface and drifts on edge cases.
- Prefer fallible `#[cold]` reservations (`len < cap` fast path + `try_reserve` returning `Fail::Nodes`) over infallible `Vec`/`Box` growth in `proofseam-kcheck-core` so OOM fails closed without aborting or adding hot-path instructions.
- Prefer clean-room Apache/MIT engineering over inspecting restricted-license kernels; never clone, read, or reference `bee-lean`.
- Prefer monotone budget cliffs and deterministic cost counters over heuristic or wall-clock cutoffs so identical inputs hit identical accept/reject boundaries across machines.
- Prefer structural AST or grammar validation over regex heuristics when mutating or extracting TS, Rust, or Lean contracts; fail closed on unparseable constructs rather than risking silent mis-edits.

## Subsystem Goals

- **Kernel Checker (`proofseam-kcheck-core`):**
  - **Command:** paired `perf stat -e instructions:u,cycles:u` on full 6.74 GB Mathlib (or `valgrind --tool=cachegrind` on `std.ndjson` when PMU is unavailable), plus `arena-kcheck parity` and `limits`.
  - **Metric:** retired `instructions:u` (`< 200 G` full Mathlib), `cycles:u`, and 1-job / 8-job wall time.
  - **Anti-gaming invariants:** `492/492` Arena (`0` wrong accepts, `0` diffs), `238/238` Round (`0` diffs), `330/330` exact budget cliffs preserved, `Peak RSS <= +5%`, `#![no_std]` + `#![forbid(unsafe_code)]`, `level.rs` unchanged, `kcheck-alloc` and `cargo clippy -- -D warnings` green.
- **Contracts, Witness & Verifier (`@proofseam/core`, `@proofseam/cli`):**
  - **Command:** `vp exec toolchain lint && vp exec toolchain guard && vp exec formal`.
  - **Metric:** `100%` of `specs.json` formal break triples killed (`0` survivors), `ready.yml` wall `< 120s`, `<= 40` concurrent CI jobs (`<= 25` formal shards).
  - **Anti-gaming invariants:** `specs-anchors` and `contract-lock` strictly monotonic, zero `standard.exempt`, zero comments (`no-comments`), zero nondeterministic globals (`dogfood`).
