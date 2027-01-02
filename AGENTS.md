# Proofseam

Catch silent spec drift and weakened guarantees in Lean 4, `#![no_std]` Rust, and Effect 4 TypeScript.

## Invariants

- **Soundness:** preserve or strengthen every specification, theorem, guard, kernel check, and baseline; fail closed on missing inputs, timeouts, or unresolved checks.
- **Language split:** write hot compute and trusted code in Rust; write orchestration in TypeScript with Effect.
- **Runners:** public repo; run CI on GitHub-hosted `ubuntu-latest` (with `macos-15` reserved for `kcheck-release.yml`).
- **Proof-first:** verify behavior exclusively with Lean proofs, formal models, deterministic simulation, property, model-based, and conformance checks, plus mutation breaks and bug replay (with external sealed-holdout support).
- **Strict checks:** keep every lint and guard passing cleanly across all languages (`standard`, `vp check`, `knip`, `no-comments`, `rust:check`, `lean:check`) with zero waivers, zero debt ratchets, and zero `standard.exempt` entries.
- **Executable checks over prose:** enforce repository rules through executable checks and reserve prose for guidance beyond what executable checks can express.
- **CI budget:** keep `ready.yml` within 120s, cancel superseded runs (`concurrency.cancel-in-progress`), and key caches by content (`hashFiles`).
- **Comment-free source:** keep authored source files pure code with zero comments.
- **Layer isolation:** `@proofseam/cli` depends strictly on `@proofseam/core` (one-way dependency); `@proofseam/ops` is private repository tooling unimported by any other package; `lean/` and `rust/` stand alone. `.semguard/rules/core-domain-boundaries.dl` defines the domain boundaries within core.

## Sources of truth

- Checks: `toolchain.manifest.json`, run with `vp exec toolchain lint|guard|verify|ready`.
- Trust boundary: `SECURITY.md`. Formal targets: `specs.json`.
- Version pins (declared solely in manifests): `package.json`, `.node-version`, `rust-toolchain.toml`, `rust/Cargo.toml`, `lean/lean-toolchain`, `lean/lakefile.toml`.

## After a task

When you finish a task, file each friction point that slowed you down (flaky check, broken script, stale doc) or required a workaround (awkward or missing API, poor developer experience) as its own GitHub issue labelled `agent-complaint` (skip filing when the run went smoothly). Describe what happened, how to reproduce it, what it cost, and the workaround used. Leave the fix to the nightly run, which opens review PRs for safe complaints for human merge.

- Add a comment to an existing open complaint when one already tracks the same friction. Subagents report friction to their parent; the nightly run skips filing complaints.
- Keep issues strictly free of secrets and customer data. Report security findings exclusively to the user through a private channel.

## Design Principles

- Use a single-engine kernel reduction path (`nbe/`) across the trust boundary so one engine owns all soundness semantics and edge cases.
- Use fallible `#[cold]` reservations (`len < cap` fast path + `try_reserve` returning `Fail::Nodes`) in `proofseam-kcheck-core` so OOM fails closed gracefully while keeping hot-path instruction counts minimal.
- Use clean-room Apache/MIT engineering for all kernel code, limiting kernel references to official Lean 4 specifications, permissive Apache/MIT prior art, and clean-room derivations.
- Use monotone budget cliffs and deterministic cost counters so identical inputs hit identical accept/reject boundaries across machines.
- Use structural AST or grammar validation when mutating or extracting TS, Rust, or Lean contracts, failing closed on unparseable constructs.

## Subsystem Goals

- **Kernel Checker (`proofseam-kcheck-core`):**
  - **Command:** paired `perf stat -e instructions:u,cycles:u` on full 6.74 GB Mathlib (or `valgrind --tool=cachegrind` on `std.ndjson` when PMU is unavailable), plus `arena-kcheck parity` and `limits`.
  - **Metric:** retired `instructions:u` (`< 200 G` full Mathlib), `cycles:u`, and 1-job / 8-job wall time.
  - **Anti-gaming invariants:** `492/492` Arena (`0` wrong accepts, `0` diffs), `238/238` Round (`0` diffs), `330/330` monotone budget cliffs (`0` regressions), `Peak RSS <= +5%`, `#![no_std]` + `#![forbid(unsafe_code)]`, `kcheck-alloc` and `cargo clippy -- -D warnings` green.
- **Contracts, Witness & Verifier (`@proofseam/core`, `@proofseam/cli`):**
  - **Command:** `vp exec toolchain lint && vp exec toolchain guard && vp exec formal`.
  - **Metric:** `100%` of `specs.json` formal break triples killed (`0` survivors), `ready.yml` wall `< 120s`, `<= 40` concurrent CI jobs (`<= 25` formal shards).
  - **Anti-gaming invariants:** `specs-anchors` and `contract-lock` strictly monotonic, zero `standard.exempt`, zero comments (`no-comments`), zero nondeterministic globals (`dogfood`).
