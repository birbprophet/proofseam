# Security Policy

## Reporting vulnerabilities

Report suspected vulnerabilities privately through GitHub Security Advisories for `birbprophet/proofseam`. Do not open a public issue for an unremediated vulnerability.

Include the affected commit, input artifacts or minimal reproducer, execution environment, expected and actual behavior, impact, and whether untrusted proof inputs or generated code ran. Coordinate public disclosure with the maintainers so users have a fix or mitigation first.

## Trust model

Proofseam treats input specifications, external provers, extraction tools, solver output, and AI-generated scaffolding as untrusted evidence producers. They can propose proofs, witnesses, realizations, or counterexamples, but they do not become trust roots.

The soundness boundary is kernel replay of canonical Lean specifications under the pinned toolchain, combined with operating-system process and filesystem sandboxing for untrusted execution. Independent kernels, Z3, Charon/Aeneas, WASM runtimes, and repository-local checkers add cross-checking evidence; a result they emit is still marked according to what the trusted replay actually establishes.

Receipts use the status vocabulary of `@proofseam/core/contract`. Each verifier claim in a `VerificationReceipt` carries a `SurfaceStatus` of `proven`, `assumed`, `unverified`, or `inconclusive`. The sealed `AssuranceManifest` and its `AssumptionsLedger` carry an `AssuranceStatus` of `verified`, `assumed`, or `inconclusive`. The manifest schema admits `verified` only with at least one theorem, artifact, and differential vector plus a sealed `verified` assumptions ledger (with closed `trustClosure` when a `trustGraph` is attached); when a receipt is supplied, every theorem must also be backed by a `proven` claim, and `assumed`, `unverified`, and `inconclusive` claims never count toward it. The anti-theater gate (`acceptAntiTheaterReceipt`) accepts only when all eight checks pass. A tool crash, missing dependency, timeout, sandbox escape attempt, malformed artifact, or unresolved specification diff must fail closed rather than upgrade a claim.

Run untrusted specifications, proof scripts, extracted code, and generated scaffolding only inside the repository's sandboxed verification paths. Never grant them persistent credentials, network access, or write access outside their run-owned workspace.

## Scope

This policy covers Proofseam's verifier, witness, realization, receipt, CLI, and MCP surfaces. Vulnerabilities in third-party tools should also be reported upstream; report them here as well when Proofseam's integration changes their impact.
