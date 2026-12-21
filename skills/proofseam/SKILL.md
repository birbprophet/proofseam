---
name: proofseam
description: Hunt implementation bugs and specification drift with the Proofseam CLI or stdio MCP server while respecting fail-closed evidence boundaries.
---

# Proofseam

Use this skill when reviewing or changing code that has a seam, invariant, schema migration, executable oracle, Lean specification, or verified artifact.

`proofseam` is the CLI (`npx -y @proofseam/cli` if not installed globally).

Do not weaken a specification, invariant, schema, boundary, test, or gate to silence Proofseam. Treat Proofseam output as evidence to explain, not as a nuisance to suppress.

## Assurance rungs

The rung names are evidence classes. A lower rung never upgrades itself into a higher rung.

| Rung | What it establishes | Current CLI surface | Hard limit |
| --- | --- | --- | --- |
| Differential | Candidate behavior matches an executable oracle over checked inputs and traces. A full Differential seam also needs shrinking, a mutation kill-rate floor, and entrypoint binding. | `proofseam trace-diff`, `proofseam trace-audit`, conformance vectors in `proofseam realize verify`. | `trace-diff` alone is finite oracle evidence and does not establish the mutation kill-rate floor. Entrypoint-bound receipts still need `trace-audit` for seam coverage. No source-level proof is implied. |
| SMT-Bounded | Bounded schema, migration, transition, invariant, arithmetic, or conformance properties hold inside the explored domain. | `proofseam formal`, `proofseam gate stateful-drift`. | Bounds are part of the evidence. Correctness outside those bounds and unmodeled effects are not established. |
| Kernel-Proven | Lean kernel evidence over the exact artifact or module. A full Kernel-Proven seam also requires independent kernel quorum evidence; a single kernel never passes a multi-kernel quorum policy. | `proofseam verify`, verifier and quorum gates. `witness` compares Lean specifications. | Default `verify --show` output is Lean kernel evidence, not by itself a multi-kernel quorum proof. `witness` drift evidence is not proof that an implementation satisfies either specification. Kernel evidence applies to Lean only and does not prove that the Lean specification captured the human requirement. |

## Language support

TypeScript/JavaScript, Rust, and Lean 4 are the only implementation source surfaces with CLI support.

| Language or surface | Supported use | Not supported |
| --- | --- | --- |
| TypeScript and JavaScript | `analyze` scans `.js`, `.jsx`, `.ts`, `.tsx`, and their `c`- or `m`-prefixed variants (`.cjs`, `.cjsx`, `.cts`, `.ctsx`, `.mjs`, `.mjsx`, `.mts`, `.mtsx`). It reports `Date.now` and `Math.random` as nondeterminism and `eval` or `Function` as unsafe code. `gate boundary` follows a JavaScript/TypeScript module graph and checks transitive seam dependencies, unsafe code, nondeterminism, floating-point arithmetic, and allowlist pinning. Dependency resolution infers `.ts`, `.tsx`, `.mts`, `.cts`, `.js`, `.mjs`, and `.cjs`. Effect 4 and `@alchemy.run/domain` models are the supported TypeScript modeling surface. | It is not a whole-program TypeScript proof system and does not prove arbitrary runtime effects. The boundary resolver infers exactly `.ts`, `.tsx`, `.mts`, `.cts`, `.js`, `.mjs`, and `.cjs`; other scanned extensions need an explicit exact specifier. |
| Lean 4 | `analyze` scans `.lean` for forbidden proof syntax. `witness` compares Lean files or module directories and `verify` kernel-checks a Lean module. | Non-Lean specifications are outside `witness` and `verify`. |
| Rust | `realize audit` performs a static `#![no_std]`, `#![forbid(unsafe_code)]` crate audit. `realize verify` is the request-driven realization path with native vector execution and a `wasm32` check. | `analyze` does not scan `.rs`; `std` Rust and unsafe Rust are outside the realization audit contract. |
| Python, Go, Java, C, C++, Solidity, and other languages | Use a black-box executable oracle through `trace-diff`. Oracle commands must be directly executable and write JSONL to stdout. HTTP or WASM oracles need an executable wrapper. JSON vectors can be adapted into a custom oracle. | No source parsing, type extraction, invariant inference, kernel proof, built-in HTTP transport, WASM embedding, or generic standalone JSON-vector checker is provided for these languages. |

## Exit codes that control agent behavior

Exit codes are command-specific. Do not apply the stateful-drift split to every command.

| Command | `0` | `1` | `2` | `3` |
| --- | --- | --- | --- | --- |
| `analyze` | Clean, preview completed, or baseline operation succeeded. | Usage, IO, configuration, or schema error. | Findings, baseline regression, or failed baseline operation. | Unused. |
| `check` | Every enabled tier passed. | Usage, IO, or configuration error. | A tier failed. | Unused. |
| `formal` | Checks passed, or doctor found no manifest problems. | Findings or execution error. | Usage error. | Unused. |
| `witness` | Completed successfully; with `--gate`, no blocking drift. Without `--gate`, completion does not mean drift was absent. | Error. | Blocked gate or failed analysis. | Unused. |
| `verify` | Kernel check or statement inspection succeeded. | Usage error. | Rejection. | Unused. |
| `gate boundary`, `anti-theater`, `transcript`, or `quorum` | Accepted. | Usage, IO, or schema error. | Gate refusal. | Unused. |
| `gate stateful-drift` | `PASS_SEALED`. | Usage, IO, schema, or infrastructure error. | `IMPL_VIOLATION`; fix the implementation and add a regression test using the witness. | `BOUNDARY_CHANGE`; stop and ask a human because the schema, invariant, or boundary changed. |
| `cache` | Hit or valid operation. | Usage, IO, schema, or DAG error. | Miss or tampered entry. | Unused. |
| `env` | All required toolchain binaries (`lean`, `lake`, `leanchecker`, `cargo`, `rustc`) found. | Usage or IO error. | A required toolchain binary is missing. Optional binaries (`nanoda_bin`, `con-leche`, `proofseam-kcheck`) never block exit `0`. | Unused. |
| `mcp` | Clean EOF. | Usage or transport error. | Unused. | Unused. |
| `trace-diff` | Equivalent verdict. | Divergence, incomplete trace, refusal, or error. | Unused. | Unused. |
| `trace-audit` | Every seam passed. | Any refusal or error. | Unused. | Unused. |
| `realize audit` or `realize verify` | Completed run (passing, or any verdict in advisory mode). | Usage, IO, or configuration error. | Blocked gate. | Unused. |

`analyze --preview` is exploratory and exits `0` even when it prints findings. Use plain `proofseam analyze --cwd DIR` when the result must gate work. `realize audit` and `realize verify` are advisory unless `--gate` or gate configuration is active; in advisory mode, a completed run exits `0` even when its verdict fails.

## Core workflow

Run help when uncertain; it is the command contract:

```sh
proofseam help
proofseam env --json
proofseam check --help
proofseam watch --help
proofseam analyze --help
proofseam gate --help
proofseam witness --help
proofseam realize --help
proofseam verify --help
proofseam trace-diff --help
```

## Session environment setup

Run `proofseam env` at the start of an agent session to inspect pinned Lean 4, `lake`, `leanchecker`, `cargo`, `rustc`, `nanoda_bin`, `con-leche`, and `proofseam-kcheck` binaries and get a shell-safe `export PATH='...'` line:

```sh
proofseam env
proofseam env --cwd . --json
```

Exact toolchain and package version pins live in the repository authority manifests (`lean/lean-toolchain`, `lean/lakefile.toml`, `rust-toolchain.toml`, `rust/Cargo.toml`, `.node-version`, and `package.json`). Do not duplicate version pins in prose.

## Tiered checks and live watch

Run every enabled tier (`formal`, `witness`, `realize`, `verifier`) configured by `proofseam.json`, or inferred from `specs.json` and `lean/lakefile.toml`:

```sh
proofseam check --cwd . --json
proofseam check --cwd . --tui
```

Watch a workspace with the interactive terminal UI when stdout is a TTY, or emit a single fail-closed check snapshot in non-TTY or `--json` mode:

```sh
proofseam watch --cwd . --cache-dir .proofseam/cache
proofseam watch --cwd . --json
```

## Rust realization

Audit `#![no_std]`, `#![forbid(unsafe_code)]` Rust crates or execute request-driven realization checks (`realize verify` compiles and executes conformance vectors plus a `wasm32` check):

```sh
proofseam realize audit --cwd . --config proofseam.json
proofseam realize verify --help
```

`realize audit` and `realize verify` are advisory unless gated; when gated, a blocked verdict exits `2`.

Scan before editing and again after editing. The scan skips `.git`, `.lake`, `node_modules`, and `dist`:

```sh
proofseam analyze --cwd . --json
```

Preview safe mechanical rewrites without applying them. Unapplied findings still make the dry run exit `2`; inspect the `fixes` plan rather than treating that exit as a rewrite failure:

```sh
proofseam analyze --cwd . --fix --dry-run --json
```

The current mechanical rewrites are narrow: pure string-literal `eval` expressions and pure single-return `Function` constructor calls in JavaScript or TypeScript. Apply them only after reviewing the dry-run patch:

```sh
proofseam analyze --cwd . --fix --json
```

A finding without a mechanical rewrite is fixed manually. Use the explain registry for a deterministic repair recipe:

```sh
proofseam witness explain PROOFSEAM_UNSAFE_CODE
```

## Boundary gate

`proofseam gate boundary` checks the transitive dependencies of explicit entrypoint files. `roots` is a non-empty array of files, not directories, resolved relative to `cwd`. Write a JSON input such as:

```json
{
  "cwd": "/absolute/path/to/target-repo",
  "roots": ["src/seam.ts"],
  "seamDependencies": { "require": true }
}
```

Only `cwd`, `roots`, and `seamDependencies.require` are required. `require: true` enables transitive seam dependency evaluation. `seamDependencies.allow`, `verifiedModules`, and `assurancePath` are optional; add them only when they are intentional.

When `verifiedModules` is present, root files count as verified and pure non-root modules outside that set are treated as unverified. When it is omitted, pure modules pass without an explicit verified list. Then run:

```sh
proofseam gate boundary boundary.json --json
```

An unverified transitive import is a gate refusal (`2`), not a style warning. Either route through a verified module, add an intentional dependency to `seamDependencies.allow` and pin it in the assurance manifest's `allowedExternalDeps` when `assurancePath` is used, or remove the dependency.

## Stateful drift gate

`proofseam gate stateful-drift` accepts one JSON object. The input is deliberately bounded.

For a schema migration, `kind` is `migration`; `base` and `head` each contain one to thirty-two fields. A numeric field is `{ "min": MIN, "max": MAX }` with integer bounds from `-1000000000` through `1000000000`; an enum field is a non-empty array of string literals. Optional `invariant` adds numeric bounds that the migrated state must satisfy. Optional `offset` is a per-field integer added by the migration model. Both apply only to numeric fields.

```json
{
  "kind": "migration",
  "seamId": "balance",
  "base": { "balance": { "min": 0, "max": 100 } },
  "head": { "balance": { "min": 0, "max": 100 } },
  "offset": { "balance": 0 }
}
```

For a state machine, `kind` is `aggregate`; `initial`, transition endpoints, and invariant bounds are integers from `-1000000000` through `1000000000`. `depth` is an integer from `0` through `32`, and each machine has an integer `invariant` interval plus at most `128` transitions. `event` may be any JSON value.

```json
{
  "kind": "aggregate",
  "seamId": "counter",
  "initial": 0,
  "depth": 2,
  "base": {
    "invariant": { "min": 0, "max": 2 },
    "transitions": [
      { "from": 0, "event": "inc", "to": 1 },
      { "from": 1, "event": "inc", "to": 2 }
    ]
  },
  "head": {
    "invariant": { "min": 0, "max": 2 },
    "transitions": [
      { "from": 0, "event": "inc", "to": 1 },
      { "from": 1, "event": "inc", "to": 2 }
    ]
  }
}
```

Run it with:

```sh
proofseam gate stateful-drift stateful.json --json
```

Interpretation is strict:

- `PASS_SEALED` (`0`): the boundary is unchanged and no violation was found inside the declared bounded input.
- `IMPL_VIOLATION` (`2`): preserve the solid boundary, fix the implementation, and convert the returned counterexample state or trace into a permanent regression test.
- `BOUNDARY_CHANGE` (`3`): the solid schema, invariant, or boundary itself changed. Stop and ask the human reviewer; do not silently accept or weaken it.
- `INFRA_ERROR` (`1`): fix input shape, tooling, timeouts, or the harness before inferring anything about implementation correctness.

## Lean specification drift

Compare two Lean files or module directories. Use `--project DIR` when they depend on a Lake project:

```sh
proofseam witness base.lean head.lean --json
proofseam witness base.lean head.lean --gate
proofseam witness base.lean head.lean --immutability --gate
```

`--gate` returns `2` for weaker, removed, uncovered, or unresolved changes. Equivalent, added, and proved-stronger guarantees do not block. `--immutability` is a separate check that existing theorem statements and dependencies keep their hashes. Read the witness or drift classification before editing. A human owns intentional boundary changes.

Inspect kernel-elaborated theorem statements without cache reuse:

```sh
proofseam verify My.Module --project path/to/lake-project --show --json
proofseam verify My.Module --project path/to/lake-project --show --theorem Namespace.theorem_name --json
```

`--show` bypasses caches and can print a large transitive closure. Use `--theorem` to narrow it. The theorem argument is the fully qualified Lean declaration name, including any namespace, not a module-relative suffix.

## Black-box differential testing

For a language without source support, compare a reference oracle and candidate through JSONL traces:

```sh
proofseam trace-diff --ref-cmd ./reference-oracle --port-cmd ./candidate --min-ticks 100 --max-ticks 100 --seed 1 --json
```

Each command is executed directly, without a shell. Its stdout must contain one JSON object per line. `tick` is a nonnegative integer and `state` is a JSON object; optional `events` is an array and optional `actions` is any JSON value. Ticks must align across both traces and strictly increase. Step objects reject extra top-level keys. HTTP or WASM oracles must be wrapped in a direct executable command; `trace-diff` has no built-in HTTP transport or WASM embedding:

```json
{ "tick": 0, "state": { "n": 0 }, "actions": [], "events": [] }
```

`--min-ticks` is the minimum evidence floor for an `equivalent` verdict. `--max-ticks` caps the compared prefix. `--seed` and `--max-ticks` reach command oracles as the `PROOFSEAM_TRACE_SEED` and `PROOFSEAM_TRACE_MAX_TICKS` environment variables. Use `--ref-trace` and `--port-trace` for pre-recorded JSONL files. `--out-receipt PATH` writes the receipt and `--out-vector PATH` writes the failing-vector JSON when a divergence produces one. Add `--ref-entry PATH` and `--port-entry PATH` when receipts must bind entrypoint file digests for `trace-audit`. Only an `equivalent` verdict exits `0`. A divergence is implementation evidence to minimize and convert into a regression test; it is not proof of absence when the verdict is equivalent.

## MCP over stdio

PATH executable configuration:

```json
{
  "mcpServers": {
    "proofseam": {
      "command": "proofseam",
      "args": ["mcp"]
    }
  }
}
```

Source-checkout configuration:

```json
{
  "mcpServers": {
    "proofseam": {
      "command": "bun",
      "args": [
        "run",
        "/absolute/path/to/proofseam/packages/cli/src/cli.ts",
        "mcp"
      ]
    }
  }
}
```

The server speaks JSON-RPC 2.0 over stdio and exposes three tools:

- `proofseam_explain` with `code`.
- `proofseam_analyze` with optional `cwd`, `preview`, `fix`, `dryRun`, and `baseline` (`init` or `update`).
- `proofseam_gate_boundary` with `cwd`, `roots`, `seamDependencies`, and optional `verifiedModules` and `assurancePath`.

The MCP process exits `0` on clean EOF and `1` on usage or transport error.

## Regression-test rule

Every counterexample `x*`, migrated state `s*`, or trace `(s*, events)` must become a permanent regression test before the bug is considered fixed. The regression test must fail on the original implementation and pass after the fix. Never close a bug by narrowing the input domain, deleting the witness, editing the baseline forward, or weakening the specification unless a human explicitly approves that boundary change.
