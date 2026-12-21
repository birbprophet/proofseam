---
name: proofseam
description: Hunt implementation bugs and specification drift with the Proofseam CLI or stdio MCP server. Use when reviewing or changing code with a seam, invariant, schema migration, executable oracle, Lean specification, or verified artifact.
---

# Proofseam

Find where an implementation or specification no longer guarantees what it used to, and report exactly what the evidence supports.

Run the CLI as `proofseam`, or `npx -y @proofseam/cli` when it is not installed. `proofseam help` and `proofseam <command> --help` are the authority for commands and flags. `proofseam mcp` serves `proofseam_explain`, `proofseam_analyze`, and `proofseam_gate_boundary` over stdio.

## Invariants

- Never weaken a specification, invariant, schema, boundary, baseline, or gate, narrow an input domain, or discard a witness to get a pass.
- A human owns every intentional boundary change. On `BOUNDARY_CHANGE`, stop and ask.
- A counterexample is resolved only when a permanent regression check replays it, failing on the original implementation and passing on the fix.
- Evidence never upgrades itself to a stronger class.

## What evidence establishes

| Evidence | Commands | Limit |
| --- | --- | --- |
| Differential | `trace-diff`, `trace-audit`, `realize verify` vectors | Covers only the inputs and traces checked. `trace-diff` alone establishes neither a mutation kill rate nor seam coverage. |
| SMT-bounded | `formal`, `gate stateful-drift` | Holds only inside the declared bounds and modeled effects. |
| Kernel-proven | `verify` | Covers the exact Lean module, not whether its specification captures the requirement. One kernel never satisfies a multi-kernel quorum. |

`witness` classifies drift between Lean specifications; it does not prove an implementation satisfies either one.

## Language coverage

- **TypeScript and JavaScript:** `analyze` and `gate boundary`. Neither proves arbitrary runtime effects.
- **Lean 4:** `analyze`, `witness`, and `verify`.
- **Rust:** `realize audit` and `realize verify`, for `#![no_std]`, `#![forbid(unsafe_code)]` crates only. `analyze` does not scan `.rs`.
- **Anything else:** `trace-diff` against an executable oracle. There is no source-level support.

## Exit codes

| Command | `0` | `1` | `2` | `3` |
| --- | --- | --- | --- | --- |
| `check`, `analyze`, `witness`, `verify`, `realize audit`, `realize verify`, other `gate` commands | Passed or completed | Usage, IO, or configuration error | Findings, rejection, or refusal |  |
| `gate stateful-drift` | `PASS_SEALED` | `INFRA_ERROR`; says nothing about the implementation | `IMPL_VIOLATION`, or `VACUOUS_CHECK` when the optional `negativeControl` input fails to diverge | `BOUNDARY_CHANGE` |
| `formal` | Passed | Findings or execution error | Usage error |  |
| `trace-diff`, `trace-audit` | Equivalent, or every seam passed | Any other verdict or error |  |  |
| `env` | Required tools found | Usage or IO error | Required tool missing |  |
| `cache` | Hit or valid operation | Usage, IO, schema, or DAG error | Miss or tampered entry |  |

Exit `0` is not a pass for `analyze --preview`, `witness` without `--gate`, or `realize audit` and `realize verify` without `--gate` or gate configuration. These complete successfully even with findings, drift, or a failed verdict.

## `gate boundary` input

```json
{
  "cwd": "/absolute/path/to/target-repo",
  "roots": ["src/seam.ts"],
  "seamDependencies": { "require": true }
}
```

- `roots` lists files, not directories, relative to `cwd`. `require: true` checks transitive dependencies.
- Optional `verifiedModules` marks every pure non-root module outside the list as unverified. When omitted, pure modules pass.
- Optional `seamDependencies.allow` permits intentional dependencies. With `assurancePath`, each must also be pinned in that manifest's `allowedExternalDeps`.

## `gate stateful-drift` input

Integers range from `-1000000000` through `1000000000`.

A migration has one to thirty-two fields per side. Each field is an integer interval or a non-empty array of string literals:

```json
{
  "kind": "migration",
  "seamId": "balance",
  "base": { "balance": { "min": 0, "max": 100 } },
  "head": { "balance": { "min": 0, "max": 100 } },
  "offset": { "balance": 0 }
}
```

Optional `offset` is the integer the migration adds to a numeric field. Optional `invariant` maps numeric fields to intervals the migrated state must satisfy.

An aggregate is a state machine explored to `depth` `0` through `32`, with at most `128` transitions per side. `event` is any JSON value:

```json
{
  "kind": "aggregate",
  "seamId": "counter",
  "initial": 0,
  "depth": 1,
  "base": {
    "invariant": { "min": 0, "max": 1 },
    "transitions": [{ "from": 0, "event": "inc", "to": 1 }]
  },
  "head": {
    "invariant": { "min": 0, "max": 1 },
    "transitions": [{ "from": 0, "event": "inc", "to": 1 }]
  }
}
```

## `trace-diff` traces

Each trace is JSONL with one object per line and no other top-level keys:

```json
{ "tick": 0, "state": { "n": 0 }, "actions": [], "events": [] }
```

- `tick` is a nonnegative integer that strictly increases and aligns across both traces. `state` is an object. `actions` (any JSON) and `events` (an array) are optional.
- Oracle commands run without a shell, so HTTP or WASM oracles need an executable wrapper.
- `--min-ticks` sets the evidence floor for an equivalent verdict; `--max-ticks` caps the compared prefix.
- `trace-audit` needs receipts written with `--ref-entry` and `--port-entry`.
