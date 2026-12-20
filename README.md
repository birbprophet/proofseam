# Proofseam

Catch silent specification drift and weakened guarantees in Lean 4, Rust, and TypeScript—even when every proof compiles.

## Use with your coding agent

Paste this prompt into any coding agent:

```text
Read https://raw.githubusercontent.com/birbprophet/proofseam/main/skills/proofseam/SKILL.md, then use Proofseam (`npx -y @proofseam/cli`) to audit this repository for silent spec drift, weakened guarantees, seam-boundary leaks, and unverified proof claims. Show me each finding with its witness or counterexample, and ask before you change any code.
```

Or install the CLI directly:

```sh
npm install -g @proofseam/cli
```

## How it works

Suppose a proof compiles, but the theorem quietly changed from an exact equality to a lower bound:

```sh
dir=$(mktemp -d)
printf '%s\n' 'def f (x : Nat) := x + 1' \
  'theorem bound (x : Nat) : f x = x + 1 := rfl' > "$dir/base.lean"
printf '%s\n' 'def f (x : Nat) := x + 1' \
  'theorem bound (x : Nat) : f x ≥ x := by unfold f; omega' > "$dir/head.lean"
npx -y @proofseam/cli witness "$dir/base.lean" "$dir/head.lean" --gate
```

Proofseam exits `2` with `SILENT_WEAKENING` and a discriminating witness showing that a weaker function (`f x = x`) now satisfies the theorem.

Add `--json` for machine-readable output. With `--gate`, equivalent, added, and proved-stronger theorems pass; weaker, removed, uncovered, and unresolved changes exit `2`. Use `--immutability --gate` to require existing theorem statements and dependencies to keep their hashes. Without `--gate`, a completed comparison exits `0` even when drift is present—always read the report.

## Common commands

```sh
proofseam analyze --cwd . --json
proofseam analyze --cwd . --fix --dry-run --json
proofseam gate boundary boundary.json --json
proofseam gate stateful-drift stateful.json --json
proofseam verify My.Module --project path/to/lake-project --show --json
```

`analyze --preview` is exploratory and exits `0` even with findings. Use plain `analyze` as a gate. `--fix --dry-run` previews narrow mechanical rewrites (`eval` string literals and single-return `Function` calls) and still exits `2` when findings remain unapplied. JSON input shapes are documented in [skills/proofseam/SKILL.md](skills/proofseam/SKILL.md).

## Language support

| Surface | What Proofseam checks | Boundary |
| --- | --- | --- |
| TypeScript & JavaScript | `analyze` flags nondeterminism (`Date.now`, `Math.random`) and unsafe code (`eval`, `Function`) across `.js`/`.ts`/`.jsx`/`.tsx` (including `c`/`m` variants). `gate boundary` walks transitive module dependencies. Supports Effect 4 and `@alchemy.run/domain` models. | Not a whole-program TypeScript prover. Boundary resolution infers `.ts`, `.tsx`, `.mts`, `.cts`, `.js`, `.mjs`, `.cjs`; other extensions need an explicit specifier. |
| Lean 4 | `witness` diffs Lean files or module trees; `verify` kernel-checks modules; `analyze` rejects forbidden proof syntax (`sorry`, `admit`, `unsafe`, `implemented_by`, etc.). | Lean 4 only. |
| Rust | `realize audit` checks `#![no_std]`, `#![forbid(unsafe_code)]` crates; `realize verify` runs native conformance vectors and `wasm32` checks. | `analyze` does not scan `.rs`; `std` and `unsafe` Rust are outside the audit contract. |
| Any other language | `trace-diff` compares black-box executable oracles via JSONL traces (`tick`, `state`, optional `events` and `actions`). | No source parsing, invariant inference, or built-in HTTP/WASM transport; wrap HTTP or WASM oracles as direct executables. |

```sh
proofseam trace-diff --ref-cmd ./reference-oracle --port-cmd ./candidate --min-ticks 100 --max-ticks 100 --seed 1 --json
```

Only `equivalent` exits `0`. Finite trace equivalence is differential evidence, not a proof of absence.

## Evidence levels and exit codes

Proofseam separates **Differential** (finite traces/vectors), **SMT-Bounded** (bounded state/migration checks), and **Kernel-Proven** (Lean kernel + independent kernel quorum) evidence. Lower evidence never upgrades to a higher level.

Most commands return `0` on pass, `1` on usage/IO/schema/tool error, and `2` on a finding or gate refusal. Exceptions:

- `gate stateful-drift`: `0` `PASS_SEALED`, `1` infra/input error, `2` `IMPL_VIOLATION` (fix code and add a regression test from the witness), `3` `BOUNDARY_CHANGE` (stop for human review).
- `formal`: `1` findings/execution error, `2` usage error.
- `trace-diff` and `trace-audit`: `1` divergence, refusal, or error.
- `analyze --preview`, `witness` without `--gate`, and advisory `realize` exit `0` after a completed run even with findings.

## MCP server (stdio)

Works with any MCP client:

```json
{
  "mcpServers": {
    "proofseam": {
      "command": "npx",
      "args": ["-y", "@proofseam/cli", "mcp"]
    }
  }
}
```

Exposes `proofseam_explain`, `proofseam_analyze`, and `proofseam_gate_boundary` over JSON-RPC 2.0 stdio (`0` on clean EOF, `1` on error).

## Developing from source

```sh
git clone https://github.com/birbprophet/proofseam.git
cd proofseam
vp install
vp exec toolchain ready
```

[Agent skill](skills/proofseam/SKILL.md) · [Trust model](trust.md) · [Contributing](CONTRIBUTING.md) · [Security](SECURITY.md) · [License](LICENSE)
