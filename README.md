# Proofseam

Catch weakened proofs, spec drift, and unsafe boundaries in Lean 4, Rust, and TypeScript.

A proof can compile and still stop proving what you think it proves. Proofseam diffs the guarantees themselves and gives you a concrete counterexample when something quietly gets weaker.

[Visit website](https://www.proofseam.com)

## Use with your coding agent

Paste this into any coding agent:

```text
Read https://www.proofseam.com/llms.txt, then use Proofseam (`npx -y @proofseam/cli`) to check this repo for weakened proofs, spec drift, and unsafe boundaries. Show me each finding with its counterexample, and ask before you change any code.
```

Or install the CLI yourself:

```sh
npm install -g @proofseam/cli
```

## Example

Say `base.lean` proves `f x = x + 1`, and a later edit changes the theorem to `f x ≥ x`. Both files compile.

```sh
dir=$(mktemp -d)
printf '%s\n' 'def f (x : Nat) := x + 1' \
  'theorem bound (x : Nat) : f x = x + 1 := rfl' > "$dir/base.lean"
printf '%s\n' 'def f (x : Nat) := x + 1' \
  'theorem bound (x : Nat) : f x ≥ x := by unfold f; omega' > "$dir/head.lean"
npx -y @proofseam/cli witness "$dir/base.lean" "$dir/head.lean" --gate
```

Proofseam exits `2` with `SILENT_WEAKENING` and a concrete witness showing that `f x = x` now satisfies the new theorem even though it breaks the old one.

## What it checks

- **Lean 4:** diffs theorem statements and definitions (`witness`), kernel-checks modules (`verify`), and rejects forbidden proof syntax like `sorry`, `admit`, `unsafe`, or `implemented_by` (`analyze`).
- **TypeScript & JavaScript:** flags `Date.now`, `Math.random`, `eval`, and `Function` (`analyze`), and checks transitive module imports at a boundary (`gate boundary`). Supports Effect 4 and `@alchemy.run/domain` state/migration checks (`gate stateful-drift`).
- **Rust:** audits `#![no_std]` and `#![forbid(unsafe_code)]` crates (`realize audit`), and checks conformance vectors across native and `wasm32` (`realize verify`).
- **Any other language:** compares black-box reference and candidate executables over JSONL traces (`trace-diff`).

## Common commands

```sh
proofseam analyze --cwd . --json
proofseam witness base.lean head.lean --gate --json
proofseam verify My.Module --project path/to/lake-project --show --json
proofseam gate boundary boundary.json --json
proofseam gate stateful-drift stateful.json --json
proofseam trace-diff --ref-cmd ./ref --port-cmd ./candidate --min-ticks 100 --max-ticks 100 --seed 1 --json
```

See [skills/proofseam/SKILL.md](skills/proofseam/SKILL.md) for JSON input shapes and full flag details.

## Exit codes

- `0`: passed (or completed in non-gating mode such as `analyze --preview` or `witness` without `--gate`).
- `1`: usage, IO, schema, or tool error (`trace-diff` and `trace-audit` also return `1` on divergence).
- `2`: finding or gate failure (in `gate stateful-drift`, means the implementation broke the contract).
- `3`: `BOUNDARY_CHANGE` in `gate stateful-drift` (the schema or invariant itself changed; stop for human review).

## MCP server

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

Exposes `proofseam_explain`, `proofseam_analyze`, and `proofseam_gate_boundary` over stdio.

## Developing from source

```sh
git clone https://github.com/birbprophet/proofseam.git
cd proofseam
vp install
vp exec toolchain ready
```

[Website](https://www.proofseam.com) · [Agent skill](skills/proofseam/SKILL.md) · [Trust model](trust.md) · [Contributing](CONTRIBUTING.md) · [Security](SECURITY.md) · [License](LICENSE)
