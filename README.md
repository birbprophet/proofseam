# Proofseam

Catch weakened proofs, spec drift, and unsafe boundaries in Lean 4, Rust, and TypeScript.

A proof can compile after its theorem gets weaker. Proofseam compares base and head specifications directly and reports when a guarantee drops, with a concrete witness when synthesis succeeds.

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

Proofseam exits `2` with `SILENT_WEAKENING` (`direction: "weaker"`, `detail: "head weaker than base"`), because `f x ≥ x` no longer implies `f x = x + 1`.

## What it checks

| Language | Commands | Checks |
| --- | --- | --- |
| Lean 4 | `witness`, `verify`, `analyze` | Compares theorem statements and definitions (`witness`), kernel-checks modules and rejects forbidden syntax such as `unsafe` or `implemented_by` (`verify` / `lean-audit`), and flags `sorry`, tactic `admit`, `debug.skipKernelTC`, and unclosed syntax (`analyze`). |
| TypeScript & JavaScript | `analyze`, `gate boundary`, `gate stateful-drift` | Flags wall-clock and random sources such as `Date.now`, `new Date()`, `Math.random`, and `crypto.randomUUID`, plus `eval`, `Function`, and circular or vacuous assertions in `Verify.model`, `fc.property`, and `checkTape` specs (`analyze`, scoped with `--include` and `--exclude`), walks transitive module imports at a boundary (`gate boundary`), and checks JSON-described schema migrations and bounded state-machine invariants (`gate stateful-drift`). |
| Rust | `realize audit`, `realize verify` | Audits `#![no_std]` and `#![forbid(unsafe_code)]` crates (`realize audit`), and executes conformance vectors natively (at least one is required unless the request sets `vectorPolicy: "none"`) while an optional `wasm32` check verifies `cargo check --lib --target wasm32-unknown-unknown` compilation (`realize verify`). |
| Other languages | `trace-diff`, `trace-audit` | Compares black-box reference and candidate executables over JSONL traces (`trace-diff`) and gates trace seam receipts (`trace-audit`). |

## Common commands

```sh
proofseam analyze --cwd . --json
proofseam witness base.lean head.lean --gate --json
proofseam verify My.Module --project path/to/lake-project --show --json
proofseam gate boundary boundary.json --json
proofseam gate stateful-drift stateful.json --json
proofseam lock --script test
proofseam lock --check --base-manifest base-lock.json --json
proofseam trace-diff --ref-cmd ./ref --port-cmd ./candidate --min-ticks 100 --max-ticks 100 --seed 1 --json
proofseam trace-diff --config proofseam.toml --name accumulator_step --json
```

See [skills/proofseam/SKILL.md](skills/proofseam/SKILL.md) for JSON input shapes and full flag details.

### Configuration files

Proofseam splits configuration across two files:

- `proofseam.json` holds existing settings (`version`, `mode`, `witness`, `realize`, `verifier`, `gates`, `contractLocks`, `traceChecks`, and `coverage`).
- `proofseam.toml` holds new declarative seams (`[[trace-diff]]`), run with `proofseam trace-diff --config proofseam.toml`.

A setting placed in the wrong file, or the same seam declared in both files, is refused (including by commands that only read `proofseam.json`) whenever a `proofseam.toml` exists. `proofseam check` does not run `proofseam.toml` declarations and reports them as not run in both text and JSON output; under `--strict-zero`, `check`, `analyze`, and `witness analyze` refuse when a `proofseam.toml` with declarations exists so they are run separately with `proofseam trace-diff --config proofseam.toml`. Projects without `proofseam.toml` see no change.

Run the TypeScript and Python example (with exact `u64`/`i64`, `abs` float tolerance, `must_hit` witnesses, and a planted `ratio_jump` fault):

```sh
proofseam trace-diff --cwd examples/declared-trace-diff --config proofseam.toml --json
```

### Obligation analysis limits

The witness API accepts a step limit through `workLimit` on obligation analysis or `obligationWorkLimit` on diagnostic collection. Omitting it uses the default budget. Positive infinity disables the cap. Zero and negative limits, including negative infinity, exhaust on the first step. NaN causes an analyzer refusal. Baselines can accept ordinary syntax errors, but cannot accept internal failures or exhaustion.

## Exit codes

- `0`: passed (or completed in non-gating mode such as `analyze --preview` or `witness` without `--gate`); `gate stateful-drift --known-violations` exits `0` when every finding is pinned, including a pinned `IMPL_VIOLATION` or `BOUNDARY_CHANGE`.
- `1`: usage, IO, schema, or tool error (`trace-diff` and `trace-audit` also return `1` on divergence).
- `2`: finding or gate failure (in `gate stateful-drift`, `IMPL_VIOLATION` or `VACUOUS_CHECK` when the optional `negativeControl` fails to diverge; with `--known-violations`, a new, changed, or stale entry exits `2`, and a stale entry makes `PASS_SEALED` exit `2`).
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

Exposes `proofseam_explain`, `proofseam_analyze`, `proofseam_gate_boundary`, `audit_assumptions`, and `spec_audit` over stdio.

## Developing from source

```sh
git clone https://github.com/birbprophet/proofseam.git
cd proofseam
vp install
vp exec toolchain ready
```

## Contributing

### Architecture boundaries

Proofseam enforces a strict lower-triangular package dependency graph (`.semguard/rules/axiomatic-layer-isolation.dl` and `.semguard/rules/core-domain-boundaries.dl`):

- `@proofseam/core` has zero internal workspace dependencies. Its `contract` domain imports no internal domain, and its `verifier`, `realize`, and `witness` domains import `contract` only (with shared `packages/core/src/mem.ts` for `verifier` and `witness`).
- `@proofseam/cli` imports only `@proofseam/core` and composes its domains.
- `@proofseam/ops` is private repository tooling: guards, dogfood runs, and CI shard selection. It may import `@proofseam/core` and `@proofseam/cli`, and neither may import it.
- `lean/` and `rust/` are standalone toolchain surfaces.

Do not add reverse or cross-sibling workspace edges. Keep target-project assumptions and local machine paths out of the repository.

### Code hygiene

- Keep authored source files comment-free across every language.
- Keep exact runtime, package, and toolchain versions in their manifests (`package.json`, `.node-version`, `rust-toolchain.toml`, `rust/Cargo.toml`, `lean/lean-toolchain`, `lean/lakefile.toml`) instead of copying version lists into prose.

### Local verification

Install dependencies with `vp install`, then run the checks defined in `toolchain.manifest.json`:

```sh
vp exec toolchain lint
vp exec toolchain guard
vp exec toolchain verify
```

Or run the full local suite with `vp exec toolchain ready`.

### Pull requests

Keep pull requests focused on one change. GitHub Actions runs the `ready` workflow automatically on pull requests against `main`. Do not weaken guards, kernel replay, or anti-gaming checks to make a test pass.

[Website](https://www.proofseam.com) · [Agent skill](skills/proofseam/SKILL.md) · [Trust model](SECURITY.md#trust-model) · [Contributing](#contributing) · [Security](SECURITY.md) · [License](LICENSE)
