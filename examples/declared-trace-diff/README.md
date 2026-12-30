# Declared Trace Diff Example

Compares a TypeScript producer (`reference.ts`) against a Python producer (`candidate.py`) using `proofseam.toml`.

It checks:

- exact `u64` values above 2^53 (`counter`),
- exact signed `i64` values (`signed_delta`),
- bounded floating-point `abs` tolerance (`ratio`),
- boolean transitions (`active`),
- mandatory `must_hit` coverage witnesses on both sides,
- a planted fault (`ratio_jump`) that must be reached, unique, non-trivial, and caught by `ratio`.

## Run

```sh
proofseam trace-diff --cwd examples/declared-trace-diff --config proofseam.toml --json
```

Run a single named declaration:

```sh
proofseam trace-diff --cwd examples/declared-trace-diff --config proofseam.toml --name accumulator_step
```
