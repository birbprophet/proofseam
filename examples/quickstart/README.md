# Proofseam quickstart

Run these commands from `examples/quickstart` with the Node version in `.node-version` or newer. Each command uses `npx -y @proofseam/cli`; `witness` also requires the Lean 4 toolchain pinned in `lean/lean-toolchain` via `elan`. The Node CLI runs these Z3 migrations directly; `bun` is only needed when Spock or Bun-specific scripts are invoked.

## 1. Catch a weakened Lean theorem

`lean/base.lean` proves `both a b = true ↔ (a = true ∧ b = true)`. `lean/head.lean` keeps only one direction of the equivalence. Both files compile, but the guarantee got weaker.

```sh
npx -y @proofseam/cli witness lean/base.lean lean/head.lean --gate --json
```

Exit code `2`, verdict `SILENT_WEAKENING`, with the witness `a = false, b = false`.

## 2. Separate an implementation bug from a boundary change

`stateful.json` keeps the same schema and applies `offset: { "balance": 1 }`, so the implementation breaks the contract.

```sh
npx -y @proofseam/cli gate stateful-drift stateful.json --json
```

Exit code `2`, verdict `IMPL_VIOLATION`, counterexample `{ "balance": 0 } -> { "balance": 1 }`.

`stateful-boundary.json` widens the `head` domain from `max: 100` to `max: 101`, so the boundary itself changed.

```sh
npx -y @proofseam/cli gate stateful-drift stateful-boundary.json --json
```

Exit code `3`, verdict `BOUNDARY_CHANGE`, witness `{ "balance": 101 }`.

## 3. Scan a TypeScript seam and gate its imports

`analyze` scans every source file in this directory and reports `Date.now()` in `src/risky.ts`.

```sh
npx -y @proofseam/cli analyze --cwd . --json
```

Exit code `2`, finding `PROOFSEAM_NONDETERMINISM` in `src/risky.ts`.

`gate boundary` follows transitive imports from declared roots. `src/seam.ts` reaches only pure BigInt math in `src/pricing.ts`, so the clean seam is accepted.

```sh
npx -y @proofseam/cli gate boundary boundary.json --json
```

Exit code `0`, accepted seam.

`src/risky-seam.ts` imports `src/risky.ts`, so the risky seam is refused.

```sh
npx -y @proofseam/cli gate boundary boundary-risky.json --json
```

Exit code `2`, finding `PROOFSEAM_NONDETERMINISM` via `src/risky-seam.ts -> src/risky.ts`.

See [skills/proofseam/SKILL.md](../../skills/proofseam/SKILL.md) for the full input shapes and exit-code table.
