---
name: proofseam
description: Hunt implementation bugs and specification drift with the Proofseam CLI or stdio MCP server. Use when reviewing or changing code with a seam, invariant, schema migration, executable oracle, Lean specification, or verified artifact.
---

# Proofseam

Find where an implementation or specification no longer guarantees what it used to, and report exactly what the evidence supports.

Run the CLI as `proofseam`, or `npx -y @proofseam/cli` when it is not installed. `proofseam help` and `proofseam <command> --help` are the authority for commands and flags. `proofseam mcp` serves `proofseam_explain`, `proofseam_analyze`, `proofseam_gate_boundary`, `audit_assumptions`, and `spec_audit` over stdio.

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

| Language | Commands | Limits |
| --- | --- | --- |
| TypeScript and JavaScript | `analyze`, `gate boundary` | Static source and import checks only; neither proves arbitrary runtime effects. |
| Lean 4 | `analyze`, `witness`, `verify` | Covers Lean proof syntax, base-vs-head spec diffs, and kernel replay of `.olean` modules. |
| Rust | `realize audit`, `realize verify` | `#![no_std]`, `#![forbid(unsafe_code)]` crates only. `analyze` does not scan `.rs`. `realize verify` refuses an empty vector list unless the request sets `vectorPolicy: "none"`; pin tools with `--expected-charon-commit` (full lowercase commit) and `--expected-aeneas-version`. |
| Other languages | `trace-diff`, `trace-audit` | Black-box JSONL oracle comparison only; no source-level analysis. |

## Rust allowlists

`realize audit` refuses external dependencies, Cargo features, and extra crate types unless they are listed. Use flags, or the crate's entry in `proofseam.json`; the two are combined.

```sh
proofseam realize audit crates/a --trim-workspace --gate --allow-dep libm@=0.2.16 --allow-feature default --allow-feature libm/default --allow-crate-type cdylib
```

```json
{
  "version": 1,
  "realize": {
    "crates": [
      {
        "path": "crates/a",
        "trimWorkspace": true,
        "allowedNoStdDeps": [{ "name": "libm", "exactVersion": "=0.2.16" }],
        "allowedFeatures": ["default", "libm/default"],
        "allowedCrateTypes": ["cdylib"]
      }
    ]
  }
}
```

A registry dependency must set `default-features = false` in `Cargo.toml`, unless `NAME/default` is allowed as above. `[dev-dependencies]` follow the same rules and need `--exclude-cfg-test`. Raw-pointer borrows (`&raw const`, `&raw mut`) are always refused.

A `realize verify` request uses the same three keys in `crateManifest`. Its signatures accept `{ "kind": "array", "element": T, "length": N }` anywhere and `{ "kind": "slice", "element": T }` as a whole parameter type; both take JSON arrays as vector values, with at most 1,024 elements, or 64 under `"vectorPolicy": "kernel"`.

## Exit codes

| Command | `0` | `1` | `2` | `3` |
| --- | --- | --- | --- | --- |
| `check`, `analyze`, `witness`, `verify`, `realize audit`, `realize verify`, `lock`, other `gate` commands | Passed or completed | Usage, IO, or configuration error | Findings, rejection, or refusal |  |
| `gate stateful-drift` | `PASS_SEALED` | `INFRA_ERROR`; says nothing about the implementation | `IMPL_VIOLATION`, or `VACUOUS_CHECK` when the optional `negativeControl` input fails to diverge | `BOUNDARY_CHANGE` |
| `formal` | Passed | Findings or execution error | Usage error |  |
| `trace-diff`, `trace-audit` | Equivalent, or every seam passed | Any other verdict or error |  |  |
| `env` | Required tools found | Usage or IO error | Required tool missing |  |
| `cache` | Hit or valid operation | Usage, IO, schema, or DAG error | Miss or tampered entry |  |

`verify` exits `2` when it audits no authored theorem, unless `--allow-empty` is given. `check` exits `2` when no tier runs, or when `proofseam.json` declares a Lean project or crate list that is missing. `verify --json` prints a refusal with exit `2` as one JSON object on stdout: `ok: false` with `error.message`, alongside the full immutability verdict or Assay report when there is one.

Exit `0` is not a pass for `analyze --preview`, `witness` without `--gate`, or `realize audit` and `realize verify` without `--gate` or gate configuration. These complete successfully even with findings, drift, or a failed verdict.

With `--known-violations`, `gate stateful-drift` exits `0` when every violation is pinned and `2` for a new, changed, or stale entry; `trace-diff` exits `2` for an unmatched, changed, or stale entry.

## `analyze` rules and scope

In JavaScript and TypeScript, `PROOFSEAM_NONDETERMINISM` marks any use of `Date.now`, `Math.random`, `performance.now`, `process.hrtime`, `crypto.randomUUID`, or `crypto.getRandomValues`, including aliases, destructuring, and Node modules loaded by `import`, `require`, or an alias of `require`, plus `new Date()` and `Date()`. `new Date(value)` is allowed. `randomBytes` and `randomInt` are not reported. The finding is on the line that obtains the function. Fix it by passing the value in or by using Effect `Clock` or `Random`.

```sh
proofseam analyze --include 'src/**' --exclude 'src/ui/**'
```

- `witness.include` and `witness.exclude` in `proofseam.json` set the defaults, which `check` also applies. A flag replaces the list of the same name.
- Globs are relative to `--cwd` and support `*`, `?`, and `**` as a whole segment. A folder needs `folder/**`.
- An include glob that matches no source file, or globs that leave none, exit `1`. Fix the glob.
- Do not narrow the scope to clear a finding. Report the finding, and let a person decide what is out of scope.

## `lock` and `gate contract-lock`

A contract lock stops a pull request from disabling CI gates. `proofseam lock` writes `.github/contract-lock.json` for every workflow, or for the ones named; `--script NAME` also locks a `package.json` script.

- `lock --check` verifies the lock and observes script entries itself. In CI, add `--base-manifest PATH` with the lock from the merge base; without it, a pull request can rewrite its own lock.
- `lock --update` adds workflows, scripts, and missing pins. It changes an existing workflow or script entry only with `--replace ID`, never another invariant with the same id, and needs `--observed` when the lock has invariants other than scripts. Treat a needed `--replace` as a boundary change: stop and ask.
- Locks from `1.1.0` and earlier have no pins. The gate now refuses their `if:`, `continue-on-error`, local actions, manual-only triggers, and neutralized commands. Run `lock --update` to pin what is intended; `continue-on-error` also needs `--allow-continue-on-error`. If that workflow has conditions, the pull request that adds its first pins cannot pass `--base-manifest` with the old lock, so a repository owner has to admit it.
- Without pins, the gate reads each locked `run:` command conservatively instead of running it. `runIncludes` must start an executed command and end at a word end, such as `vp exec toolchain guard`. Only a leading path, control keywords, assignments, and the plain wrappers listed in `SECURITY.md` (such as `sudo` or `timeout 5`) may come before it, so text after `npx`, `echo`, or `set --` does not count. The exception is text that starts with `-`: it must be whole argument words of some external command, not a redirection target, and the gate does not check which command that is. It can refuse a working script, and it misses a redefined command, a called function or sourced file that exits, a changed `PATH`, and a runtime condition that never holds. Only a pin fixes the exact command.
- `gate contract-lock` needs `--observed` for every invariant, including script entries, and requires each `sourcePath` to exist under `--cwd`.

## `gate seam-manifest`

A seam manifest lists each seam's guarantees, entrypoints, negative controls, and Rust/TypeScript parity streams. `proofseam gate seam-manifest INPUT --cwd DIR` refuses anything the base revision had and the head lost, controls that are not wired or not killed, and vectors that differ or fall below their floor.

- Set `anchor` to the manifest from the merge base. Use `bootstrap` only when none exists yet. In CI, pass that manifest as `--base-manifest PATH`; without it, a pull request can choose its own anchor.
- The gate runs nothing. Run the proofs, tests, and mutants first, then supply their outcomes and logs with the `manifestDigest` and `sourcesDigest` that the verdict prints.
- Pin `statementHash` on theorems and `invariantDigest` on invariants. Without a pin, only the name is compared.
- Test logs report with `proofseam-control ID killed` and `proofseam-parity STREAM N vectors M mismatches`.
- A renamed or changed item needs a `replacements` entry with a reason. Treat one as a boundary change: stop and ask.
- `--manifest PATH` is another spelling of `INPUT`: it names the whole request, not a bare manifest.

## `gate planted-fault`

`proofseam gate planted-fault INPUT --json` refuses a `specs.json` change that removes, collapses, or weakens a planted fault, even when every remaining fault is still killed. It compares manifests and runs no mutant.

```json
{
  "schemaVersion": "fault-strength-diff/1",
  "baseSpecs": {
    "mbt": {
      "src/pool.mbt.test.ts": {
        "breaks": [
          { "file": "src/pool.ts", "find": "n <= cap", "replace": "n < cap" }
        ]
      }
    }
  },
  "headSpecs": {
    "mbt": {
      "src/pool.mbt.test.ts": {
        "breaks": [
          { "file": "src/pool.ts", "find": "n <= cap", "replace": "n < cap" }
        ]
      }
    }
  }
}
```

- Take `baseSpecs` from the merge base, never from the head: `git show "$BASE:specs.json"`.
- `waivers` admits one exact change each and needs a reason, a named signer, and a matching `faultPinDigest`. Treat a needed waiver as a boundary change: stop and ask.

## `check` configuration

`proofseam.json` selects what `check` runs. List Lake projects outside `lean/`, and ask for full crate realization, explicitly:

```json
{
  "version": 1,
  "mode": "gate",
  "verifier": { "leanRoots": ["formal/lean"], "checkEmitters": true },
  "realize": {
    "check": "verify",
    "crates": [
      {
        "path": "rust/seam",
        "workspace": "rust",
        "request": "formal/seam.request.json"
      }
    ]
  }
}
```

- `verifier.leanRoots` defaults to `["lean"]`. A listed project without `lakefile.toml` fails, and so does one with a library name or root that is not a plain dotted module name such as `My.Module`.
- `verifier.antiTheater` lists bindings to mint and validate on every run. Each needs `moduleName`, `target`, `theorem`, `entry`, `seed`, and `artifactPath`, a committed file that `entry seed` must reproduce exactly. `verify MODULE --anti-theater BINDING.json` mints one such binding.
- `gates`, `contractLocks`, and `traceChecks` declare `boundary` and `seam-manifest` gates, `lock --check` manifests (with optional `baseManifest` and `observed`), `trace-diff` runs, and `trace-audit` manifests directly in `proofseam.json`. Every path must stay inside the repo root with no traversal, backslashes, control characters, or symlinks. `proofseam check` runs each declared check in isolation and fails closed if any input is missing, escapes the repo, times out, or refuses. `--audit-timeout-ms` propagates to `traceChecks`.
- `proofseam realize` decodes the same `proofseam.json` schema and accepts all three blocks without error.
- `witness.mathPaths` also runs the Zero-Magic-Constant gate, as `analyze` does.
- `realize.check` defaults to `audit`. `verify` runs the audit and then `realize verify` for each crate. `request` is required, and its `crateManifest.crateRoot`, taken relative to `workspace` (default `.`), must be `path`.
- From an npm install, the first Assay run builds pinned libraries. It needs `git`, network access, and the pinned Lean toolchain.

## Polyglot repository

One `proofseam.json` for a repository with a Lean 4 specification, a `#![no_std]` Rust core built for `wasm32`, and an Effect 4 TypeScript host:

```json
{
  "version": 1,
  "mode": "gate",
  "witness": {
    "baseline": "proofseam-baseline.json",
    "include": ["src/**"],
    "mathPaths": ["src/math/**"]
  },
  "realize": {
    "check": "verify",
    "crates": [
      {
        "path": "rust/seam",
        "workspace": "rust",
        "request": "formal/seam.request.json",
        "trimWorkspace": true,
        "allowedCrateTypes": ["cdylib"]
      }
    ]
  },
  "verifier": { "leanRoots": ["formal/lean"], "checkEmitters": true },
  "gates": [
    { "kind": "boundary", "input": ".proofseam/boundary.json" },
    {
      "kind": "seam-manifest",
      "manifest": ".proofseam/seams.json",
      "baseManifest": ".proofseam/base-seams.json"
    }
  ],
  "contractLocks": [
    {
      "manifest": ".github/contract-lock.json",
      "baseManifest": ".proofseam/base-lock.json"
    }
  ],
  "traceChecks": {
    "diffs": [
      {
        "seam": "pool",
        "refCmd": "node tools/ts-trace.ts",
        "portCmd": "node tools/wasm-trace.ts",
        "refEntry": "src/pool.ts",
        "portEntry": "rust/seam/src/lib.rs",
        "outReceipt": ".proofseam/pool.json"
      }
    ],
    "audits": [
      {
        "manifest": "formal/trace-seams.json",
        "receipts": [".proofseam/pool.json"]
      }
    ]
  }
}
```

`check` runs the configured tiers, `gates`, `contractLocks`, `traceChecks` (`diffs` before `audits`, each isolated), and `formal` when `specs.json` exists. Diff gates that compare against merge-base `specs.json` snapshots stay separate CI steps:

```sh
proofseam check --json
proofseam gate planted-fault .proofseam/planted-fault.json --json
proofseam gate coverage-drop .proofseam/coverage.json --json
```

Every command exits `0` only on success, so CI needs no wrapper. Test for nonzero, not for `1`: a refusal is `2` everywhere except `trace-diff` and `trace-audit`.

Tests import the seam laws and the closed WASM ABI check from `@proofseam/cli/contract`. The import runs nothing and needs no other Proofseam package:

```ts
import { readFileSync } from "node:fs";

import {
  checkWasmAbi,
  formatWasmAbiFindings,
  WASM_ABI_SCHEMA_VERSION,
} from "@proofseam/cli/contract";

const i32 = { _tag: "func", params: ["i32"], results: ["i32"] } as const;
const verdict = checkWasmAbi({
  bytes: readFileSync("rust/target/wasm32-unknown-unknown/release/seam.wasm"),
  abi: {
    schemaVersion: WASM_ABI_SCHEMA_VERSION,
    imports: [],
    exports: [
      { name: "memory", type: { _tag: "memory" } },
      { name: "step", type: i32 },
    ],
  },
});
if (!verdict.accepted) throw new Error(formatWasmAbiFindings(verdict));
```

## `verify` against a base

Run the first two commands on the base revision and the third on the head, with the same project, dependency, and policy flags, including `--forbid-decl`:

```sh
proofseam verify MODULE --json > receipt.json
proofseam verify MODULE --show --json > statements.json
proofseam verify MODULE --base-receipt receipt.json --base-statements statements.json
```

- Without `--base-statements`, any source change is refused. If the base receipt claims no theorem, any changed spec hash is refused even with `--base-statements`, and a person must approve a new base receipt. `--show` refuses a module when neither it nor its imports have a public theorem. The statements must come from the same module, because they also cover the theorems it imports.
- `statement-altered` or `closure-altered` on an axiom means its type, or a definition behind it, changed or was never recorded. If the base statements have no `expectedAxioms`, regenerate them from the base revision, never from the head.
- `budget-raised`, `policy-weakened`, `dependency-altered`, `premise-altered`, and `forbid-dropped` mean the head trusts or assumes more than the base. Report them. Never regenerate the base files to clear them.
- `--show` accepts `--lean-dep` and `--lean-meta-dep` roots only with a digest.
- `--lean-dep` refuses a prebuilt library that defines tactics or notation, ships `.ir` or other companion files, or imports `Lean` or a `--lean-meta-dep` root, even through another library. `--lean-meta-dep ROOT=sha256:HEX` admits one, but it raises trust: the library's code runs while the project is elaborated, although never in the audit, and the kernel still checks every proof. Never switch to it just to clear a refusal; ask the owner first. Report the `meta-deps=` entry in the claim evidence, or `reusedOleans.metaRoots` when the receipt claims no theorem, and read statements from `--show`, because library notation can change what the source means.
- `--forbid-decl NAME` refuses the run if any audited theorem depends on `NAME`. Use it for unproved helpers, axioms, and lowering seams. Naming a structure field also forbids the structure. A name that is not in the closure is refused, so fix the name instead of dropping the flag.
- Each claim's `premises` lists what the theorem still assumes. A `proven` theorem holds only under those premises, so report them with it.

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
