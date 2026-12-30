# Bug Replay

`packages/ops/src/bug-replay.ts` replays known historical bugs and soundness fixtures through the shared `kcheck-bench.ts` mutation and restoration harness (`WontCompile`, `WontLint`, `WontHold`).

## Public regression corpus

`packages/ops/src/bug-replay.manifest.json` is a public `dev`/`eval` regression corpus (25 entries with a deterministic 80/20 partition keyed by `evalSeed` and `evalFraction`).

Because this repository is public, the `eval` split is **not** a sealed holdout and does **not** measure overfitting. It exists only to track regressions across the committed corpus. A real holdout still has to be created and maintained privately outside this repository.

### Common commands

```sh
bun run packages/ops/src/bug-replay.ts summary
bun run packages/ops/src/bug-replay.ts verify --split all
bun run packages/ops/src/bug-replay.ts replay --split eval --check-cmd <cmd>
bun run packages/ops/src/bug-replay.ts export-manifest --split dev --out /tmp/dev-mutations.json
```

Allowed `--split` values are `dev`, `eval`, and `all`. Legacy `"sealed-holdout"` values are refused in both manifests and `--split`.

## Private holdout hook

To evaluate against a private holdout kept outside the repository, pass `--holdout-manifest <path>` (and optionally `--holdout-sha256 <64-hex>`) to `verify` or `replay`:

```sh
bun run packages/ops/src/bug-replay.ts verify \
  --holdout-manifest /path/outside/repo/private-holdout.json \
  --holdout-sha256 <64-lowercase-hex-sha256>

bun run packages/ops/src/bug-replay.ts replay \
  --holdout-manifest /path/outside/repo/private-holdout.json \
  --holdout-sha256 <64-lowercase-hex-sha256> \
  --check-cmd <cmd>
```

### Private holdout schema

A private holdout manifest uses the same strict entry schema as the public corpus, without `evalSeed`, `evalFraction`, or `split`:

```json
{
  "version": 1,
  "mutations": [
    {
      "id": "private-case-1",
      "sourceRef": "internal-ref",
      "provenance": "soundness-fixture",
      "subsystem": "core",
      "ladder": "WontHold",
      "oracle": "check command",
      "knownBadSoundness": true,
      "file": "path/relative/to/source-root.rs",
      "find": "unique snippet",
      "replace": "mutated snippet",
      "expectedOutcome": "killed"
    }
  ]
}
```

### Fail-closed guarantees

The runner reads the private holdout file once without following symlinks, checks the optional SHA-256 pin against the exact bytes parsed, and refuses:

- missing, unreadable, non-regular, symlinked, or oversized files (`> 1 MiB`)
- paths inside the repository or inside `--source-root`
- malformed UTF-8, malformed JSON, duplicate keys, unknown keys, or an empty `mutations` array
- duplicate mutation IDs, unsafe relative file paths, no-op replacements, blank oracles, or `knownBadSoundness: true` with `expectedOutcome !== "killed"`
- malformed or mismatched `--holdout-sha256`, or `--holdout-sha256` without `--holdout-manifest`
- any ID or `(file, find, replace)` mutation that overlaps the public regression corpus
- `--split` or `--holdout-details` used incompatibly with `--holdout-manifest`

### Output redaction and operator responsibility

By default, normal output, JSON receipts, and errors for private holdout runs report only aggregate outcome totals and the manifest SHA-256 digest. They do not emit holdout IDs, file names, `find`/`replace` text, source references, or oracles. Pass `--holdout-details` only when running privately and intending to inspect per-entry diagnostics.

Operators must keep the private holdout manifest file, its pinned digest context if sensitive, and any `--holdout-details` logs private. Do not commit them or paste them into public pull requests, issues, or CI logs.
