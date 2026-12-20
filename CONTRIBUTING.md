# Contributing

## Architecture boundaries

Proofseam enforces a strict lower-triangular package dependency graph (`tests/axiom1.test.ts`):

- `@proofseam/contract` has zero internal workspace dependencies.
- `@proofseam/verifier`, `@proofseam/realize`, and `@proofseam/witness` depend only on `@proofseam/contract`.
- `@proofseam/cli` composes the four packages above.
- `lean/` and `rust/` are standalone toolchain surfaces.

Do not add reverse or cross-sibling workspace edges. Keep target-project assumptions and local machine paths out of the repository.

## Code hygiene

- Keep authored source files comment-free across every language.
- Keep exact runtime, package, and toolchain versions in their manifests (`package.json`, `.node-version`, `rust-toolchain.toml`, `rust/Cargo.toml`, `lean/lean-toolchain`, `lean/lakefile.toml`) instead of copying version lists into prose.

## Local verification

Install dependencies with `vp install`, then run the checks defined in `toolchain.manifest.json`:

```sh
vp exec toolchain lint
vp exec toolchain guard
vp exec toolchain verify
```

Or run the full local suite with `vp exec toolchain ready`.

## Pull requests

Keep pull requests focused on one change. GitHub Actions runs the `ready` workflow automatically on pull requests against `main`. Do not weaken guards, kernel replay, or anti-gaming checks to make a test pass.
