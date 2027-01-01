# Verification, Mint, and Kernel Trust Boundaries

Companion reference to [SECURITY.md](../../../../SECURITY.md).

## Formula Gate Boundary

`proofseam gate zero-magic-constant` and `proofseam analyze` with `--math-path` or `witness.mathPaths` look for hardcoded economic and risk constants in the TypeScript, JavaScript, and Rust files that the math globs select. `proofseam check` runs this gate in its witness tier when `witness.mathPaths` is configured. `proofseam witness analyze` never runs it.

The gate reads the syntax of one file at a time. It checks where an imported value or constant comes from, by module path. It does not open the imported module.

For JavaScript, TypeScript and Rust, `auditSyntax` checks that the formula analyzer accounted for numeric values outside inert subtrees. Unhandled syntax or an unaccounted numeric value produces `unparseable-source`, which `analyze` reports as an analyzer refusal.

**Refused:**

- An imported value read in a math file, under any local name, unless its module is listed in `governedConfigModules` or is a built-in Solana library. This covers renamed imports, inline `require(...)` and `import(...)`, qualified Rust paths such as `crate::fees::RATE`, and imported enum variants and function references used as values. Renames, inline-module re-exports under any casing, and `createRequire` loaders in the same file are followed.
- A Rust value that only a glob import could supply, unless every glob that could supply it is trusted. A trusted glob vouches for unqualified names. For a path such as `Rent::get` it vouches only when that path is called and `liveStateCalls` lists it with its type. Reading the same path as a value is refused.
- A Rust name whose lookup, or whose search for modules reachable through globs, passes 32 hops or 20,000 steps, such as a long alias chain, a cycle of re-exports, or thousands of glob imports. Every scope, glob, member, trusted-module prefix, and pairing of a glob with a module that could supply its first segment counts as a step. The lookup stops there, and no other candidate can answer for the name. In the search for reachable modules, each path segment, alias, and glob followed is a hop, and hops add up across chained globs, so eleven modules that each re-export the next through `pub use super::m::*` are too many. After 2,000,000 steps in one file, every further lookup in that file is refused, including names that resolved earlier and variables declared outside the current block.
- A Rust variable or parameter used inside a block that imports an item of the same name, unless that import is trusted. Inside a block with an untrusted glob import, this applies to every variable declared outside the block, also in macro arguments, because the glob could supply its name.
- A path in an expression, such as `anchor_lang::X`, whose first segment an inline-module glob supplies from an untrusted module, or an untrusted glob could supply. A `use` path is refused when an enclosing scope, or an inline module that the scope reaches through glob imports, binds that first segment to something other than a trusted module. A `crate::` glob counts as reaching every inline module of the file that the end of its path could name. A binding in any other module does not override the path, but a binding of that name anywhere in the file starts the search for modules reachable through globs, and the path is refused if that search runs out of hops or steps. An untrusted glob alone does not refuse a `use` path, because Rust rejects a `use` path that a glob makes ambiguous.
- A name that only a trusted glob supplies in a module that also has item macros other than `declare_id!`, `entrypoint!`, and `security_txt!`, because such a macro could define it. Those three are exempt only when the path or import that names the macro is not redefined in the file and does not lead to an untrusted module.
- A computed property that is not a constant string, read or destructured from `node:module`, from any property reached through it, from a loader obtained from it, or from a module whose name is not a constant string. A rest element over these is refused too, in object and array patterns. Values loaded with `Module._load` are treated like `require`.
- A symlink cycle under a directory that a math glob can reach, whatever file type the glob names. `analyze` exits `1`.
- An imported Rust name passed as a generic argument, because a single file does not show whether it is a type or a constant. Arguments of `Box`, `Option`, `Result`, `Vec`, the built-in Solana library types, and items declared in the same file without const parameters are taken as types.
- A file that does not parse, has an unsupported type, or needs a parser that is unavailable. `analyze` reports it as `PROOFSEAM_ANALYZER_REFUSAL` and exits `2`, also with `--preview`. A baseline can neither contain nor accept this code.

**Not verified:**

- The body of an imported function, class, or macro. A call to an imported helper is allowed, so a constant that the helper returns or applies is not reported. Put the helper's own file under the math globs to check it.
- Re-export chains. A governed module that re-exports a constant from elsewhere is trusted for that constant.
- That a module listed in `governedConfigModules`, or a call listed in `liveStateCalls`, really supplies governed or live values. Both lists are trusted as written, so review a change to them like a change to the baseline.
- Prelude names such as `None` and `Some` in a Rust file with an untrusted glob import. They are taken as the prelude's own unless an enclosing scope imports, re-exports, or declares that name explicitly, other than from the standard library.
- Rust macros that declare or import names. A capitalized or qualified name that the file does not visibly declare is refused, but a lowercase one is taken as a local value.
- Function parameters. The caller chooses their values, and only a Rust parameter with a type from a trusted module may scale a power of ten.

## Premise and Forbidden-Declaration Boundary

**Premises.** Each theorem claim lists the premises that the theorem still assumes. Each entry is one binder of the statement, with its name, its type as Lean prints it, and a digest of its place in the statement, its exact type, and every binder before it. Two premises are never merged, even when they print the same. The claim evidence records `premises=N(sha256:...)`, and a receipt whose list and evidence disagree is invalid.

- The driver unfolds definitions in the statement, so a premise hidden behind a definition is listed. It follows every side of a `∧` conclusion.
- A premise is a proposition, or a value of a type the driver cannot show to be inhabited, such as a structure with proof fields or `[Inhabited α]`. This is the rule the vacuity gate uses. For `¬ (A ∧ B)`, `A` and `B` are both listed, because refuting one assumes the other. For `¬ A`, `A` is what the theorem refutes and is not listed.
- The list covers what the statement assumes, whether or not the proof uses it. It does not look inside `∨`, `↔`, or `∃` conclusions, or inside the fields of a structure.
- The printed type can hide implicit arguments. Only the digest is compared.

**Forbidden declarations.** `--forbid-decl NAME` (`forbiddenDecls`) refuses the run if any theorem that the receipt claims depends on `NAME`.

- The driver follows kernel terms: types, definition values, proofs, and whole inductive blocks, through private lemmas, imported modules, and the toolchain library. Naming a constructor therefore also covers its type. A private declaration can be named as written in the source.
- A name that matches nothing in the closure is refused, because it could be a typo. The verifier also requires the driver to answer for every name and for exactly the theorems in the receipt.
- Naming a structure field also forbids its structure, because a proof can take the field out by pattern matching without naming it. A structure with proof fields that is in the closure is therefore always refused: Lean declares each such field as a public theorem about the structure.
- A forbidden theorem is not counted as depending on itself.
- The names are part of the spec hash, and the receipt records them in `forbiddenDecls`, even when the module has no theorems. `--show` accepts the flag only to reproduce that spec hash; it does not run the check.
- The check covers logical dependencies only. It does not see a lemma that `simp` or `rfl` used without leaving it in the proof term, or code reached only at run time.

## Lean Source Policy Boundary

- **Options:** `set_option` is accepted as a command, term, or tactic only for `autoImplicit false`, `relaxedAutoImplicit false`, `true` or `false` values of `linter.*`, `pp.*`, and `format.*`, and the resource bounds `maxHeartbeats` from `1` to `1000000` and `maxRecDepth` from `1` to `10000`. A bound must be a plain decimal without a leading zero, so `0`, which Lean reads as unlimited for `maxHeartbeats`, is refused along with negative, hexadecimal, and underscored numbers. Every other numeric value, string values, escaped names, and every other option are refused, including `debug.*`, `compiler.*`, `warn.*`, `trace.*`, `synthInstance.*`, and `sorryAsError`. The source scanner and the Lean driver take both lists and both bounds from `packages/core/src/verifier/lean-driver.ts`. A raised bound lets elaboration run longer; it does not relax the kernel, `leanchecker`, or the process timeout and memory cap. The Lean driver decides on parsed syntax, so comments and line breaks do not matter.
- **Hygiene names:** driver rows may contain `_@` only as a whole name component followed by a numbered `_hyg` scope. The driver refuses names whose components contain delimiters, quotation guillemets, whitespace, or control characters, because Lean prints names that end in a macro scope unescaped. Names supplied by the caller cannot use `_@`.
- **`Classical.choice`:** a definition may depend on it only if Lean recorded no compiled code for it, and it is either marked `noncomputable` or is itself a type or proposition. A definition whose type hides a proposition behind an alias needs an explicit `noncomputable`. Such a definition is refused as an Assay target, so `--check-emitters` refuses a module whose discovered targets include one.
- **Empty runs:** `proofseam verify` exits `2` when the closure has no authored theorem, not counting those Lean generates, unless `--allow-empty` is given. Theorems in imported modules count. `proofseam check` exits `2` when no tier ran; its verifier tier does not itself require a theorem.

## Anti-Theater Mint Boundary

`mintAntiTheaterReceipt` accepts names, a pinned spec hash, and paths. It takes no evidence, process spawner, library or executable path, or signing key from its caller.

**Checked, failing closed:**

- The pinned theorem names the target definition in its statement, is universal, and has no premises or a proved non-vacuity witness.
- A public entry in the audited module reaches the target through elaborated references. The entry cannot be the target, and self-references do not count.
- Running the entry with its seed in the sandbox reproduces the committed artifact exactly. That artifact is the only live sink.
- Every Assay mutant that compiles must be killed. Mutants that Assay reports as equivalent count as not killed, because that result comes from sampling.
- The theorem depends only on standard axioms. The mint accepts no sign-offs or differential witnesses.
- `leanchecker` runs again on every module, whose `.olean` digests must be the same before and after.
- The audit and the Assay run read the sources separately and must agree with the pinned spec hash.
- Assay and Plausible come only from the verifier's own build of the revisions pinned in `lean/lake-manifest.json`, never from the project or any caller option. A source checkout uses its own `lean/` build. An npm install uses the build described in [Assay Libraries From npm](#assay-libraries-from-npm). The verifier reads each `.olean` and `.ir` file once, without following a link at the file, at the Lean project directory, or at any directory below it, and compares each library's digest with the pin for the host platform in `packages/core/src/verifier/assay-libs.ts`. Pins exist for `linux-x64` and `darwin-arm64` only, selected by the exact Node.js platform and architecture. Any other platform is refused before a file is read, even if its bytes would match. A changed, missing, or added file is refused. The sandbox mounts a private copy of the bytes that were hashed.
- A project module whose root is `Assay` or `Plausible`, in any letter case, is refused, because project modules come first on `LEAN_PATH`.

- `proofseam verify MODULE --anti-theater BINDING` and `verifier.antiTheater` in `proofseam check` call the same mint. They audit the module first, pin the mint to that spec hash, and then apply the same check as dogfood: the seal, the binding, the kernel receipt's spec hash and `policyDigest`, and the committed artifact. The mint fixes its own policy, so any flag that would change it is a usage error. Checked by `cli-modes.mbt.test.ts` and `policy-mint-integration.mbt.test.ts`.

**Not established:**

- The seal uses a random key held by one verifier process. It shows that this process minted the receipt, so another process cannot check it and must mint its own.
- Code already running inside the verifier process, the host, and the installed Lean toolchain are trusted.
- The library pins record builds of the revisions in `lean/lake-manifest.json` with the pinned toolchain, observed to be identical across builds on Linux x86-64 and on macOS arm64. The two platforms currently pin the same digests, so a match does not show which platform produced the bytes. The pins show that the bytes are those builds, not that Assay or Plausible is correct. An upgrade that produces different bytes is refused until the pins are updated. Checked by `assay-libs.mbt.test.ts`.
- The private library copies are ordinary files owned by the verifier's user. Another process of that user could change one after it is hashed.
- A call edge is a reference in an elaborated definition. A reference whose result is discarded still counts as an edge.
- The mint does not check who consumes the committed artifact.
- `acceptAntiTheaterReceipt` and `proofseam gate` check the content of a receipt, not whether a verifier minted it.
- Dogfood mints receipts only for the definitions listed in `packages/cli/src/mint-binding.ts`. Its other modules have kernel receipts only.

## Assay Libraries From npm

The npm package ships `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` from `lean/`, not compiled libraries. The first Assay run copies them into a private directory, runs `lake build --wfail Assay` there, and moves the result to `proofseam/assay/` under `XDG_CACHE_HOME` (default `~/.cache`).

**Checked, failing closed:**

- Every run, cached or not, compares the library bytes with the digests pinned in `packages/core/src/verifier/assay-libs.ts` and uses exactly the bytes it hashed. A symlink at the `proofseam` or `assay` cache directory, at the cache entry, or at any directory inside it is refused, even when it leads to matching bytes. A cache entry with otherwise damaged files, including a file replaced by a link, is rebuilt. A build with different bytes is refused and never cached.
- An unpinned platform or a missing packaged file is refused before anything is built.
- The installed package never looks in the project's `lean/` for these libraries.
- The build gets a fixed list of environment variables. `LEAN_PATH`, `LAKE_*`, and `GIT_*` are not among them.

Checked by `assay-provision.mbt.test.ts`.

**Not established:**

- `XDG_CACHE_HOME` itself, or `~/.cache`, may be a symlink. Links are checked before the files are read, so a directory swapped in between is not detected; the digests still authenticate the bytes used.
- The first run needs `git`, the pinned Lean toolchain, and network access to GitHub. Without them it is refused.
- The build runs the `lake` configuration of the pinned revisions outside the sandbox, as the user. The digests are checked after it finishes, so they authenticate its output, not what it did while running.
- The user's own Git configuration still applies, because `HOME` is passed through. A redirected clone can stop the build or produce refused bytes.

## Realize Pin and Vector Boundary

**Checked, failing closed:**

- `charon version` must report a full 40-character lowercase hex commit, with or without a supplied pin; a build that reports a shortened commit is refused. A supplied Charon pin must have the same form and equal that commit exactly. Uppercase and shortened pins are refused. A provenance record carries a digest only when it has no issues, so an invalid or shortened commit is never hashed into one. A `Verified` outcome decodes only with an issue-free provenance record and its digest, and with a vector count and `vectorsDigest` that match its `vectorPolicy`. A supplied Aeneas version must match exactly. Malformed pins are refused before any tool runs.
- `realize verify` reads pins from `--expected-charon-commit`, `--expected-aeneas-version`, and `realize.toolchainPins` in `proofseam.json`. A flag that disagrees with the config is a usage error.
- An empty vector list is refused unless the request sets `vectorPolicy: "none"`, which in turn refuses any vector. Duplicate `caseId` values are refused.
- The outcome reports `vectorPolicy` and a `vectorsDigest` over each vector's case, function, arguments, and expected value. The crate spec hash covers the vectors, and also the policy when it is `none` or `kernel`.
- Under `vectorPolicy: "kernel"`, each expected value is also stated as a Lean theorem that the spec function returns it, proved by `rfl`, and replayed with `leanchecker`. The audit checks the number of non-internal theorems, verifies each expected vector theorem and checks its axiom dependencies against the allowed set. The kernel checks each stored proof against the restated vector. The audit prints a marker carrying a per-run nonce after each check. The compiled `.olean` must have the same SHA-256 before and after the replay and audit. A clean exit without the complete marker list is refused, as is a value the kernel cannot confirm by computation.
- The crate equivalence audit requires a complete, ordered Lean report and rejects warnings, malformed or duplicate axiom names, forbidden axioms and axioms outside the allowed set.
- A `leanchecker` replay, for any module, passes only if the process exits cleanly within its bound and its own output names that module exactly once.

**Not established:**

- `leanchecker` prints a module name when it starts to report on it, not after it finishes, so completion rests on that line together with the exit status of the installed binary. A file changed and restored between the two hashes is not detected.
- Without a supplied pin, the observed Charon commit and Aeneas version are recorded but not compared with anything.
- Tool versions are what each binary reports about itself. The binaries are not hashed.
- The Lean commit pin available to library callers is still matched by prefix against a commit shortened to 12 characters.
- Under the default policy, expected values come from the caller. Native execution shows that Rust agrees with them, not that the spec does.
- One vector satisfies the policy. Functions without a vector are not reported.
- A pin or vector refusal is a `Rejected` outcome. It exits `2` only with `--gate` or `"mode": "gate"`; an advisory `realize verify` run still exits `0`.

Checked by `toolchain-pins.mbt.test.ts` and `vector-policy.mbt.test.ts`; `rust-realize-vectors.mbt.test.ts` runs the full path in the scheduled workflow that provisions Charon and Aeneas, and elsewhere expects a toolchain refusal.

## Self-Check Boundary

The contract lock and Lean statement baseline use the merge base of `HEAD` and `origin/main`. If that is `HEAD`, they use the merge base with the supplied `BASE`, falling back to `HEAD^` when `BASE` is absent or the result is still `HEAD`. The static job supplies no `BASE`, so on a multi-commit push this can differ from the pre-push tip. The specs guard also uses event refs. If all its merge bases are `HEAD`, it checks the first parent when available. An unreadable comparison commit or listed file fails the check.

Git comparisons require full history. If a comparison commit lacks the contract lock, the Lean statement baseline, or `specs.json` and fetched `origin/main` contains that file, the check fails and asks you to update from main. If neither tree contains it, that commit contributes no baseline for that file. The working copy and any other applicable comparison commits are still checked.

**Checked against the merge base, failing closed:**

- A theorem recorded there cannot be altered or dropped, even if the pull request also regenerates `lean/statement-baseline.json`. New theorems, new proofs, and moves between modules are allowed.
- Nothing locked there can be loosened or removed, even if the pull request also regenerates `.github/contract-lock.json`. New checks, scripts, and tasks are allowed. The lock requires the listed jobs, checks their observed properties and preserves the sequence of step labels within each job. Selected gate steps have separate checks of their definitions. `vp run contract:lock --write` also refuses to change an existing entry unless it is named with `--replace`, including `--replace governance:PATH` for a locked governance file. Writing a digest does not approve it. An owner-approved replacement requires the exact base and head manifest digests in `APPROVED_RELOCK`.
- `specs.json` keeps every break of every suite at the merge base, in order, so a moved or renamed suite counts as deleted. `packages/ops/src/specs-anchors.ts` pins one owner-approved exception: ten breaks of transition code that was removed, at fixed positions in two suites. They may be absent only if the digest of that suite at the merge base, from its first break through the last retired one, matches the pin. Every other break is still compared. The pins have no effect once the ten breaks are gone from the merge base. Changing a pin is a change to this trust boundary and needs review. `killedBy` and `covers` are not compared, and the digest leaves out `killedBy`. Checked by `specs-anchors.mbt.test.ts`.

**Other repository checks:**

- `lean:check` rejects Lake build warnings and compares the hash of `pbt` with Lake’s recorded link output before running it.
- `protocols.mbt.test.ts` replays bounded Spock traces for lock approval, crash recovery and trajectory narrowing and sealing.

**Consequences:**

- An intentional change to a recorded statement, to a definition that it uses, or to a locked command is refused as well. A repository owner has to admit it outside these gates.
- Every change to a Lean source needs `vp run statements:update`, because the baseline must record the exact sources and toolchain. A theorem's digest leaves out the toolchain and the axioms, so a toolchain update passes if the elaborated statements and definitions stay the same. The receipts still limit the axioms.
- Two pull requests that change related Lean modules can merge cleanly and leave a stale baseline on `main`, which then fails until it is regenerated.

**Not established:**

- A pull request runs its own copy of the workflow, the scripts, and the gates. One that edits the gates themselves is caught only by review.
- The lock covers `ready.yml`, the `lint` and `guard` checks in `toolchain.manifest.json`, and the package scripts and `vite.config.ts` tasks listed in the lock. It fixes the order of step labels in each listed job and the definitions of selected gate steps. It does not cover the rest of `vite.config.ts`, or the code that a locked command runs.
- The fixture pin records the `.olean` bytes built by the pinned toolchain on Linux x86-64. A platform or toolchain that produces different bytes is refused until the pin is updated.

## Kernel Stream Boundary

The Rust CLI reads Lean declarations as NDJSON. In checking mode the core evaluates terms in environments and uses conversion to check definitional equality. A successful `--parse-only` run establishes no kernel verdict.

Name, universe level and expression IDs share a default export limit of **200,000,000**. The internal node limit defaults to **67,108,864**. A positive `--max-nodes N` sets both limits to N, with the expression export table capped at `2^31 - 1` entries. Kernel step checks apply in checking mode. Both modes charge decimal literal parsing to a separate step budget.

The checker interns the built-in names from `nbe/words.rs` before checking declarations. The name table adds their byte length to its payload allowance. Interning them consumes no external IDs. Input names still count against the export limit. Interning a name grants no axiom permission.

The CLI tests exercise valid and forged declarations. The JSON tests compare the pooled reader with a handwritten reference reader on generated records.

When comparing Lean statements, the TypeScript verifier includes the declarations behind reachable natural number, string and byte array literals. Within each export header, the exporter and format versions must match. The verifier uses format-specific fingerprints for `Eq`, `Iff` and `Nonempty`.

## WHNF Vector Boundary

`lean/proofseam/kcheck/whnfconformance.lean` evaluates the `whnf.lean` model on a fixed list of terms and emits one row per case. `vectors_sound` and `redexVectors_sound` prove that every reduced row holds a term convertible to the input and in weak head normal form under the model.

**Checked, failing closed:**

- `lean:check` regenerates the rows from Lean and requires them to equal `rust/proofseam-kcheck/vectors/whnf-boundary.ndjson` exactly.
- The Rust replay in `whnf_boundary.rs` checks each committed row with the corresponding legacy reducer, definitional equality, hint or exhaustion check. It additionally submits selected cases directly to the NbE checker, without invoking the CLI. Rows cover beta, nested head redexes, zeta, delta, `mdata`, and stuck terms. `kcheck-whnf-mutants.mbt.test.ts` confirms that selected reducer faults make the replay fail.

**Not established:**

- Agreement outside the listed rows. No theorem relates the Rust code to `whnf.lean`.
- Anything the model omits: literals, `Nat` operations, projections, recursors, quotients, universe parameters on constants, and local definitions.
- The model's reducibility threshold as a Rust feature. The replay declares each binding at or below the threshold as opaque.
- Equal step counts. Lean fuel and Rust steps are different measures; the exhaustion rows show only that both stop when their own limit is too small.
- Live comparison in `rust:test`, which skips the Lean run when `lake` is not installed. A pull request that changes only the committed row file also triggers `lean:check` in CI.

## Measured TCB LOC

Measured at `main` (`cd7c445`). Counts show `wc -l` total lines and non-blank code lines; Rust crate rows also show pre-`#[cfg(test)]` production lines. Exact dependency and toolchain versions live only in their authority manifests (`package.json`, `.node-version`, `rust-toolchain.toml`, `rust/Cargo.toml`, `lean/lean-toolchain`, `lean/lakefile.toml`).

The de Bruijn TCB budget bounds only the driver-measured LOC of rebuilt sources stored in `receipt.tcbLoc`. It is `2,200` LOC unless `--max-tcb-loc` (`maxTcbLoc`) sets another positive integer, which the receipt records as `deBruijnBudgetLoc`. The independent-kernel quorum keeps its fixed `2,200` LOC ceiling. External checker implementations are assumed rather than measured: their optional `nominalLoc` metadata is caller-attested nominal policy input recorded in claim evidence, never added to `receipt.tcbLoc`, and never enforced against the de Bruijn budget.

| Component | Files | Total lines (`wc -l`) | Non-blank lines | What currently catches bugs | Shrink plan |
| --- | --- | --- | --- | --- | --- |
| `packages/core/src/contract` | 9 | 2,713 | 2,689 | Strict `effect/Schema` codecs, digest/seal invariants, `contract` tests, semguard layer isolation | Keep pure schema/digest surface minimal; move report formatting helpers out of contract modules |
| `packages/core/src/verifier` (driver) | 1 | 1,489 | 1,448 | Lean driver checks, `independent-kernel` MBT, sandbox path/env isolation | Keep driver request/process plumbing minimal |
| `packages/core/src/verifier` (audit, vacuity & axioms) | 4 | 3,640 | 3,511 | `lean/proofseam/vacuitygate.lean`, `lean/proofseam/specaudit.lean`, `lean:check` | Push syntactic checks into structured Lean kernel/exporter metadata and delete ad-hoc parsers |
| `packages/core/src/verifier` (quorum & independent kernel) | 2 | 1,643 | 1,609 | `lean/proofseam/quorum.lean`, `independent-kernel.mbt.test.ts` | Replace duplicate kernel orchestration glue with one shared attestation adapter |
| `packages/core/src/verifier` (sandbox, types & index) | 3 | 1,449 | 1,404 | `sandbox` policy enforcement, semguard DAG rules, strict TypeScript typecheck | Keep types derived from schemas and remove thin pass-through wrappers |
| `packages/core/src/witness` (TypeScript) | 11 | 5,219 | 5,015 | `diff-fuzz.mbt.test.ts`, `lean/proofseam/antitheater.lean` | Deduplicate report rendering and delegate diff classification directly to Lean core |
| `packages/core/src/witness/driver.lean` | 1 | 1,500 | 1,497 | `lean:check` elaboration, `lean/proofseam/witnesssound.lean`, `strengthening.lean` | Split reusable diff/compare lemmas into library modules and shrink IO glue |
| `packages/core/src/realize` | 20 | 8,451 | 8,161 | `diff-fuzz.mbt.test.ts`, `sdf-equiv.mbt.test.ts`, `vectors.mbt.test.ts`, `rust:check` | Consolidate crate-collection/prep steps and offload parsing to typed upstream schemas |
| `packages/core/src` (shared: `mem`, `bun-runtime`, `index`) | 3 | 383 | 366 | Strict typecheck, semguard layer isolation, `vp exec knip` | Keep shared helpers restricted to allocator/runtime primitives |
| `packages/cli/src` | 17 | 5,937 | 5,793 | `tui-story.ui.test.ts`, strict CLI token/schema validation | Keep CLI as a thin composition root over `@proofseam/core`; trim non-gate TUI/helper surface |
| `rust/proofseam-kcheck-core` | 11 | 6,961 (5,660 prod) | 6,554 (5,338 prod) | `#![no_std]`, `#![forbid(unsafe_code)]`, inline unit tests, `lean/proofseam/kcheck/{conformance,defeq,inductive,level,policy,subst,whnf}.lean` (`whnf.lean` is a model sound against its own `Convertible` relation; finite vectors tie it to the Rust reducer, see [WHNF Vector Boundary](#whnf-vector-boundary)) | All 7 `kcheck` specs imported in `lean/proofseam.lean`; expand Lean-to-Rust differential oracle and trim hot-path duplication |
| `rust/proofseam-kcheck` (CLI binary) | 3 | 1,540 | 1,454 | `#![forbid(unsafe_code)]`, `rust:check`, `rust:test`, strict NDJSON/JSON parsers | Keep CLI strictly as IO/framing shell around `proofseam-kcheck-core` |
| `rust/proofseam-core` | 2 | 394 (194 prod) | 361 (174 prod) | `#![no_std]`, `#![forbid(unsafe_code)]`, `sdf-equiv.mbt.test.ts`, `rust:test` | Keep crate limited to formally linked kernels and vector checks |
| `lean/` (specs & proofs, incl. `lean/proofseam.lean`) | 29 | 5,349 | 4,500 | `lean:check` kernel elaboration, `leanchecker`, 467 theorems | Outside runtime TCB for proof checking itself; prune unused lemmas (all 7 `kcheck` specs now imported in `lean/proofseam.lean`) |
| `lean/pbt` & `formal/seam-run.spock` | 2 | 151 | 130 | `lean:check` and `vp exec formal` | Keep model definitions concise and coupled to `specs.json` |

Total runtime-adjacent source at `cd7c445` is `26,487` lines (`25,700` non-blank) in `packages/core/src`, `5,937` lines (`5,793` non-blank) in `packages/cli/src`, and `8,895` lines (`8,369` non-blank; `7,394` pre-`#[cfg(test)]`) in `rust/*/src`.
