# Proofseam Trust Model

Proofseam separates untrusted evidence producers (specifications, provers, extractors, solvers, and AI scaffolds) from trusted verification roots. Every claim uses the fail-closed status vocabulary of `@proofseam/core/contract`: verifier claims report `proven`, `assumed`, `unverified`, or `inconclusive`; sealed manifests and assumptions ledgers report `verified`, `assumed`, or `inconclusive`. A missing dependency, timeout, crash, sandbox failure, or unresolved diff fails closed and never upgrades a claim.

## Checked vs. Assumed Layers

| Layer | Owning surface | Checked by Proofseam | Assumed in TCB |
| --- | --- | --- | --- |
| **Lean 4 kernel** | `@proofseam/core/verifier`, `lean:check` | Type-checks compiled `.olean` artifacts under the pinned `lean/lean-toolchain` and `leanchecker`; audits imports, opaque declarations, proof-zone rules, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and the closure LOC budget (`2,200` by default, or an explicit `--max-tcb-loc`) against driver-measured LOC of rebuilt sources. | Soundness of the pinned Lean 4 kernel implementation, consistency of standard Lean axioms, and correct host CPU/OS execution of the kernel binary. |
| **Independent kernel quorum** | `@proofseam/core/contract`, `@proofseam/core/verifier` | Evaluates quorum policy, unanimous multi-kernel verdicts, spec-hash and toolchain bindings, multi-stage checks (`evaluateKernelQuorum`), and measured in-repo TCB LOC against the `<= 2,200` de Bruijn budget. Keeps `receipt.tcbLoc` equal to the driver-measured `tcbLoc` and records optional caller-attested checker `nominalLoc` values separately in claim evidence. | Soundness and implementation independence of external kernels (`nanoda_bin`, `con-leche`/`con-ron`) and `proofseam-kcheck` (run with `--strict-axioms` plus `--allow-axiom` for each permitted standard axiom) configured behind the `independent-kernel` backend (`makeIndependentKernelVerifierLayer`); external checker source size is not measured by Proofseam or bounded by the de Bruijn budget, so `nominalLoc` is a nominal policy input only and the quorum smoke derives `proofseam-kcheck` production LOC from repository sources. |
| **OS sandbox & isolation** | `@proofseam/core/verifier`, `@proofseam/core/realize` | Enforces `strict`/`auto`/`off` sandbox policy (`bwrap` on Linux, `sandbox-exec` on macOS), sanitized environment variables, workspace path and symlink containment, process-group timeouts, and exclusive ephemeral staging. | Host OS isolation primitives (Linux namespaces/seccomp, macOS Seatbelt) and uncompromised host kernel; executable swaps outside the [staged Linux paths](#executable-toctou-boundary); realize commands, which are staged but not isolated; `sandboxMode: "off"` assumes trusted inputs. |
| **Seam IR & Spec-Drift Witness** | `@proofseam/core/contract`, `@proofseam/core/witness` | Computes canonical theorem/definition hashes, classifies base-vs-head spec diffs (`equivalent`, `stronger`, `weaker`, `incomparable`, `added`, `removed`, `unknown`, including unresolved comparisons without a witness), synthesizes discriminating witnesses `x*` when synthesis succeeds, verifies tamper-evident transcript hash chains, and enforces the 8-check anti-theater gate. | Human review of disclosed boundary changes (`BOUNDARY_CHANGE`) and faithful modeling of real requirements in canonical Lean specs; AI proposers and synthesizers remain outside the TCB. |
| **Z3 & Spock** | `@milkenjoyer/formal` | Runs SMT-bounded `Verify.model` invariant proofs over domain aggregates, bounded Spock state-space and trace conformance checks, `specs.json` source-hash sync, and mutation-tested MBT harnesses. | Soundness of Z3 and Spock within explored bounds, fidelity of `.spock` abstractions to TypeScript beyond checked traces, and completeness of modeled invariants. |
| **Charon / Aeneas / `wasm32`** | `@proofseam/core/realize`, `rust/` | Enforces `#![no_std]` and `#![forbid(unsafe_code)]` crate lint and scope guards, Charon MIR and Aeneas Lean extraction (Charon commit and Aeneas version pins, enforced only when a caller, CLI flag, or `realize.toolchainPins` config supplies them; see [Realize Pin and Vector Boundary](#realize-pin-and-vector-boundary)), Lean equivalence proofs over extracted Rust, renders supplied conformance vectors as Rust literals and executes them natively (an empty list is refused unless the request sets `vectorPolicy: "none"`), optionally has the Lean kernel check each expected value against the spec (`vectorPolicy: "kernel"`), lockstep trace differentials, and an optional `wasm32` `cargo check --lib --target wasm32-unknown-unknown` compilation check; toolchain provenance checks live in `@proofseam/core/realize/rust-toolchain`, and sealed manifest/ledger digests live in `@proofseam/core/contract`. | Semantic fidelity of `rustc` MIR/LLVM codegen and `wasm32-unknown-unknown` target compilation, Charon/Aeneas translation rules for the supported Rust subset, and any runtime/harness bridge assumptions disclosed in a sealed `AssumptionsLedger`. |

## Command Contracts: Establishes / Does Not Establish

| Command | Establishes | Does not establish |
| --- | --- | --- |
| `proofseam check` | Every tier enabled by `proofseam.json`, `specs.json`, and `lean/lakefile.toml` (`formal`, `witness`, `realize`, `verifier`) exited `0`; `verifier.leanRoots` replaces `lean` with the listed Lake projects, and every one must pass; a malformed `[[lean_lib]]` declaration, including a library name or root that the verifier does not accept as a module name, fails the tier before any module of any listed project is verified; a declared `verifier` block with a missing `lakefile.toml`, or a declared `realize` block with no crates, fails; with `realize.check` set to `verify`, each crate must also be `Verified` from a request that names it, even in `advisory` mode; a run in which no tier is enabled exits `2`; `formal/specs.json` alone fails closed; `proofseam.json` config and symlinks stay confined to `--cwd`. | Guarantees for skipped/unconfigured tiers, including a Lake project outside `lean/` that `verifier.leanRoots` does not list; crate realization when `realize.check` is unset or `audit`; kernel-certified equivalence from `advisory` mode, Z3-only checks, or MBT-only checks; faithfulness of Lean/Spock specs to informal requirements; integrity of unconfigured external binaries. |
| `proofseam witness` | Canonical base-vs-head Lean declaration/theorem diffs classified as `equivalent`, `stronger`, `weaker`, `incomparable`, `added`, `removed`, or `unknown` (including unresolved comparisons without a witness); discriminating witnesses `x*` when synthesis succeeds; proof-zone syntax scan findings; statement-immutability checks when `--immutability` is passed (transcript hash-chain validation runs via `proofseam gate transcript`). | Absence of drift outside the diffed Lean specs or unmodeled runtime code; completeness when witness synthesis times out, hits resource limits, or emits `OUTSIDE_PROFILE`; approval of disclosed boundary changes without human review. |
| `proofseam realize` | `#![no_std]` and `#![forbid(unsafe_code)]` crate scope guards; Charon/Aeneas extraction when run, with exact full-length Charon commit pins and exact Aeneas version pins enforced when supplied by flag or config; Lean equivalence proofs bound to artifact, extraction, theorem, vector, and spec digests; `uncoveredFunctions` detection (failing closed under `strict` coverage); lockstep trace differentials, supplied conformance vectors rendered as Rust literals and executed natively (at least one is required unless the request sets `vectorPolicy: "none"`), kernel-checked expected values under `vectorPolicy: "kernel"`, and an optional `wasm32` `cargo check --lib --target wasm32-unknown-unknown` compilation check. | Soundness of `rustc` and LLVM; translation fidelity of Charon/Aeneas outside the checked subset; full equivalence for `differential`-only or uncovered exports; correctness of caller-supplied expected values beyond agreement with the Rust build, unless `vectorPolicy` is `kernel`; toolchain identity when no pin is supplied; host OS integrity or unsealed bridge assumptions. |
| `proofseam analyze` | Static scan of `.lean`, JavaScript, and TypeScript files under `--cwd` for forbidden Lean syntax, nondeterministic sources, and `eval` or `Function`; a baseline ratchet in which findings can only go down. See [Source Scan Boundary](#source-scan-boundary). | That code is deterministic or safe at run time; anything in files outside the configured globs, in files that do not parse, or behind the gaps listed in that section. |
| `proofseam gate` | Fail-closed schema and policy evaluation for `anti-theater`, `transcript`, `quorum`, `boundary`, `contract-lock`, and `stateful-drift` inputs with deterministic exit codes (`0` accepted/sealed, `1` usage/IO/schema/infra error, `2` refusal/violation/`VACUOUS_CHECK`, `3` `BOUNDARY_CHANGE`); `--known-violations` pins reproducing waivers and flags stale entries. | Fresh re-elaboration or re-execution of proofs not backed by verified receipts; independence or soundness of external quorum attestations beyond policy/digest checks; elimination of waived findings under `--known-violations`; semantic approval of `BOUNDARY_CHANGE` verdicts. |
| `proofseam lock` | Writes, updates, or checks a `contract-lock` manifest for the workflows and package scripts of a repository. It writes only a manifest that the files on disk satisfy, and changes an existing workflow or script entry only when `--replace` names it, and never changes or drops another invariant. It refuses to update a lock whose other invariants have no observation. Exit `0` written or holds, `1` usage/IO error, `2` refusal. | Whether the locked workflow tests anything useful, or whether a `--replace` was approved. See [Workflow Pin Boundary](#workflow-pin-boundary). |
| `proofseam-kcheck` | `#![no_std]`, `#![forbid(unsafe_code)]` Rust checking of NDJSON Lean declaration streams covering universe levels, substitution, WHNF, definitional equality, and axiom policy (`--strict-axioms`, `--allow-axiom`). | Full replacement of the pinned Lean 4 kernel; end-to-end equivalence between Rust implementation and Lean specification beyond the imported spec modules; soundness of custom axioms passed via `--allow-axiom`; provenance of the caller-supplied NDJSON stream. |

## Executable TOCTOU Boundary

A time-of-check to time-of-use (TOCTOU) swap replaces an executable after it is hashed and before it is executed. `resolveExecutableIdentity` canonicalizes the path, opens it with `O_NOFOLLOW`, hashes the bytes, and pins that digest to the path for the life of the process. The zygote pool, witness runner, and realize runner apply the same rules through `packages/core/src/staged-exec.ts`. What happens next depends on how the command runs.

**Closed on Linux under `bwrap`**, for the main executable of every command built by `buildSandboxInvocation`, every zygote worker, every command the witness runs in its sandbox, and every command the realize runner starts:

- Immediately before spawning, the runner reopens the executable with `O_NOFOLLOW`, reads it once into memory, and compares the digest of that buffer to the pin. When the realize runner resolves a command at launch, that same read sets the pin, so there is no earlier digest to compare.
- `bwrap` receives that same buffer through an inherited descriptor (`--ro-bind-data`) and mounts it read-only at the resolved path, or at the matching path under `/lean` for a zygote worker. The host file is not read again.
- Directories between a bound root and the executable are rebuilt on the sandbox's private root, which is then remounted read-only, or on its private `/tmp`. Neither is reachable through host paths. Replacing the host file or a parent directory after sandbox entry therefore cannot detach the staged copy.
- An executable that is missing, unreadable, not a regular file, not executable, or different from its pin is refused before anything is spawned.
- Symbolic links: `buildSandboxInvocation` commands must already name the resolved path, and a link there is refused. The witness and realize runners accept a link, follow it to its target, and stage the target. In every runner, a pinned path that is later replaced by a link is refused, even if the link leads to identical bytes, unless the command is resolved again. Until the command is resolved again, the witness and realize runners also refuse one given as a link that was itself resolved and now leads elsewhere; the zygote pool and `buildSandboxInvocation` commands keep only the resolved path, so redirecting such a link has no effect on them and the pinned target still runs.
- Commands that were never resolved: `buildSandboxInvocation` and the witness refuse them, and also refuse an executable inside their shared stage directory. The realize runner instead resolves such a command at first use and holds later launches to that identity; it has no stage directory check.
- The realize runner sends its mount options through a second inherited descriptor (`--args`) as NUL-terminated strings, and refuses an option that contains NUL. `bwrap` counts these toward the same 9,000-argument limit as the command line. When crowded directories would exceed it, `bwrap` starts without the symbolic links for their unmentioned entries and waits for the executable's bytes. The runner adds the links to the private view through `/proc`, then sends the bytes. Only then is the view remounted read-only. If the links are incomplete, `bwrap` exits before running anything. If setup ends, or is not ready within 10 seconds, before the runner can add them, the launch is reported as a spawn failure, not as the command's exit code. A command that still exceeds the limit is refused.
- `/proc/<pid>/root` is the exception to the private view being out of reach: until setup ends, a process of the same user can change the view through it. Such processes are trusted, because they can also enter the sandbox's namespaces and change a sealed view.
- An invocation started without its descriptor fails, and a `bwrap` that cannot stage executables fails the `strict` preflight.
- Compiled Lean drivers are pinned when they are built, so a cached driver that is swapped later is refused.
- A zygote pool resolves `lean` once, when it is created. Every worker, including a respawned one, must match that identity.
- The witness re-resolves `lean` and `lake` for each run, and refuses a changed `lake` instead of continuing with fallback dependencies.
- The realize runner pins a tool when its toolchain is probed, or else at first use. Replay and trace commands are resolved again at each launch, from the same read that is staged, so a rebuilt program runs. On Linux a missing or unusable `/usr/bin/bwrap` fails the command; there is no unstaged fallback.

**Still trusted on Linux under `bwrap`:**

- The pin is the most recent resolution in the process, not a known-good digest. A swap before resolution, or before a later re-resolution, is not detected.
- Only the main executable is staged. Shared libraries, including the Lean kernel code in the toolchain's `lib` directory, as well as the ELF loader, script interpreters, toolchain `.olean` files, and any child executables are read from the host. Child executables include the compiler behind a `cargo` or `elan` proxy, the driver that Charon starts, and the witness driver when `lake` starts it. A script passed as an argument, such as a TypeScript realization, is not staged either.
- The witness driver cache under `~/.cache/proofseam-witness` outlives the process. A driver already on disk is pinned as found, without a link to the build that produced it.
- For the realize runner, `bwrap` only stages the executable. It is not a sandbox: the command keeps the network, the host process list, and write access to the host files its user can write. Directories above the executable are rebuilt, so creating a file directly in one of them fails, and an executable directly in `/tmp` or below it sees a private `/tmp`. In a directory with more than 256 entries, entries that the command line, environment, and working directory do not mention appear as symbolic links to a second mount of that directory.
- A staged program that reads its own path through `/proc/self/exe` sees a ` (deleted)` suffix, so one that restarts itself by that path fails.
- `bwrap` and `systemd-run` run from host paths. System directories (`/usr`, `/lib`, `/lib64`, `/bin`, `/sbin`) are bound directly and must be writable only by root.
- The host kernel, root, and any process able to trace or read the memory of the verifier or the sandbox.

**Not closed; the host OS and file permissions are trusted between hash and `exec`:**

- macOS: `sandbox-exec` runs the canonical path after the same fail-closed realpath and hash checks, but the bytes can change before `exec`.
- Unsandboxed runs: `sandboxMode: "off"`, `auto` after it degrades, and platforms without a supported sandbox.
- Compilation of Lean drivers, including the witness driver, which runs `lean` and `leanc` outside the sandbox on every platform.
- The realize runner on platforms other than Linux, which starts the host path without checking its identity.

## External Olean Boundary

`proofseam verify` always rebuilds modules that have source in `--project`. Only modules under a root declared with `--lean-dep`, or with `--lean-meta-dep` for a [meta-programming library](#meta-programming-library-boundary), may instead load as prebuilt `.olean` files from `--lean-path`, or from `--olean-dir` with `--reuse-oleans`.

**Checked, failing closed:**

- Each directory must be a real, unique directory that is not a symlink and holds no `Init`, `Lean`, `Std`, or `Lake` root. A root found in two directories is refused.
- Project source takes precedence: a root that is also defined in the project is refused, whether the project imports it directly or another `.olean` imports it.
- Each `.olean` is opened with `O_NOFOLLOW`, copied from one read into a private directory, and hashed from those same bytes. Links below the directory are refused. The sandbox mounts only the private copies, read-only; the supplied directories are never mounted. The copies are hashed again after checking, before a receipt is issued.
- The extension inspector runs on every copied file before any of them can run code in the build. The import closure is followed from the copied bytes; an import outside the allowed roots and the audited `Init` and `Std` modules is refused. Files that no import reaches are never copied.
- Every reused module goes through a kernel replay, the axiom closure audit, the opaque-declaration check, and the vacuity gate, exactly like a rebuilt one. See [Worker Memory Boundary](#worker-memory-boundary) for the replay.
- Every loaded root, direct or transitive, needs its own digest pin (`--lean-dep ROOT=sha256:HEX`). No root is admitted by default, `Aeneas` included, and a pinned `--spec-hash` does not replace a root pin. The spec hash covers each reused module name and digest, and claim evidence records `reused-oleans=N(sha256:...)`.
- The spec hash, which is also the receipt cache key's closure hash, covers the effective closure budget and the declared root pins, so different settings never share one. With the default budget and no declared roots it keeps its earlier value.
- Reuse requires an active OS sandbox.

**Not established:**

- A reused `.olean` has no checked link to any source text. The receipt attests to the pinned bytes, not to a `.lean` file, and the source syntax policy does not run on them.
- `receipt.tcbLoc` counts only rebuilt sources. Reused modules are unmeasured, and their claims say `reused-loc=unmeasured`.
- Lean maps an `.olean` as a raw object graph, so a malformed file could corrupt the inspector, driver, or `leanchecker` process that reads it and forge that process's output. Unpinned or altered bytes never yield a receipt, because hashing and pin comparison happen outside Lean, but pinning a digest means trusting those bytes to be well-formed.
- The private copies are ordinary files owned by the verifier's user, so another process of that user could change one and restore it between the two hashes.

**Admitted from a pinned dependency:** definitions, theorems, `@[simp]` lemmas proved in the same module, `Decidable` instances, and `noncomputable` specifications, under exactly the rules that apply to project modules.

**Refused under `--lean-dep`, even when pinned:**

- Modules that define tactics, notation, macros, elaborators, simprocs, or initializers. Lean runs their code when it imports them, inside the build driver and inside the audit driver that prints the rows a receipt is built from. That code could forge the audit, and `leanchecker` would not notice, because it re-checks proofs but not axioms, extension entries, or rows.
- Modules that import `Lean`, directly or transitively. With `Lean.Elab.Term` in the closure, project source could use `by_elab` to run arbitrary elaborator code. Keeping `Lean` out of the closure is part of the source policy.
- `extern`, `export`, `implemented_by`, `csimp`, `@[simp]` definitions, `sorryAx`, custom axioms that are not expected, and every extension the inspector does not model.
- `.olean` files built with the Lean module system, because their `.ir` companions are not inspected. A module that has an `.olean.server`, `.olean.private`, `.ir.sig`, or `.ir` file next to it is refused before anything is staged, even if its header does not use the module system.
- Modules that import a [meta root](#meta-programming-library-boundary), directly or through other plain roots. Otherwise a plain library could reach `Lean` and library code through a root that was opted in separately.

A digest pin fixes which bytes load. It does not make code in those bytes safe to run next to the audit, so a `--lean-dep` pin never relaxes this list. The next section describes the separate opt-in for such libraries.

## Meta-Programming Library Boundary

`--lean-meta-dep ROOT=sha256:HEX` (`leanDeps: [{ root, sha256, meta: true }]`) admits one pinned root that may define tactics, notation, macros, elaborators, or initializers, import `Lean`, or use the Lean module system. It is off by default and applies only to the named root.

**What opting in means:** the library's compiler and elaborator code runs while project modules are elaborated. The kernel still checks every proof term that comes out, and the library's own proofs. You trust the pinned library to turn project source into the statements that the source appears to make.

**Checked, failing closed:**

- Everything in [External Olean Boundary](#external-olean-boundary) about directories, links, staging, pins, hashes, and the sandbox. Without a digest the run is refused, and the digest printed, before any library code runs.
- For a library that uses the module system, `.olean.server`, `.olean.private`, `.ir.sig`, and `.ir` must all be present for each module. They are copied, hashed into the root digest, and hashed again after checking. A missing, linked, or changed file is refused, and so are companion files next to an `.olean` that does not use the module system.
- Library code never runs in the process that prints the audit. The audit imports the library without its initializers, parsers, macros, elaborators, or compiled code, whether that code is stored in the `.olean` or in `.ir` files. Only declaration data and instances are kept. The kernel replay, the `--forbid-decl` check, and `--show` load no extensions at all.
- Each project module is elaborated by a build worker, where library code does run. After each worker exits, and before the next one starts, the build directory must hold exactly the staged sources and the output files recorded so far. A file that was added, removed, or touched since it was recorded, by inode, size, or change time, is refused, even if its contents were put back. That covers a forged toolchain module. The audit then reads the directory read-only.
- Project modules keep every source, axiom, opaque-declaration, vacuity, and `.olean` extension rule. They still cannot import `Lean`, and `by_elab` is a forbidden token. A root under `--lean-dep` cannot import `Lean` or any module of a meta root, directly or through other roots. A meta root may import a plain root, which keeps every plain rule.
- Every library module is replayed by the kernel, and the axioms of all its safe declarations are audited. `sorryAx`, compiler axioms, and axioms that are not expected are refused, even if the project does not use them. Unsafe and partial declarations are skipped, because the kernel does not let a safe declaration use them.
- Each theorem claim records `meta-deps=ROOT(sha256:...)` for every meta root that was loaded. The receipt also records the count and digest of all reused `.olean` files and the digest of each meta root in `reusedOleans`, whether or not it claims a theorem. The receipt digest and its HMAC cover that field. The spec hash covers which roots are meta roots. Adding, changing, or renaming a meta root, or turning a plain root into a meta root with the same bytes, is `dependency-altered` and needs a new base receipt that a person has approved.

**Not established:**

- That a project statement means what its source seems to say. Library notation, macros, and elaborators decide how source is read. Review the elaborated statements from `--show`, not only the source.
- That the build worker told the truth. Library code shares its process, so hostile code could misreport LOC, declaration kinds, or the source policy result, or write a different `.olean` for a project module. Such a module must still pass the kernel, the axiom audit, the extension check, and the vacuity gate, but it might not match its source.
- Anything about theorems of the library. They are not claimed, are not listed by `--show`, and do not pass the opaque-declaration check, the vacuity gate, or the extension inspector. The pinned digest stands for them.
- That the bytes are well-formed. As for any reused `.olean`, a malformed file could corrupt the process that reads it, so pin only bytes you built or trust.

## Worker Memory Boundary

**Checked, failing closed:**

- Each project module is elaborated in its own process, one at a time. Importing modules again in one process copies them to the heap and never frees them, about 400 MiB per module with `Init` alone and 2 GiB with `Lean`, so a shared process would grow with the size of the graph.
- Each worker resumes from the module list and LOC total that the verifier recorded, not from what an earlier worker reported about later modules. The closure LOC budget applies to the sum.
- `leanchecker NAME` also replays every submodule of `NAME` in parallel in one process. A module that has submodules in the closure is therefore replayed by the driver instead: alone, in its own process, with the same `Lean.Environment.replay` function. A replay counts only if it ends with a marker that carries a fresh nonce. All other modules use `leanchecker`.
- At most three workers run at once: two replays, and the audit or statement inspection. Each has its own memory cap (`memoryMaxMiB`, 4,096 MiB by default). A worker that exceeds its cap fails the run with `budget-exceeded`.

**Not established:**

- A bound independent of the largest single import closure. Every worker loads the closure of its module, and the audit loads the closure of the whole run, so the cap must fit that.
- A bound for the second replay behind anti-theater mints, which still runs `leanchecker` on every module.

## Rust Crate Policy Boundary

**Checked, failing closed:**

- `realize audit` and `realize verify` refuse every external dependency, Cargo feature, and extra crate type that is not allowlisted, in every crate they retain. `realize audit` takes the allowlist from flags and from the crate's `realize.crates` entry in `proofseam.json`; `realize verify` takes it from the request manifest. `[dev-dependencies]` follow the same rules when `excludeCfgTest` is set and are refused otherwise; production code cannot refer to them.
- Source is checked by tokens after comments, strings, and excluded test items are removed. Every root of a `use` tree must be `core`, `crate`, `self`, `super`, an allowed dependency, or a module declared in the same file, with or without `r#`, and `::name::` paths must start at an allowed crate. A crate declared only in `[dev-dependencies]` is refused as the first segment of any path, even if a local module shares its name, and as any identifier inside macro arguments or attributes. Write `crate::name` for the local module. A module counts as declared only if the parsed source declares it; text inside macro arguments and attributes does not count.
- With `excludeCfgTest`, the files of a `#[cfg(test)] mod name;` are skipped. That is refused when the same file also declares `name` in production, or names it after `mod` inside a macro or attribute that could expand to a module. Macros used as expressions, such as `stringify!`, and `#[name = value]` attributes, such as `#[doc = stringify!(mod name;)]`, cannot.
- `extern crate` is refused, except `alloc` when allowed.
- An allowlisted dependency needs an exact `=X.Y.Z` version. Two different versions for one crate, a malformed flag, or a malformed config entry stop the audit before it starts.
- A feature on a path dependency must be allowlisted and declared by that dependency, whether the crate or `[workspace.dependencies]` requests it. Features requested on registry dependencies are always refused.
- A registry dependency must set `default-features = false`, so shorthand such as `libm = "=0.2.16"` is refused. Allowlisting the feature `libm/default` accepts its default features. An inherited dependency is judged by its `[workspace.dependencies]` entry, because Cargo ignores a member that turns defaults off there.
- `cdylib` is the only crate type that can be allowlisted, and only next to `lib` or `rlib`. `dylib`, `staticlib`, `proc-macro`, and `bin` are always refused.
- Each audit report, accepted or refused, records the merged allowlist and its digest. A nonempty allowlist also changes `crateSpecHash`.
- The Rust parser reads `&raw` as a raw borrow. When a file does not parse, each `&raw` that is not followed by `const` or `mut` is read again as a borrow of a variable named `raw`. The result counts only if the whole file then parses. `&raw const` and `&raw mut` borrows are refused, also inside macro arguments. With `excludeCfgTest`, `#[cfg(test)]` items are not checked.
- Conformance vectors accept `[T; N]` and `&[T]` with at most 1,024 elements. An array must have exactly `N` elements. A slice is accepted only as a whole parameter type.
- Under `vectorPolicy: "kernel"`, arrays and slices are also written as Lean literals and checked by the kernel, with at most 64 elements per sequence. Longer ones are refused before any tool runs, because Lean reaches its recursion limit. Large nested sequences can still reach it, which fails the check. Slice literals use `scalar_tac`, whose proof needs the standard axioms.
- Array lengths in a theorem statement must be written `(Aeneas.Std.Usize.ofNat N)`, because the Lean bundle policy refuses `#usize`.

**Not established:**

- Raw pointer types such as `*const T` and `core::ptr::addr_of!` are not refused. Dereferencing one needs `unsafe`, which is.
- Workspace members that are not retained, including a root package, are not checked. Without `--trim-workspace`, only the audited crate is retained.
- A macro from an allowed dependency can create a module without naming it after `mod` in its own arguments, for example from the item it is attached to. The audit cannot see that module, or tell that it uses a file skipped as test-only.
- An allowlist entry is a decision by its author. The source of an allowlisted registry crate is not audited, and may use `unsafe` or `std`.
- `realize verify` builds a crate that allowlists `cdylib` as `rlib` only, and `stagedSourceHash` covers that rewritten manifest. The shared library itself is never built or checked.

## Base Comparison Boundary

`proofseam verify --base-receipt` compares the head receipt with a receipt of the base revision. With `--base-statements` it also compares elaborated statements, which is what allows a proof or an import to change.

**Checked, failing closed:**

- A receipt claims every public theorem in the module's import closure, so the statement report must state all of them. `--show` lists the module's own theorems in `theorems` and those of imported project modules and reused dependencies in `importedTheorems`. A claim that either report leaves out is refused, never skipped. A base report written before `importedTheorems` existed must be regenerated if the module imports theorems.
- `--show` lists every axiom declared in a project module or reused dependency in `expectedAxioms`, with its elaborated type and all definitions that the type uses, hashed like a theorem statement. This includes axioms that no receipt claims because their names look internal or generated. An axiom that is not expected is refused even if no theorem uses it. With a `--theorem` filter only the axioms that those theorems use are listed and checked.
- When the spec hash changes, every axiom other than `propext`, `Classical.choice`, and `Quot.sound` that both receipts still claim or depend on must keep its type (`statement-altered`) and every definition behind it (`closure-altered`). Allowlisting an axiom does not lift this. If either side has no recorded type, the change is refused as `statement-altered`. That covers comparisons without `--base-statements`, comparisons by theorem signature, and base reports written before `expectedAxioms` existed, which must be regenerated on the base revision. With an unchanged spec hash, older reports are still accepted.
- An `expectedAxioms` entry that repeats a name, contradicts its own hashes, or does not match the report digest makes the report invalid.
- Statement inspection loads external `.olean` files through the same staging, inspection, kernel check, digest pin, and second hash as the audit. `--show` refuses a `--lean-dep` or `--lean-meta-dep` root without a digest.
- The closure LOC budget may not rise (`budget-raised`). An added module may not exceed the largest budget in the base receipts.
- The set of reused `.olean` files, recorded by count and digest together with the meta roots among them, may not change (`dependency-altered`). An added module may only reuse a set that some base receipt records. The set is read from the `reusedOleans` field and from every theorem claim, and all of them must agree, so a module with only definitions or expected axioms is compared too. A receipt written before that field existed is read from its claims alone.
- A theorem may not gain a premise or lose its premise list (`premise-altered`), and a name forbidden for the base must still be forbidden for the head (`forbid-dropped`).

**Reporting:**

- A theorem is listed in at most one of `preservedTheorems`, `strengthenedTheorems`, and `addedTheorems`. One whose status improved or that dropped a non-standard axiom is listed only as strengthened.
- A theorem named in any violation, or depending on an axiom that was refused in any compared module, is in none of them. That includes theorems of an added module. If a module's receipt or statement report is invalid, duplicated, missing, or does not match, none of its theorems is listed. If the inputs as a whole are unusable, no theorem is.
- Each theorem has at most one violation per code. Distinct causes with the same code, such as two added axioms, are joined with `; ` in one message. Findings about a whole module are not joined.

**Consequences:**

- Updating a pinned dependency, importing another module of it, or raising the budget always needs a new base receipt that a person has approved.
- Setting `--forbid-decl` or `--max-tcb-loc` changes the spec hash, so comparing with a base that used other settings needs `--base-statements`.
- A base receipt that claims no theorem has no statement to compare. Any changed spec hash is refused, even with `--base-statements`, and needs a new base receipt that a person has approved. This includes a base that claims only expected axioms. `--show` refuses a module when neither it nor its imports have a public theorem, and the comparison refuses a statement report that states none.
- `--show` keeps its limit of 4,096 constants for all listed statements together, so a module with many imports can be refused.

**Not established:**

- An expected axiom's type is compared, not justified. Nothing shows that the axiom is true, or that it is consistent with the other axioms.
- Base receipts and base statements are inputs. Their digests show that they are consistent, not who produced them.
- A base receipt without theorems that was written before the `reusedOleans` field existed records no `.olean` set, so a head that reuses any is refused.
- A base receipt without premise lists places no limit on head premises, and an added module does not have to repeat the base's forbidden names.

## Source Scan Boundary

`proofseam analyze` reports `PROOFSEAM_NONDETERMINISM` in JavaScript and TypeScript from syntax alone. It does not run or type-check the code.

**Reported nondeterminism:**

- `Date.now`, `Math.random`, `performance.now`, `process.hrtime` (including `process.hrtime.bigint`), `crypto.randomUUID`, and `crypto.getRandomValues`. Obtaining the function is enough: a call, a callback such as `xs.map(Math.random)`, an alias such as `const r = Math.random`, and a destructured binding such as `const { now: t } = performance` are all reported at the line that obtains it, not at later uses. Each place that obtains a source is reported once, even when its declaration spans several lines: a member expression such as `Math.random` where it starts, and a destructured, imported, or re-exported name at that name.
- `new Date()`, `new Date`, and `Date(...)` without `new`, which ignores its arguments. `new Date(...xs)` is reported when every argument is a spread, because the list may be empty.
- Overwriting a source, as in `Math.random = () => 0`, is not reported. Compound assignments such as `+=` and `??=` read the old value and are reported.
- `new Date(value)` with at least one ordinary argument is not reported. Neither are `Date.parse`, `Date.UTC`, and `instanceof Date`. An argument that itself reads a source, as in `new Date(Date.now())`, is reported for that read.

These are recognized through `globalThis`, `window`, `self`, and `global`; optional chaining, parentheses, type assertions, and constant string keys such as `Math["random"]`; assignments (either side of `??=`, `||=`, and `&&=`), aliases, nested or rest destructuring, and parameter defaults within one file; and imports, `require`, or `import()` of `crypto`, `perf_hooks`, and `process`, with or without `node:`. Type-only imports, including `import type K = require(...)`, and anything inside a `declare` declaration are ignored. A loader is followed through the same aliases as a source, so `const load = require` counts, and so do `module.require`, `createRequire(...)` from `node:module`, and `process.getBuiltinModule`.

Names are matched without scope analysis, so a local variable named `Date`, `Math`, `performance`, `process`, `crypto`, or `module` is treated as the global. This can report too much, never too little. The exception is `require`: inside a scope that declares its own `require`, such as a parameter or `const require = stub`, that name is not the loader unless the file also assigns a loader to it. A top-level `var require` shares its name with the parameter Node passes in, so it replaces the loader only below an unconditional declaration whose initializer does not mention `require`. A function declared below that line but called above it is missed. A bundler or AMD wrapper that passes the real loader in as a parameter named `require` is therefore missed.

**Not reported:**

- `randomBytes` and `randomInt` from `node:crypto`, and every other clock or random source, such as `performance.timeOrigin`, `process.uptime`, `Temporal.Now`, or a library. `gate boundary` has its own, stricter list.
- A global object that reaches its use through a function argument, a container such as `[Math]` or `{ m: Math }`, a class field, a subclass of `Date`, `Reflect`, a key computed at run time, `export *`, or another file.
- A module loaded through `require.call`, `require.bind`, `process.mainModule.require`, a loader that arrives as described in the previous item, or a module name that is not a constant string at the call.
- Files that the parser cannot recover from produce no findings.

**Scope:**

- `--include` and `--exclude`, each repeatable, or `witness.include` and `witness.exclude` in `proofseam.json`, limit the scan. A flag replaces the config list of the same name. `proofseam check` applies the config lists; `proofseam witness analyze` uses only its own flags. Without either, every source file is scanned.
- Globs are relative to `--cwd` and match the whole path, including dotfiles. `*` and `?` stay within a path segment and `**` spans any number of segments. Absolute paths, `..`, backslashes, empty or `.` segments, brackets, braces, negation, and `**` inside a segment are refused.
- An include glob that matches no source file is refused, and so is a combination that leaves no file to scan. Both exit `1` before any fix or baseline is written, and there is no option to allow them.
- Findings, globs, and baseline entries all use `/`, on Windows too. On Windows, a stored baseline entry with backslashes counts as the same file, and the next update rewrites it with `/`. Elsewhere a backslash is part of the file name and stays as it is.
- A scoped run neither resolves nor removes baseline entries outside its scope. JSON and text output both state the scope and how many files it covered, with or without findings, in `analyze`, `witness analyze`, and the witness tier of `check`.
- A `proofseam.json` that does not decode fails `analyze` with exit `1`.
- Narrowing the scope hides findings, so review a change to these lists like a change to the baseline. This repository's own seam scan ignores them.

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

- **Options:** `set_option` is accepted as a command, term, or tactic only for `autoImplicit false`, `relaxedAutoImplicit false`, `true` or `false` values of `linter.*`, `pp.*`, and `format.*`, and the resource bounds `maxHeartbeats` from `1` to `1000000` and `maxRecDepth` from `1` to `10000`. A bound must be a plain decimal without a leading zero, so `0`, which Lean reads as unlimited for `maxHeartbeats`, is refused along with negative, hexadecimal, and underscored numbers. Every other numeric value, string values, escaped names, and every other option are refused, including `debug.*`, `compiler.*`, `warn.*`, `trace.*`, `synthInstance.*`, and `sorryAsError`. The source scanner and the Lean driver take both lists and both bounds from `packages/core/src/verifier/lean-driver.ts`. A raised bound lets elaboration run longer; it does not relax the kernel, `leanchecker`, or the process timeout and memory cap. The Lean driver decides on parsed syntax, so comments and line breaks do not matter. The zygote pool still refuses `set_option` entirely.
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

**Not established:**

- The seal uses a random key held by one verifier process. It shows that this process minted the receipt, so another process cannot check it and must mint its own.
- Code already running inside the verifier process, the host, and the installed Lean toolchain are trusted.
- The library pins record builds of the revisions in `lean/lake-manifest.json` with the pinned toolchain, observed to be identical across builds on Linux x86-64 and on macOS arm64. The two platforms currently pin the same digests, so a match does not show which platform produced the bytes. The pins show that the bytes are those builds, not that Assay or Plausible is correct. An upgrade that produces different bytes is refused until the pins are updated. Checked by `assay-libs-mbt.test.ts`.
- The private library copies are ordinary files owned by the verifier's user. Another process of that user could change one after it is hashed.
- A call edge is a reference in an elaborated definition. A reference whose result is discarded still counts as an edge.
- The mint does not check who consumes the committed artifact.
- `acceptAntiTheaterReceipt` and `proofseam gate` check the content of a receipt, not whether a verifier minted it.
- Dogfood mints receipts only for the definitions listed in `packages/cli/scripts/dogfood-mint.ts`. Its other modules have kernel receipts only.

## Assay Libraries From npm

The npm package ships `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` from `lean/`, not compiled libraries. The first Assay run copies them into a private directory, runs `lake build --wfail Assay` there, and moves the result to `proofseam/assay/` under `XDG_CACHE_HOME` (default `~/.cache`).

**Checked, failing closed:**

- Every run, cached or not, compares the library bytes with the digests pinned in `packages/core/src/verifier/assay-libs.ts` and uses exactly the bytes it hashed. A symlink at the `proofseam` or `assay` cache directory, at the cache entry, or at any directory inside it is refused, even when it leads to matching bytes. A cache entry with otherwise damaged files, including a file replaced by a link, is rebuilt. A build with different bytes is refused and never cached.
- An unpinned platform or a missing packaged file is refused before anything is built.
- The installed package never looks in the project's `lean/` for these libraries.
- The build gets a fixed list of environment variables. `LEAN_PATH`, `LAKE_*`, and `GIT_*` are not among them.

Checked by `assay-provision-mbt.test.ts`; `smoke-pack-cli.ts` runs the real build from a packed tarball with forged project libraries in place.

**Not established:**

- `XDG_CACHE_HOME` itself, or `~/.cache`, may be a symlink. Links are checked before the files are read, so a directory swapped in between is not detected; the digests still authenticate the bytes used.
- The first run needs `git`, the pinned Lean toolchain, and network access to GitHub. Without them it is refused.
- The build runs the `lake` configuration of the pinned revisions outside the sandbox, as the user. The digests are checked after it finishes, so they authenticate its output, not what it did while running.
- The user's own Git configuration still applies, because `HOME` is passed through. A redirected clone can stop the build or produce refused bytes.

## Workflow Step Order Boundary

A `contract-lock` workflow rule may list `requiredStepOrder` entries. Each names a job and a sequence of at least two step selectors (`stepName`, `runIncludes`, `usesPrefix`). Manifests without the field keep their earlier digests.

**Checked, failing closed:**

- Every selector matches exactly one step of the job, and the matched steps appear in the declared order. A missing job, a missing or repeated step, a reordered step, or two selectors that match the same step is a violation.
- With a base manifest, every base sequence must survive, in order and with identical selectors, inside one head sequence for the same job. Dropping, shortening, reordering, moving, or editing a sequence is reported as weakening. Adding a sequence or inserting a step is allowed.

**Not established:**

- Order is the order of steps in the file, within one job. Order between jobs (`needs`) is not checked.
- Step contents beyond the selector are not compared by the order rule. Conditions, `continue-on-error`, and neutralized commands on ordered steps are covered by the [Workflow Pin Boundary](#workflow-pin-boundary).
- A repeated action is detected only if the selector also matches the copy. A selector that uses only `stepName` misses a copy with another name.

## Workflow Pin Boundary

A `contract-lock` workflow rule may carry `pins`: digests of the triggers, of the workflow `env` and `defaults`, of each locked job, of steps with a condition or `continue-on-error`, and of each local action. `proofseam lock` writes them. Manifests without `pins` keep their earlier digests. A locked job is one that the rule requires, or that holds a required, ordered, or pinned step. A locked step is a required, ordered, or pinned one.

**Checked for every rule, failing closed:**

- An `if:` on a locked step, a locked job, or a job it needs directly or indirectly is refused unless a pin states the same text. A condition that is provably false, or too deeply nested to evaluate, is refused even when pinned, as described below. A `workflow` invariant named `job:JOB` or `step:JOB/NAME`, with the workflow as its source, stands in for the pin.
- A condition nested deeper than 50 levels anywhere is refused without being evaluated, even if the rest cannot be parsed. Open parentheses, brackets, and `!` outside quoted strings count. That is a fail-closed limit, not a finding that it is false. A condition counts as provably false when it is empty or evaluates to a falsy value for every value the evaluator considers possible. The evaluator covers one expression, with or without `${{ }}`: `true`, `false`, `null`, numbers, quoted strings, parentheses, `!`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `&&`, and `||`, with GitHub's precedence, type coercion, and string comparison that ignores ASCII case and orders by uppercase code. A comparison involving a string with any non-ASCII character is either true or false, because GitHub's Unicode case and whitespace rules are not modelled. The same holds for strings that look like hexadecimal or octal numbers but are malformed or longer than 7 hexadecimal or 10 octal digits; such number literals leave the whole condition open. `always()` is true and `never()`, which GitHub does not define, is false. `success()`, `failure()`, `cancelled()`, a comparison with an unknown side, and `!` of an unknown are either true or false. Contexts and every other function call are unknown, even with constant arguments. `x && y` with `x` unknown and `y` limited to known values can be any falsy value or a value of `y`, so `(github.ref && false) == true` is false.
- `continue-on-error` on a locked step or job is refused unless a pin states the same value. No invariant stands in for it.
- A local action or local reusable workflow used by a locked job, directly or through another one, is refused unless it is pinned, readable, and parsable. If the rule requires pinned actions, that also applies to the actions used inside it.
- With `--cwd`, or in the current directory without it, `proofseam gate contract-lock` requires the `sourcePath` of every locked and observed invariant to be a regular file reached without symlinks. It reads these paths and local actions from disk and ignores what an input envelope says about them.

**Checked for rules without pins:**

- The workflow must run on `pull_request`, `pull_request_target`, `push`, or `merge_group`.
- A locked `run:` step must contain at least one use of its command whose failure stops the step. `runIncludes` text must itself start an executed command and end where the shell ends a word: at whitespace, `;`, `&`, `|`, `<`, `>`, `(`, `)`, or the end of the script. Quotes, a backslash, `$`, or a backtick directly after it continue the word, so `npm test"ing"` does not count. Only a leading path, control keywords, assignments, and `command`, `builtin`, `env`, `sudo`, `time`, `nohup`, or `timeout DURATION` (with `--` and, where they take no value, `-p`, `-i`, `-E`, or `-n`) may come before it. Arguments of any other command do not count, including `set -- npm test`, `export X="npm test"`, `npx npm test`, and array, heredoc, `[[ ]]`, and `case` pattern text. Text that starts with `-` names an option instead: it must begin and end as whole words among the arguments of an external command, not as the target of a redirection such as `ls > --project x`. A step locked without `runIncludes` must run some command other than output and shell setup such as `cd` or `set`. Output commands (however quoted, escaped, or wrapped), a variable as the command name, `|| true`, pipes without `pipefail`, negation, conditions, dead branches, uncalled functions, comments, quoted text, code after `exit 0`, `break`, or `continue` (with their loop counts), and commands after `&&` whose left side is constant and not known to succeed do not count. A branch counts only if its conditions can go either way at run time: a condition or `case` word without a variable, a substitution, a file test, or a real command makes every branch it could exclude dead. A custom `shell:` is refused.

**Checked for rules with pins:**

- Triggers, `env`, `defaults`, and every pinned job, step, and local action must match their digests. A job digest covers all its keys and steps except `name`, `permissions`, and `timeout-minutes`. An action digest covers every file in its directory.
- With a base manifest, dropping or changing a pin is weakening, as is a new pin or invariant that admits a condition the base refuses. If the base rule has no pins, the head workflow must also pass the checks for rules without pins. The first pins for an already locked workflow with conditions therefore have to land without a base manifest.

**Not established:**

- The command check is a conservative reading of POSIX shell, not an interpreter. For `runIncludes` text that starts with `-`, it does not check which external command receives the option. A leading path is accepted without checking the program it names. It refuses some working scripts, and a redefined command, a called function that exits, sourced files, `eval` of text built at run time, a changed `PATH`, or a runtime condition can still defeat it. Only a pin fixes the exact command.
- The expression rules above are sound but not complete. Each use of a context, status function, or subexpression is treated as independent, a comparison with a side that can be any truthy value is left open, and more than 16 possible values are widened to any truthy value or to unknown. A condition can therefore still never hold, such as `github.ref != github.ref`, `failure() && success()`, `(github.ref || 'a') == ''`, `'ß' == 'a'`, `contains('a', 'b')`, or text the evaluator cannot parse. It has to be pinned, but is not recognized as false.
- Without pins, filtered triggers, a dropped `pull_request` or `push` when another automatic trigger remains, extra arguments, changed `env`, and changes to other steps are not detected.
- Workflow text supplied in an input envelope is trusted, also with `--cwd`. Only `--manifest` shows that the workflow on disk passes.
- Scripts and binaries outside an action's directory that a workflow or action runs are not covered. For an action at the repository root, only its definition file is covered.
- `evaluateContractLock` checks source paths only when its caller passes `sourcePaths`. The CLI always does.
- An invariant that stands in for a condition pin is only as good as the observation supplied for it.
- `proofseam lock --update --replace` accepts whatever the files contain. Only a check against a trusted base manifest shows that a lock was not loosened.

The command check is tested against real `bash` runs in `shell-scan.mbt.test.ts`. The rest is checked by `workflow-pins.mbt.test.ts`, `lock-command.mbt.test.ts`, and `contract-gates.mbt.test.ts`.

## Workflow YAML Boundary

`parseWorkflowYaml` reads workflow and local action files for the contract lock and `proofseam lock`. It is hand-written, accepts a subset of YAML 1.2 with the core schema, and is part of the TCB.

**Checked:**

- `workflow-yaml-diff.mbt.test.ts` compares it with the `yaml` package, a development dependency that is not shipped. For every tested document that `parseWorkflowYaml` accepts, `yaml` must report one document with no errors or warnings, no anchors, aliases, or explicit tags on any key or value, no non-string keys, and exactly the same value.
- The inputs are a fixed table of constructs, workflows with generated scalars, keys, flow collections, block scalars, and document markers in the name, trigger, permission, condition, `needs`, `env`, and `run` positions, random token streams, and edited excerpts of this repository's workflows. Seeds are fixed. Minimum acceptance counts keep the comparison from passing because everything is refused.

**Refused, failing closed:**

- Anchors, aliases, merge keys, tags, directives, explicit keys, duplicate keys, several documents, document end markers, multi-line flow collections, and multi-line plain or quoted scalars.
- Double-quoted escapes other than `\"`, `\\`, `\/`, `\n`, `\r`, `\t`, `\b`, `\f`, and `\uNNNN` outside NUL and surrogates.
- Plain numbers in forms other than ordinary decimals, such as `012`, `1e3`, `0x1f`, `+1`, `.5`, and `.inf`, and plain keys that YAML reads as a number, boolean, or null. Quoting them is accepted.
- Block mapping keys longer than 1024 characters, which YAML does not allow.
- Tab indentation, unprintable characters, a byte order mark, and line breaks other than LF and CRLF.
- Block scalars where parsers or the specification disagree: one whose last line ends the file without a line break, unless it uses `-` chomping; an indentation indicator at the document root or before a final line of only spaces; and leading blank lines indented deeper than the text.

**Not established:**

- The comparison samples inputs. It is not a proof, and it does not test that valid YAML is accepted beyond the listed examples.
- `yaml` stands in for the YAML 1.2 specification. GitHub's own workflow parser is not run, so a difference between it and `yaml` would not be found.

## Realize Pin and Vector Boundary

**Checked, failing closed:**

- `charon version` must report a full 40-character lowercase hex commit, with or without a supplied pin; a build that reports a shortened commit is refused. A supplied Charon pin must have the same form and equal that commit exactly. Uppercase and shortened pins are refused. A provenance record carries a digest only when it has no issues, so an invalid or shortened commit is never hashed into one. A `Verified` outcome decodes only with an issue-free provenance record and its digest, and with a vector count and `vectorsDigest` that match its `vectorPolicy`. A supplied Aeneas version must match exactly. Malformed pins are refused before any tool runs.
- `realize verify` reads pins from `--expected-charon-commit`, `--expected-aeneas-version`, and `realize.toolchainPins` in `proofseam.json`. A flag that disagrees with the config is a usage error.
- An empty vector list is refused unless the request sets `vectorPolicy: "none"`, which in turn refuses any vector. Duplicate `caseId` values are refused.
- The outcome reports `vectorPolicy` and a `vectorsDigest` over each vector's case, function, arguments, and expected value. The crate spec hash covers the vectors, and also the policy when it is `none` or `kernel`.
- Under `vectorPolicy: "kernel"`, each expected value is also stated as a Lean theorem that the spec function returns it, proved by `rfl`, and replayed with `leanchecker`. A separate audit restates each vector, checks that the compiled module holds exactly one theorem per vector and only allowed axioms, has the kernel check each stored proof against the restated vector, and prints a marker carrying a per-run nonce after each check. The compiled `.olean` must have the same SHA-256 before and after the replay and audit. A clean exit without the complete marker list is refused, as is a value the kernel cannot confirm by computation.
- A `leanchecker` replay, for any module, passes only if the process exits cleanly within its bound and its own output names that module exactly once.

**Not established:**

- `leanchecker` prints a module name when it starts to report on it, not after it finishes, so completion rests on that line together with the exit status of the installed binary. A file changed and restored between the two hashes is not detected.
- Without a supplied pin, the observed Charon commit and Aeneas version are recorded but not compared with anything.
- Tool versions are what each binary reports about itself. The binaries are not hashed.
- The Lean commit pin available to library callers is still matched by prefix against a commit shortened to 12 characters.
- Under the default policy, expected values come from the caller. Native execution shows that Rust agrees with them, not that the spec does.
- One vector satisfies the policy. Functions without a vector are not reported.
- A pin or vector refusal is a `Rejected` outcome. It exits `2` only with `--gate` or `"mode": "gate"`; an advisory `realize verify` run still exits `0`.

Checked by `toolchain-pins-mbt.test.ts` and `vector-policy-mbt.test.ts`; `rust-realize-vectors.test.ts` runs the full path in the scheduled workflow that provisions Charon and Aeneas, and elsewhere expects a toolchain refusal.

## Self-Check Boundary

The merge base is the newest commit shared with `origin/main`. On `main` itself it is the commit before the push. If it, or a file it lists, cannot be read, the gates fail. If it has no baseline or no lock, only the checked-in copy applies.

**Checked against the merge base, failing closed:**

- A theorem recorded there cannot be altered or dropped, even if the pull request also regenerates `lean/statement-baseline.json`. New theorems, new proofs, and moves between modules are allowed.
- Nothing locked there can be loosened or removed, even if the pull request also regenerates `.github/contract-lock.json`. New checks, scripts, and tasks are allowed. Adding, removing, or moving a workflow step or job is refused. `vp run contract:lock --write` also refuses to change an existing entry unless it is named with `--replace`, and the merge-base check still applies to it.

**Consequences:**

- An intentional change to a recorded statement, to a definition that it uses, or to a locked command is refused as well. A repository owner has to admit it outside these gates.
- Every change to a Lean source needs `vp run statements:update`, because the baseline must record the exact sources and toolchain. A theorem's digest leaves out the toolchain and the axioms, so a toolchain update passes if the elaborated statements and definitions stay the same. The receipts still limit the axioms.
- Two pull requests that change related Lean modules can merge cleanly and leave a stale baseline on `main`, which then fails until it is regenerated.

**Not established:**

- A pull request runs its own copy of the workflow, the scripts, and the gates. One that edits the gates themselves is caught only by review.
- The lock covers `ready.yml`, the `lint` and `guard` checks in `toolchain.manifest.json`, and the package scripts and `vite.config.ts` tasks listed in the lock. It fixes the order of all `ready.yml` steps, but not the contents of the steps that set up tools and caches. It does not cover the rest of `vite.config.ts`, or the code that a locked command runs.
- The fixture pin records the `.olean` bytes built by the pinned toolchain on Linux x86-64. A platform or toolchain that produces different bytes is refused until the pin is updated.

## WHNF Vector Boundary

`lean/proofseam/kcheck/whnfconformance.lean` evaluates the `whnf.lean` model on a fixed list of terms and emits one row per case. `vectors_sound` and `redexVectors_sound` prove that every reduced row holds a term convertible to the input and in weak head normal form under the model.

**Checked, failing closed:**

- `lean:check` regenerates the rows from Lean and requires them to equal `rust/proofseam-kcheck/tests/whnf-boundary.jsonl` exactly.
- `whnf_boundary.rs` replays every committed row against the `proofseam-kcheck-core` reducer and definitional equality check. Rows cover beta, nested head redexes, zeta, delta, `mdata`, and stuck terms. `kcheck-whnf-mutants.test.ts` confirms that selected reducer faults make the replay fail.

**Not established:**

- Agreement outside the listed rows. No theorem relates the Rust code to `whnf.lean`.
- Anything the model omits: literals, `Nat` operations, projections, recursors, quotients, universe parameters on constants, and local definitions.
- The model's reducibility threshold as a Rust feature. The replay declares each binding at or below the threshold as opaque.
- Equal step counts. Lean fuel and Rust steps are different measures; the exhaustion rows show only that both stop when their own limit is too small.
- Live comparison in `rust:test`, which skips the Lean run when `lake` is not installed. A pull request that changes only the committed row file does not trigger `lean:check` in CI.

## Measured TCB LOC

Measured at `main` (`cd7c445`). Counts show `wc -l` total lines and non-blank code lines; Rust crate rows also show pre-`#[cfg(test)]` production lines. Exact dependency and toolchain versions live only in their authority manifests (`package.json`, `.node-version`, `rust-toolchain.toml`, `rust/Cargo.toml`, `lean/lean-toolchain`, `lean/lakefile.toml`).

The de Bruijn TCB budget bounds only the driver-measured LOC of rebuilt sources stored in `receipt.tcbLoc`. It is `2,200` LOC unless `--max-tcb-loc` (`maxTcbLoc`) sets another positive integer, which the receipt records as `deBruijnBudgetLoc`. The independent-kernel quorum keeps its fixed `2,200` LOC ceiling. External checker implementations are assumed rather than measured: their optional `nominalLoc` metadata is caller-attested nominal policy input recorded in claim evidence, never added to `receipt.tcbLoc`, and never enforced against the de Bruijn budget. The independent-kernel quorum smoke derives `proofseam-kcheck` production lines from `rust/proofseam-kcheck-core/src` and `rust/proofseam-kcheck/src` instead of declaring arbitrary values, and leaves external binaries' checker size explicitly unmeasured.

| Component | Files | Total lines (`wc -l`) | Non-blank lines | What currently catches bugs | Shrink plan |
| --- | --- | --- | --- | --- | --- |
| `packages/core/src/contract` | 9 | 2,713 | 2,689 | Strict `effect/Schema` codecs, digest/seal invariants, `contract` tests, semguard layer isolation | Keep pure schema/digest surface minimal; move report formatting helpers out of contract modules |
| `packages/core/src/verifier` (driver & pool) | 2 | 1,489 | 1,448 | Lean driver checks, `independent-kernel` MBT, sandbox path/env isolation | Collapse duplicate request/process plumbing between driver and zygote pool |
| `packages/core/src/verifier` (audit, vacuity & axioms) | 4 | 3,640 | 3,511 | `lean/proofseam/vacuitygate.lean`, `lean/proofseam/specaudit.lean`, `lean:check` | Push syntactic checks into structured Lean kernel/exporter metadata and delete ad-hoc parsers |
| `packages/core/src/verifier` (quorum & independent kernel) | 2 | 1,643 | 1,609 | `lean/proofseam/quorum.lean`, `independent-kernel-mbt.test.ts`, `smoke-kernel-quorum.ts` | Replace duplicate kernel orchestration glue with one shared attestation adapter |
| `packages/core/src/verifier` (sandbox, types & index) | 3 | 1,449 | 1,404 | `sandbox` policy enforcement, semguard DAG rules, strict TypeScript typecheck | Keep types derived from schemas and remove thin pass-through wrappers |
| `packages/core/src/witness` (TypeScript) | 11 | 5,219 | 5,015 | `transcript-binding-mbt.test.ts`, `diff-fuzz-mbt.test.ts`, `lean/proofseam/antitheater.lean` | Deduplicate report rendering and delegate diff classification directly to Lean core |
| `packages/core/src/witness/driver.lean` | 1 | 1,500 | 1,497 | `lean:check` elaboration, `lean/proofseam/witnesssound.lean`, `strengthening.lean` | Split reusable diff/compare lemmas into library modules and shrink IO glue |
| `packages/core/src/realize` | 20 | 8,451 | 8,161 | `diff-fuzz-mbt.test.ts`, `sdf-equiv.test.ts`, `vectors.test.ts`, `rust:check` | Consolidate crate-collection/prep steps and offload parsing to typed upstream schemas |
| `packages/core/src` (shared: `mem`, `bun-runtime`, `index`) | 3 | 383 | 366 | Strict typecheck, semguard layer isolation, `vp exec knip` | Keep shared helpers restricted to allocator/runtime primitives |
| `packages/cli/src` | 17 | 5,937 | 5,793 | `smoke-pack-cli.ts`, `tui-story.test.ts`, strict CLI token/schema validation | Keep CLI as a thin composition root over `@proofseam/core`; trim non-gate TUI/helper surface |
| `rust/proofseam-kcheck-core` | 11 | 6,961 (5,660 prod) | 6,554 (5,338 prod) | `#![no_std]`, `#![forbid(unsafe_code)]`, inline unit tests, `lean/proofseam/kcheck/{conformance,defeq,inductive,level,policy,subst,whnf}.lean` (`whnf.lean` is a model sound against its own `Convertible` relation; finite vectors tie it to the Rust reducer, see [WHNF Vector Boundary](#whnf-vector-boundary)) | All 7 `kcheck` specs imported in `lean/proofseam.lean`; expand Lean-to-Rust differential oracle and trim hot-path duplication |
| `rust/proofseam-kcheck` (CLI binary) | 3 | 1,540 | 1,454 | `#![forbid(unsafe_code)]`, `rust:check`, `rust:test`, strict NDJSON/JSON parsers | Keep CLI strictly as IO/framing shell around `proofseam-kcheck-core` |
| `rust/proofseam-core` | 2 | 394 (194 prod) | 361 (174 prod) | `#![no_std]`, `#![forbid(unsafe_code)]`, `sdf-equiv.test.ts`, `rust:test` | Keep crate limited to formally linked kernels and vector checks |
| `lean/` (specs & proofs, incl. `lean/proofseam.lean`) | 29 | 5,349 | 4,500 | `lean:check` kernel elaboration, `leanchecker`, 467 theorems | Outside runtime TCB for proof checking itself; prune unused lemmas (all 7 `kcheck` specs now imported in `lean/proofseam.lean`) |
| `lean/pbt` & `formal/seam-run.spock` | 2 | 151 | 130 | `lean:check` and `vp exec formal` | Keep model definitions concise and coupled to `specs.json` |

Total runtime-adjacent source at `cd7c445` is `26,487` lines (`25,700` non-blank) in `packages/core/src`, `5,937` lines (`5,793` non-blank) in `packages/cli/src`, and `8,895` lines (`8,369` non-blank; `7,394` pre-`#[cfg(test)]`) in `rust/*/src`.

## Fail-Closed Guarantees

- **No silent status upgrades:** `assumed`, `unverified`, `inconclusive`, and differential-only exports never count as `proven` or `verified`.
- **Receipt provenance binding (`@proofseam/core/contract`):** `VerificationReceipt` accepts optional `provenance` (`ReceiptProvenance`) capturing `gitSha`, `gitDirty`, `cliFlags`, `unitDigest`, and `toolBinaryDigests` (`proofseam-kcheck`, `nanoda`, `con-leche`, `lean`). When present, provenance is canonically folded into `receiptDigest`; when omitted, digests remain backward compatible with prior receipts.
- **Premise vacuity (`@proofseam/core/verifier`):** the driver treats the proposition refuted by a `¬` or `≠` conclusion as the claim and everything before it as premises. For a refuted conjunction or existential it takes each conjunct in turn as the claim and requires the remaining conjuncts to be satisfiable under the ambient premises, so the verdict does not depend on conjunct order. It rejects contradictory premises, refutations of literal `False`, and any `→ False` arrow whose premises are contradictory. It also splits a refuted non-recursive, single-constructor inductive into its fields, through nested fields: `structure … : Prop` and `Nonempty` over packaged data such as `Subtype` or `Sigma`. It drops each field in turn and requires the rest of the refuted claim to be satisfiable. This field check leaves out every ambient premise, proposition or data, that neither the claim nor a premise it depends on mentions, so `a ≠ b → ¬ S` stays accepted when `S` has a field `a = b`, and a field that contradicts only such a premise is not reported. The claim is read as written, before definitions unfold, and the witnesses of its existentials are part of it. An ambient premise that the claim or one of its dependencies does mention is kept: `(h : a ≠ b) → ¬ S h` is rejected when `S h` has the fields `a = b` and `h = h`. A data field that no later field mentions counts as a conjunct unless its type is known to be inhabited, so `¬ Nonempty Empty` is not vacuous. `Iff` and recursive, nested, indexed, or field-free inductives each stay one claim, so contradictory parts inside them are not reported. An exception while splitting a claim, including a timeout while testing whether a split data field is inhabited, aborts the audit. Checked by `vacuity-premise-mbt.test.ts`.
- **Validated elaborator entries (`@proofseam/core/verifier`):** `.olean` entries from well-founded recursion, congruence kinds, `@[ext]`, and `@[simp]` are accepted only when each entry names a matching declaration of the same module. A `@[simp]` entry must name a theorem of that module as its origin. Its proof must be that theorem, or a theorem of the module named `<origin>._simp_*` whose proof term mentions the origin. The driver then rebuilds the entry from the origin theorem with the pinned Lean's own simp preprocessing, and requires the same search keys, universe parameters, proved statement, and `perm`, `post`, `rfl`, and `backwardRfl` flags. This shows that the entry equals one Lean would build now, not that the simp attribute created it: a hand-written `_simp_*` theorem that satisfies every check is accepted. The priority and the global or scoped marker are not checked, and an entry whose helper lemma Lean shared from another declaration is refused. Congruence kinds must also describe the binders and both sides of the congruence theorem they annotate; every unmodelled extension is refused. Checked by `olean-extension-mbt.test.ts`, `simp-entry.mbt.test.ts`, `olean-boundary.mbt.test.ts`, `generated-entry.mbt.test.ts`, `olean-parts.mbt.test.ts`, and `decidable-audit.mbt.test.ts`.
- **Generated matchers and instances (`@proofseam/core/verifier`):** `deriving` switches to a same-constructor matcher at 10 constructors, which adds `matcherLikeExt` and `elabAsElim` entries. Three extensions are checked twice, first against the module's own declarations and then against what the pinned Lean builds. Both checks, and the `@[simp]` rebuild, run on every part of a multipart `.olean`.
  - **`matcherLikeExt`:** the entry must be a safe definition of the module named `<inductive>.match_on_same_ctor.het` with a hygiene scope, where the inductive type belongs to the module.
  - **`elabAsElim`:** the entry must be a constructor eliminator `<constructor>.elim` of the module, or that matcher, with or without `.het`. A user's `@[elab_as_elim]` is refused.
  - **`instanceExtension`:** the entry must be registered globally, not under a scope, have priority `1000`, name a public declaration of the module, and carry that constant as its value. It must be Lean's `SizeOf` instance or a recognized derived instance, or a safe definition whose type ends in `Decidable`, `DecidableEq`, `DecidablePred`, or `DecidableRel`, indexed under `Decidable`. Other hand-written instances are refused, because they can change what notation in a later statement means. Any two `Decidable` values for the same proposition are equal, so these cannot.
  - **Rebuild:** the driver calls Lean's own `mkCasesOnSameCtor` for each matcher and requires equal universe parameters, types, and values for it and its `.het` helper. For each constructor eliminator, and for the inductive type behind each matcher, it adds a renamed copy of the whole inductive block, runs Lean's own `mkCasesOn`, `mkCtorIdx`, and `mkCtorElim` on the copy, and requires equal universe parameters, types, values, and safety for `casesOn`, `ctorIdx`, `ctorElimType`, `ctorElim`, and every constructor's `.elim`. It calls Lean's own `addInstance` for every instance and requires a global registration and equal keys, value, synthesis order, and kind. An error or a missing definition during a rebuild is a refusal.
  - **Limits:** a match shows that the entry equals one Lean would build now, not that `deriving` created it. Comparisons ignore binder names, binder kinds, and reducibility hints. The import inspector for pinned dependencies runs only the first check. `proofseam verify` then runs both on every module in its audit, but statement inspection on its own does not run that audit, so it applies only the first check, and only to pinned dependencies. Instances with another priority, `scoped` or `private` instances, and private inductive types are refused.
- **Source policy, specification definitions, and empty runs (`@proofseam/core/verifier`, `@proofseam/cli`):** see [Lean Source Policy Boundary](#lean-source-policy-boundary). Checked by `lean-options.mbt.test.ts`, `option-scanner.mbt.test.ts`, `name-grammar.mbt.test.ts`, `choice-spec.mbt.test.ts`, `choice-target.mbt.test.ts`, `empty-run.mbt.test.ts`, and `empty-check.mbt.test.ts`.
- **Axiom attribution (`@proofseam/core/verifier`):** the driver computes each declaration's axioms with its own memoized dependency walk, which is part of the TCB. It shares results per inductive block and fails closed on cycles or unknown constants; unsafe and partial constants use `Lean.collectAxioms`. Checked by `axiom-closure-mbt.test.ts`.
- **Measured budget accounting (`@proofseam/core/verifier`):** independent-kernel receipts report only driver-measured `tcbLoc` against `deBruijnBudgetLoc`, and oversized measured TCB fails closed; caller-declared checker `nominalLoc` cannot relax or inflate the budget.
- **External olean reuse (`@proofseam/core/verifier`):** prebuilt dependencies load only from declared roots, as private hashed copies that are inspected, kernel-checked, and pinned. See [External Olean Boundary](#external-olean-boundary). Checked by `olean-deps.mbt.test.ts`, `olean-reuse.mbt.test.ts`, `olean-roots.mbt.test.ts`, and `olean-hostile.mbt.test.ts`; the configurable budget is checked by `closure-budget.mbt.test.ts` and `closure-budget-show.mbt.test.ts`.
- **Meta-programming libraries (`@proofseam/core/verifier`, `@proofseam/cli`):** a library that runs code loads only from a pinned root declared with `--lean-meta-dep`. Its code runs during elaboration but not in the audit, every claim names it, and the kernel checks every proof. See [Meta-Programming Library Boundary](#meta-programming-library-boundary). Checked by `meta-policy.mbt.test.ts`, `meta-inert.mbt.test.ts`, `meta-deps.mbt.test.ts`, `meta-source.mbt.test.ts`, `meta-compare.mbt.test.ts`, `meta-provenance.mbt.test.ts`, and `receipt-reuse.mbt.test.ts`.
- **Bounded workers (`@proofseam/core/verifier`):** each module is elaborated in its own process, and a module with submodules is replayed alone. See [Worker Memory Boundary](#worker-memory-boundary). Checked by `module-workers.mbt.test.ts` and `module-graph.mbt.test.ts`.
- **Minted anti-theater receipts (`@proofseam/core/verifier/anti-theater-mint`):** an `AntiTheaterReceipt` counts as minted only when the verifier derived it from its own sandboxed strict audit, hashed `leanchecker` replay, Assay run, and emitter run. See [Anti-Theater Mint Boundary](#anti-theater-mint-boundary). Checked by `anti-theater-evidence-mbt.test.ts`, `anti-theater-mint-mbt.test.ts`, and `dogfood-mint-mbt.test.ts`.
- **Workflow contract lock (`.github/contract-lock.json`):** `vp exec toolchain guard` and dogfood run `proofseam gate contract-lock` on `.github/workflows/ready.yml`, with the merge-base lock as the base manifest. The lock requires pinned actions, read-only permissions on every job, and the four jobs. It fixes the exact definition of each job, gate step, `lint` and `guard` check, gate script, and gate task. A job's definition includes its exact sequence of steps. The lock also requires that background checks start before they are collected, that no job repeats a step name, that `ready` needs every job and reads its result, that nothing uses `continue-on-error`, and that every checkout uses the head commit. Its `job:` and `step:` entries stand in for condition pins. See [Self-Check Boundary](#self-check-boundary) and [Workflow Pin Boundary](#workflow-pin-boundary). Checked by `contract-lock-self-mbt.test.ts` and `merge-base-mbt.test.ts`.
- **Scoped mutation selection (`.github/scripts/select-shards.ts`):** a pull request runs every break suite whose declared `covers`, break targets, or transitively imported test helpers include a changed file. Imports are read from the head commit, starting at the suite and its declared files, through relative paths and `tsconfig.json` aliases. When several files could match one import, such as `helper.js` beside `helper.ts` or `helper.d.ts`, all of them count as imported. Paths an import could match but that do not exist are watched too, so deleting one of several matches still selects the suite. Only JavaScript, TypeScript, and JSON files are accepted as targets. JSON files are watched but not parsed, since they import nothing. An import that matches any other existing file, including one without an extension, selects every suite, because Node can run it as JavaScript. So does a local import path containing `?`, `#`, `%`, or a backslash, because loaders disagree on which file it names. Only a well-formed package name, with an optional subpath of plain ASCII segments, counts as external. Any other import must start with `./` or `../`, or match a `tsconfig.json` alias, and must match a file here. A symbolic link among the declared files, or among the paths an import could match, selects every suite. A declared path with an empty, `.`, or `..` segment, a backslash, or a control character is refused. Node's own TypeScript and module parsers check each of these files without running it, so a file Node would refuse to load counts as unparsable, including enums and JSX. V8 reports the static imports. For each textual `import(` or `require(`, V8 also decides whether it is code or part of a string, comment, or regular expression, and one in code must name its target with a plain string. Optional calls (`require?.(`) are read the same way, and any other use of `require` or `createRequire` in code selects every suite, as does a name in code that spells an ASCII character with a `\u` escape. Loaders reached through a computed string, such as `module["require"]` or `eval`, are not detected. Type-only imports, which Node strips, are read from the original text, and one whose target cannot be determined selects every suite. V8 decodes escapes in every quoted target. JavaScript files go to the module parser unmodified, so TypeScript syntax in one is refused. In a TypeScript file, a type annotation that Node strips without complaint is not checked further. They are not followed into `packages/*/src`: a production file selects only the suites that name it in `covers` or a break, so a suite that merely imports it is not selected. An import in a suite or helper that cannot be read, parsed, or resolved selects every suite. Files a suite reaches only by path at run time, such as fixtures, Lean sources, and spawned scripts, still need a `covers` entry. Checked by `select-shards-mbt.test.ts`, `select-shards-imports-mbt.test.ts`, and `select-shards-git-mbt.test.ts`.
- **Lean statement immutability (`lean/statement-baseline.json`):** the baseline records a digest of every theorem in `lean/proofseam` that covers its statement and the definitions it depends on. Dogfood requires it to match the verified receipts, their sources, and the pinned toolchain through `proofseam gate immutability`, and to keep every statement recorded at the merge base. Modules whose entry differs from the merge base are elaborated again, so an edited entry must match what Lean reports. See [Self-Check Boundary](#self-check-boundary). Checked by `dogfood-statements-mbt.test.ts` and `merge-base-mbt.test.ts`.
- **Dogfood receipt authentication:** every kernel receipt is signed with a random key made for that run, stored through `proofseam cache put`, and read back through `proofseam cache get`. Later stages use only the receipts that were read back. Each one must also be refused under a different key. Checked by `dogfood-seal-mbt.test.ts`.
- **Lake dependency fixture (`packages/cli/fixtures/lake`):** dogfood builds two multi-module Lake packages and verifies one against the pinned `.olean` files of the other. One module, `app/fixture/patterns.lean`, must verify with `autoImplicit false`, `maxHeartbeats` and `maxRecDepth` within their bounds, `@[simp]` lemmas used in the same module, derived `DecidableEq` on a type with at least 10 constructors, a `Decidable` instance, a `noncomputable` definition by `Classical.choice`, and a proof that names an inaccessible hypothesis with `rename_i`; dogfood fails if one of these is removed from its source. It must refuse an unpinned root, a rebuilt dependency with different contents, a weakened or dropped theorem, and `maxHeartbeats 0`. The Lake stage starts only after every anti-theater receipt is minted. The fixture samples these patterns; it does not show that every Lean project using them is accepted. Checked by `dogfood-lake-mbt.test.ts`.
- **Base comparison (`@proofseam/core/verifier`, `@proofseam/cli`):** base and head must state every claimed theorem across the import closure, and a raised budget, changed dependency set, gained premise, or dropped forbidden name is refused. See [Base Comparison Boundary](#base-comparison-boundary). Checked by `immutability-scope.mbt.test.ts`, `statement-closure.mbt.test.ts`, and `base-statements.mbt.test.ts`.
- **Comparison reporting (`@proofseam/core/verifier`):** a refused theorem is never also reported as preserved, and has one violation per code. Checked by `immutability-report.mbt.test.ts`.
- **Source scan (`@proofseam/core/witness`, `@proofseam/cli`):** the listed nondeterministic sources are reported through the forms that section names, and globs that select nothing are refused. See [Source Scan Boundary](#source-scan-boundary). Checked by `nondeterminism.mbt.test.ts`, `source-glob.mbt.test.ts`, and `analyze-scope.mbt.test.ts`.
- **Premises and forbidden declarations (`@proofseam/core/verifier`):** claims list the premises each theorem still assumes, and `--forbid-decl` refuses any theorem that reaches a named declaration. The dependency walk and the premise rows are part of the TCB. See [Premise and Forbidden-Declaration Boundary](#premise-and-forbidden-declaration-boundary). Checked by `premise-enumeration.mbt.test.ts`, `receipt-premises.mbt.test.ts`, `forbidden-closure.mbt.test.ts`, `forbidden-seam.mbt.test.ts`, and `audit-rows.mbt.test.ts`.
- **Assay dependency options (`@proofseam/core/verifier`):** the Assay gate refuses external modules, and refuses supplied external dependency options even when no module imports them. Checked by `assay-external-flags-mbt.test.ts`.
- **Executable identity (`@proofseam/core/verifier`, `@proofseam/core/witness`, `@proofseam/core/realize`):** on Linux under `bwrap`, the main executable of each sandboxed verifier command, zygote worker, sandboxed witness command, and realize command runs from the exact bytes that were read and hashed, and one that no longer matches its pinned digest is refused. Lean driver compilation, unsandboxed verifier runs, and macOS are not covered. See [Executable TOCTOU Boundary](#executable-toctou-boundary). Checked by `executable-toctou.mbt.test.ts`, `executable-identity-mbt.test.ts`, `staged-exec.mbt.test.ts`, `zygote-staging.mbt.test.ts`, `witness-staging.mbt.test.ts`, and `proc-staging.mbt.test.ts`.
- **Receipt authentication (`@proofseam/core/verifier`, `@proofseam/cli`):** the independent-kernel backend derives its receipt with `deriveReceipt`. With `receiptHmacKey` set, the Lean host signs the audited parent, the backend refuses a parent whose tag is missing, malformed, or wrong, and the derived receipt is signed again; a blank key is refused. Without a key, the parent's tag is dropped and never copied. `proofseam watch` shows a cached hit only for an entry that `proofseam cache get` accepts, so with `PROOFSEAM_RECEIPT_HMAC_KEY` set an unauthenticated entry shows as a miss. A tag proves only that its signer held the key. The backend takes its key from its caller, not from that variable. Checked by `receipt-hmac.mbt.test.ts`, `independent-kernel-receipt.mbt.test.ts`, `independent-kernel-signing.mbt.test.ts`, `cache-hmac.mbt.test.ts`, and `watch-cache-hmac.mbt.test.ts`.
- **Uncovered-export & sealed-manifest gates (`@proofseam/core/realize`, `@proofseam/core/contract`):** Reports exported Rust functions without a backing theorem (`uncoveredFunctions`, failing closed under `strict` coverage policy), seals `AssumptionsLedger` records with SHA-256 `ledgerDigest` checks, and seals `AssuranceManifest` records with SHA-256 `manifestDigest` checks that incorporate `ledgerDigest`, so assumed or uncovered surfaces cannot pass as theorem-backed proofs.
- **Pure kcheck-core realization (`packages/core/scripts/kcheck-optimize-gate/realize.ts`, `llbc.ts`):** `kcheck-self-check` rejects `level.rs`, `policy.rs`, or `nat.rs` if a module is missing or unparsable, uses an impure construct, depends on anything beyond `limits` and `table`, or has a function the contract does not list. `kcheck:optimize-gate --realize` and the scheduled `rust-realize-kcheck.test.ts` also require Charon to extract every listed function body, Aeneas to translate the `translated` subset, only disclosed external axioms, and a clean Lean elaboration. A missing toolchain fails the gate, and fails the scheduled test whenever `PROOFSEAM_AENEAS_CACHE` is set, as it is in that workflow; elsewhere the test expects `unavailable`, never a pass. Functions are keyed by module, implementing type or trait, and name, and a repeated key fails. The whole LLBC document is checked against one schema, which rejects unknown, missing, and extra keys everywhere except inside compiler attributes and target information; those two hold free-form data and may not contain a shared definition or reference. Each LLBC body must use only the variant tags and payload shapes the gate lists from the pinned Charon AST, with no missing or extra keys, for types, constants, trait references, places, operands, statements, and terminators; a variant the gate does not list fails, and local, block, branch, and loop indices must be in range. A shared definition counts only once it has been checked at a schema position that expects its category (span, type, constant, trait reference, impl header, item name, size expression, or inhabitedness predicate). References resolve only to earlier definitions of the same category, and defining one identifier twice in a category fails. Each body must also match its source function by path, file, span, and text, and the parameter count read from the Rust source must equal both the LLBC signature arity and the body arity; each Lean definition must match by declared name, Rust path, file, and span while only the crate namespace is open. Every `namespace`, `section`, and `mutual` must be closed by the end of the file, except the two unnamed file-level sections Aeneas opens before the crate namespace (`@[expose] public section`, then `noncomputable section`), which must be present and still open. Comments, strings, character literals, and `«…»` identifiers are masked before scopes are read, and an escaped scope name fails. Both inventories are reconciled in both directions, so extra, stale, or duplicate items also fail. Functions listed as `extractedOnly` have no Lean translation, and no equivalence theorem is claimed for either list. Checked by `kcheck-realize-mbt.test.ts`.
- **Workflow step order (`@proofseam/core/contract`):** a locked step sequence fails when a step is missing, repeated, or out of order, and a base manifest rejects dropping or weakening one. See [Workflow Step Order Boundary](#workflow-step-order-boundary). Checked by `step-order.mbt.test.ts`.
- **Realize pins and vectors (`@proofseam/core/realize`):** supplied pins match exactly, and a verification without vectors must say so in the request. See [Realize Pin and Vector Boundary](#realize-pin-and-vector-boundary).
- **Manifest-pinned toolchains:** Exact toolchain and package pins live solely in `package.json`, `.node-version`, `rust-toolchain.toml`, `rust/Cargo.toml`, `lean/lean-toolchain`, and `lean/lakefile.toml`.

See [SECURITY.md](SECURITY.md) for vulnerability reporting.
