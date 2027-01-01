# Runtime and Source Trust Boundaries

Companion reference to [SECURITY.md](../../../../SECURITY.md).

## Executable TOCTOU Boundary

A time-of-check to time-of-use (TOCTOU) swap replaces an executable after it is hashed and before it is executed. `resolveExecutableIdentity` canonicalizes the path, opens it with `O_NOFOLLOW`, hashes the bytes, and pins that digest to the path for the life of the process. The witness runner and realize runner apply the same rules through `packages/core/src/staged-exec.ts`. What happens next depends on how the command runs.

**Closed on Linux under `bwrap`**, for the main executable of every command built by `buildSandboxInvocation`, every command the witness runs in its sandbox, and every command the realize runner starts:

- Immediately before spawning, the runner reopens the executable with `O_NOFOLLOW`, reads it once into memory, and compares the digest of that buffer to the pin. When the realize runner resolves a command at launch, that same read sets the pin, so there is no earlier digest to compare.
- `bwrap` receives that same buffer through an inherited descriptor (`--ro-bind-data`) and mounts it read-only at the resolved path. The host file is not read again.
- Directories between a bound root and the executable are rebuilt on the sandbox's private root, which is then remounted read-only, or on its private `/tmp`. Neither is reachable through host paths. Replacing the host file or a parent directory after sandbox entry therefore cannot detach the staged copy.
- An executable that is missing, unreadable, not a regular file, not executable, or different from its pin is refused before anything is spawned.
- Symbolic links: `buildSandboxInvocation` commands must already name the resolved path, and a link there is refused. The witness and realize runners accept a link, follow it to its target, and stage the target. In every runner, a pinned path that is later replaced by a link is refused, even if the link leads to identical bytes, unless the command is resolved again. Until the command is resolved again, the witness and realize runners also refuse one given as a link that was itself resolved and now leads elsewhere; `buildSandboxInvocation` commands keep only the resolved path, so redirecting such a link has no effect on them and the pinned target still runs.
- Commands that were never resolved: `buildSandboxInvocation` and the witness refuse them, and also refuse an executable inside their shared stage directory. The realize runner instead resolves such a command at first use and holds later launches to that identity; it has no stage directory check.
- The realize runner sends its mount options through a second inherited descriptor (`--args`) as NUL-terminated strings, and refuses an option that contains NUL. `bwrap` counts these toward the same 9,000-argument limit as the command line. When crowded directories would exceed it, `bwrap` starts without the symbolic links for their unmentioned entries and waits for the executable's bytes. The runner adds the links to the private view through `/proc`, then sends the bytes. Only then is the view remounted read-only. If the links are incomplete, `bwrap` exits before running anything. A command that still exceeds the limit is refused.
- The realize runner withholds the executable's bytes (descriptor 3) as a release barrier. It sends them only after a marker directory appears in the private view. `bwrap` creates the marker after it has bound the host entries around the command. When the command is below a system directory (`/usr`, `/lib`, `/lib64`, `/bin`, `/sbin`), the bind of that directory comes after the marker and is not covered by it, except in a crowded launch, where the marker follows every host bind. In each case `bwrap` cannot mount or start the command without those bytes, so a `bwrap` that exits before the release never ran it.
- `bwrap` checks that a host entry exists before it mounts it, so an unrelated process that deletes a sibling in between makes setup fail. The realize runner launches again only when all of these hold: it released nothing, because `bwrap` never reported its process or stopped before the marker appeared; it saw `bwrap` exit; and it read a status report (`--json-status-fd`) that is empty or names only the child process. It launches at most 9 times, and every launch must stage the identity of the first. After the bytes are released it never launches again, so a command runs at most once.
- Every other setup failure is reported as a spawn failure, never as the command's exit code: a bind that fails after the release, a view that is not ready within 10 seconds, a `bwrap` whose exit was not seen, a malformed or contradictory status report, or relaunches that ran out. A finished command's exit code is accepted only when the status report confirms the same code.
- `/proc/<pid>/root` is the exception to the private view being out of reach: until setup ends, a process of the same user can change the view through it. Such processes are trusted, because they can also enter the sandbox's namespaces and change a sealed view.
- An invocation started without its descriptor fails, and a `bwrap` that cannot stage executables fails the `strict` preflight.
- Compiled Lean drivers are pinned when they are built, so a cached driver that is swapped later is refused. Each verifier driver compiles into its own per-driver directory rather than a shared cache directory.
- The witness re-resolves `lean` and `lake` for each run, and refuses a changed `lake` or cached driver instead of continuing with fallback dependencies. On Linux under `bwrap`, the witness sandbox omits `~/.cache/proofseam-witness` from read-only directory binds: direct driver runs mount the pinned driver through `--ro-bind-data`, while Lake-mediated dependency queries stage `lake` through `--ro-bind-data` and bind only the single verified driver binary read-only (it remains a child executable read from the host, as noted below), avoiding both sibling exposure and sibling-deletion races against concurrent driver-build locks and scratch directories.
- The realize runner pins a tool when its toolchain is probed, or else at first use. Trace commands are resolved again at each launch, from the same read that is staged, so a rebuilt program runs. On Linux a missing or unusable `/usr/bin/bwrap` fails the command; there is no unstaged fallback.

**Still trusted on Linux under `bwrap`:**

- The pin is the most recent resolution in the process, not a known-good digest. A swap before resolution, or before a later re-resolution, is not detected.
- Only the main executable is staged. Shared libraries, including the Lean kernel code in the toolchain's `lib` directory, as well as the ELF loader, script interpreters, toolchain `.olean` files, and any child executables are read from the host. Child executables include the compiler behind a `cargo` or `elan` proxy, the driver that Charon starts, and the witness driver when `lake` starts it. A script passed as an argument, such as a TypeScript realization, is not staged either.
- The witness driver cache under `~/.cache/proofseam-witness` outlives the process. A driver already on disk is pinned as found, without a link to the build that produced it.
- This repository's Lean test suites compile through `packages/core/src/verifier/lean-services.fake.ts`, which keeps driver C files and binaries between test processes in a `0700` directory under the temporary directory. An entry is reused only for the same toolchain files, command line, environment, and source, where the source root, input, output, and `LEAN_PATH` entries inside the working directory compare by relative path and everything else literally, and only while its bytes match the digest in its name. The verifier still pins and stages the copy it receives. The shipped packages never read this directory, and `driver-cache.mbt.test.ts` and `executable-toctou.mbt.test.ts` compile without it. Checked by `lean-services.mbt.test.ts`.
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
- A receipt records its verification policy: the closure LOC budget, declared `leanDeps` with pins and meta flags, the requested sandbox mode, allowed axioms, and the vacuity mode. One `policyDigest` covers all five, the receipt digest and HMAC cover it, and a receipt whose digest or budget disagrees with its policy is invalid.
- A head policy may not be weaker than the base (`policy-weakened`): a lower sandbox or vacuity mode, a newly allowed axiom, or a dependency root that is new or has another pin. A receipt on either side without a policy is refused, even when neither has one, so a base receipt written before policies existed must be regenerated on the base revision. An added module needs one base receipt that alone permits its whole policy, including its budget; allowances from different base receipts are never combined.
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

The JavaScript and TypeScript walker classifies each visited node as handled, traversable or inert. The source scan reports an unclassified or ambiguously classified node as `PROOFSEAM_ANALYZER_REFUSAL` with `[unhandled-ast-node]` at its location. A baseline cannot suppress it. Module extraction treats the node as a possible dynamic import, and the TypeScript profile reports unsupported syntax.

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
- Files that the parser cannot recover from produce no nondeterminism findings. The obligation analysis reports the parse error separately.

**Scope:**

- `--include` and `--exclude`, each repeatable, or `witness.include` and `witness.exclude` in `proofseam.json`, limit the scan. A flag replaces the config list of the same name. `proofseam check` applies the config lists; `proofseam witness analyze` uses only its own flags. Without either, every source file is scanned.
- Globs are relative to `--cwd` and match the whole path, including dotfiles. `*` and `?` stay within a path segment and `**` spans any number of segments. Absolute paths, `..`, backslashes, empty or `.` segments, brackets, braces, negation, and `**` inside a segment are refused.
- An include glob that matches no source file is refused, and so is a combination that leaves no file to scan. Both exit `1` before any fix or baseline is written, and there is no option to allow them.
- Findings, globs, and baseline entries all use `/`, on Windows too. On Windows, a stored baseline entry with backslashes counts as the same file, and the next update rewrites it with `/`. Elsewhere a backslash is part of the file name and stays as it is.
- A scoped run neither resolves nor removes baseline entries outside its scope. JSON and text output both state the scope and how many files it covered, with or without findings, in `analyze`, `witness analyze`, and the witness tier of `check`.
- A `proofseam.json` that does not decode, or that repeats a key in any object, fails `analyze` and `check` with exit `1`.
- `analyze`, and the witness tier of `check`, refuse a source or math file that is a symlink to a target outside `--cwd`, even when a glob excludes it. They resolve links before reading, so a link swapped in between is not detected. `proofseam witness analyze` run directly refuses only symlinked directories.
- Narrowing the scope hides findings, so review a change to these lists like a change to the baseline. This repository’s seam scan requires no baseline, no include list and exactly one exclusion, `examples/quickstart/src/risky.ts`. Dogfood checks that file separately for the single expected `Date.now()` finding.
