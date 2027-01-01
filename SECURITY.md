# Security Policy and Trust Model

## Reporting vulnerabilities

Report suspected vulnerabilities privately through GitHub Security Advisories for `birbprophet/proofseam`. Do not open a public issue for an unremediated vulnerability.

Include the affected commit, input artifacts or minimal reproducer, execution environment, expected and actual behavior, impact, and whether untrusted proof inputs or generated code ran. Coordinate public disclosure with the maintainers so users have a fix or mitigation first.

## Scope

This policy covers Proofseam's verifier, witness, realization, receipt, CLI, and MCP surfaces. Vulnerabilities in third-party tools should also be reported upstream; report them here as well when Proofseam's integration changes their impact.

## Trust model

Proofseam treats input specifications, external provers, extraction tools, solver output, and AI-generated scaffolding as untrusted evidence producers. They can propose proofs, witnesses, realizations, or counterexamples, but they do not become trust roots.

The soundness boundary is kernel replay of canonical Lean specifications under the pinned toolchain, combined with operating-system process and filesystem sandboxing for untrusted execution. Independent kernels, Z3, Charon/Aeneas, WASM runtimes, and repository-local checkers add cross-checking evidence; a result they emit is still marked according to what the trusted replay actually establishes.

Receipts use the status vocabulary of `@proofseam/core/contract`. Each verifier claim in a `VerificationReceipt` carries a `SurfaceStatus` of `proven`, `assumed`, `unverified`, or `inconclusive`. The sealed `AssuranceManifest` and its `AssumptionsLedger` carry an `AssuranceStatus` of `verified`, `assumed`, or `inconclusive`. The manifest schema admits `verified` only with at least one theorem, artifact, and differential vector plus a sealed `verified` assumptions ledger (with closed `trustClosure` when a `trustGraph` is attached); when a receipt is supplied, every theorem must also be backed by a `proven` claim, and `assumed`, `unverified`, and `inconclusive` claims never count toward it. The anti-theater gate (`acceptAntiTheaterReceipt`) accepts only when all eight checks pass. A tool crash, missing dependency, timeout, sandbox escape attempt, malformed artifact, or unresolved specification diff must fail closed rather than upgrade a claim.

Run untrusted specifications, proof scripts, extracted code, and generated scaffolding only inside the repository's sandboxed verification paths. Never grant them persistent credentials, network access, or write access outside their run-owned workspace.

Proofseam separates untrusted evidence producers (specifications, provers, extractors, solvers, and AI scaffolds) from trusted verification roots. Every claim uses the fail-closed status vocabulary of `@proofseam/core/contract`: verifier claims report `proven`, `assumed`, `unverified`, or `inconclusive`; sealed manifests and assumptions ledgers report `verified`, `assumed`, or `inconclusive`. A missing dependency, timeout, crash, sandbox failure, or unresolved diff fails closed and never upgrades a claim.

## Checked vs. Assumed Layers

| Layer | Owning surface | Checked by Proofseam | Assumed in TCB |
| --- | --- | --- | --- |
| **Lean 4 kernel** | `@proofseam/core/verifier`, `lean:check` | Type-checks compiled `.olean` artifacts under the pinned `lean/lean-toolchain` and `leanchecker`; audits imports, opaque declarations, proof-zone rules, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and the closure LOC budget (`2,200` by default, or an explicit `--max-tcb-loc`) against driver-measured LOC of rebuilt sources. | Soundness of the pinned Lean 4 kernel implementation, consistency of standard Lean axioms, and correct host CPU/OS execution of the kernel binary. |
| **Independent kernel quorum** | `@proofseam/core/contract`, `@proofseam/core/verifier` | Evaluates quorum policy, unanimous multi-kernel verdicts, spec-hash and toolchain bindings, multi-stage checks (`evaluateKernelQuorum`), and measured in-repo TCB LOC against the `<= 2,200` de Bruijn budget. Keeps `receipt.tcbLoc` equal to the driver-measured `tcbLoc` and records optional caller-attested checker `nominalLoc` values separately in claim evidence. | Soundness and implementation independence of external kernels (`nanoda_bin`, `con-leche`/`con-ron`) and `proofseam-kcheck` (run with `--strict-axioms` plus `--allow-axiom` for each permitted standard axiom) configured behind the `independent-kernel` backend (`makeIndependentKernelVerifierLayer`); external checker source size is not measured by Proofseam or bounded by the de Bruijn budget, so `nominalLoc` is a nominal policy input only. |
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
| `proofseam gate` | Fail-closed schema and policy evaluation for `anti-theater`, `transcript`, `quorum`, `boundary`, `contract-lock`, `coverage-drop`, `planted-fault`, `zero-magic-constant`, and `stateful-drift` inputs with deterministic exit codes (`0` accepted/sealed, `1` usage/IO/schema/infra error, `2` refusal/violation/`VACUOUS_CHECK`, `3` `BOUNDARY_CHANGE`); `--known-violations` pins reproducing waivers and flags stale entries. | Fresh re-elaboration or re-execution of proofs not backed by verified receipts; independence or soundness of external quorum attestations beyond policy/digest checks; elimination of waived findings under `--known-violations`; semantic approval of `BOUNDARY_CHANGE` verdicts. |
| `proofseam lock` | Writes, updates, or checks a `contract-lock` manifest for workflows, package scripts and governance files. It checks the manifest against the files on disk before writing. A governance update preserves unrelated workflow rules and invariants. Replacing a workflow rule or package script requires naming its ID with `--replace`. An update can also add pins to a previously unpinned workflow rule. Changing a locked file digest requires `--replace governance:PATH`. It refuses to update a lock whose other invariants have no observation. Exit `0` written or holds, `1` usage/IO error, `2` refusal, including a missing manifest during `--check`. | Whether the locked workflow tests anything useful, or whether a `--replace` was approved. See [Workflow Pin Boundary](#workflow-pin-boundary). |
| `proofseam-kcheck` | `#![no_std]`, `#![forbid(unsafe_code)]` Rust core checking Lean declarations by normalization by evaluation (NbE). The CLI reads NDJSON and applies axiom policy (`--strict-axioms`, `--allow-axiom`). See [Kernel Stream Boundary](#kernel-stream-boundary) and [WHNF Vector Boundary](#whnf-vector-boundary). | Full replacement of the pinned Lean 4 kernel; end-to-end equivalence between Rust implementation and Lean specification beyond the imported spec modules; soundness of custom axioms passed via `--allow-axiom`; provenance of the caller-supplied NDJSON stream. |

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
- `proofseam lock --update --replace` can pin the current contents of a named entry. Only a check against a trusted base manifest shows that a lock was not loosened.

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

## Detailed Trust Boundaries and Guarantees

Detailed trust-boundary specifications and fail-closed guarantees are maintained alongside this policy:

- [Runtime and Source Trust Boundaries](apps/web/public/security/runtime-boundaries.md): Executable TOCTOU, External Olean, Meta-Programming Library, Worker Memory, Rust Crate Policy, Base Comparison, and Source Scan boundaries.
- [Verification, Mint, and Kernel Trust Boundaries](apps/web/public/security/verification-boundaries.md): Formula Gate, Premise and Forbidden-Declaration, Lean Source Policy, Anti-Theater Mint, Assay Libraries From npm, Realize Pin and Vector, Self-Check, Kernel Stream, WHNF Vector, and Measured TCB LOC.
- [Fail-Closed Guarantees](apps/web/public/security/fail-closed-guarantees.md): Complete inventory of fail-closed checks and refusal invariants.
