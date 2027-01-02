export const ANALYZE_USAGE = `proofseam analyze [--cwd DIR] [--lang ts|rust|auto] [--include GLOB]... [--exclude GLOB]... [--math-path GLOB]... [--preview] [--fix]
  [--dry-run] [--baseline init|update] [--strict-zero] [--json]
Scan source files for PROOFSEAM_* diagnostics, optionally preview or apply safe
mechanical rewrites (--fix [--dry-run]), or manage the monotonic baseline ratchet
(proofseam-baseline.json).
--lang selects the static analyzer tier: ts (default, JS/TS and Lean), rust (std Rust crates
skipping target/, detecting HashMap/HashSet nondeterminism, wall-clock/OS RNG, float equality/NaN,
and global mutable state), or auto (scans JS/TS, Lean, and Rust together).
--include and --exclude take globs relative to DIR: * and ? stay inside one path segment,
** spans any number of segments. Each flag replaces witness.include or witness.exclude from
proofseam.json. An include glob that matches no source file, or globs that leave none, exit 1.
--math-path declares money/risk math globs (or witness.mathPaths in proofseam.json) checked
by the fail-closed AST Zero-Magic-Constant Formula Gate (TypeScript/JS and Rust).
witness.governedConfigModules and witness.liveStateCalls name the modules and calls that prove
a config or chain-state value. An imported or unresolved config name without that proof is refused.
A scoped run keeps baseline entries outside the scope.
--strict-zero requires version 1, explicit gate mode and only additive settings supported by this command.
It scans with --lang auto and refuses baseline entries, --math-path,
conflicting flags (--preview, --fix, --dry-run, --baseline, --include, --exclude), any finding,
or any incomplete or empty scan.
--dry-run requires --fix. --preview and --baseline init|update are mutually exclusive.
--fix and --baseline init|update are mutually exclusive.
Exit 0 on clean/preview/updated baseline, 1 on usage, IO, or schema error, 2 on findings or regression.`;

export const MCP_USAGE = `proofseam mcp
Run the Proofseam MCP JSON-RPC 2.0 diagnostics server over stdio.
Exposes tools: proofseam_explain, proofseam_analyze, proofseam_coverage, proofseam_gate_boundary, audit_assumptions, spec_audit.
Exit 0 on clean EOF, 1 on usage or transport error.`;

export const CHECK_USAGE = `proofseam check [--cwd DIR] [--config PATH] [--check-emitters] [--assay DEF]...
  [--assay-samples N] [--audit-timeout-ms MS] [--strict-zero] [--json] [--tui]
Runs formal, witness, realize, and verifier tiers that are enabled for DIR,
plus gates, contractLocks, and traceChecks declared in proofseam.json.
verifier.leanRoots in proofseam.json lists the Lake projects to verify (default ["lean"]).
verifier.antiTheater lists bindings whose anti-theater receipts are minted and validated each run.
Assay flags apply to every listed project. A verifier block whose lakefile.toml is missing fails.
witness.mathPaths adds the Zero-Magic-Constant Formula Gate of proofseam analyze to the witness tier.
realize.check "verify" adds a full crate realization of each crate's request to the static audit.
--audit-timeout-ms MS overrides the per-step timeout (1..3600000 ms).
--check-emitters and --assay DEF enforce sandboxed Assay definition-hole gates on the verifier tier.
--check-emitters covers every library root and each local module it imports.
Assay flags fail closed when a Lean root has no lakefile.toml or when --assay-samples has no active Assay flag.
--strict-zero requires version 1, explicit gate mode and only additive settings supported by this command.
It always runs witness with --lang auto and refuses baseline entries, --tui, any finding,
or any incomplete or empty scan.
--tui opens the interactive terminal UI only when stdout is a TTY and --json is absent.
Exit 0 when every enabled tier passes, 1 on usage or config error, 2 on a failed tier or when no tier ran.`;

export const WATCH_USAGE = `proofseam watch [--cwd DIR] [--config PATH] [--cache-dir DIR] [--json]
Watches DIR and opens the interactive terminal UI when stdout is a TTY and --json is absent.
In non-TTY or --json mode, runs a single check snapshot and exits fail-closed (0 pass, 1 error, 2 fail).`;

export const VERIFY_USAGE = `proofseam verify MODULE [--project DIR] [--source PATH] [--cwd DIR]
  [--sandbox strict|auto|off] [--spec-hash HASH] [--base-receipt PATH]
  [--base-statements PATH] [--closure-digest HASH] [--patch-digest HASH]
  [--forbid-decl NAME]... [--show] [--theorem NAME]...
  [--assay DEF]... [--check-emitters] [--assay-samples N] [--audit-timeout-ms MS] [--allow-empty]
  [--anti-theater BINDING] [--json]
MODULE is a dotted Lean module name inside --project (default lean).
--source defaults to PROJECT/MODULE.lean; --spec-hash pins the closure hash.
--base-receipt diffs the verified head receipt against a base VerificationReceipt fail-closed.
It refuses a raised closure LOC budget, a weaker recorded verification policy, a changed set of
reused .olean files, a new premise, and a --forbid-decl name that the base receipt records but the head run omits.
--base-statements takes the --show --json report of the base revision, which covers the
theorems of every imported project module and reused dependency.
--forbid-decl NAME refuses the run when any audited theorem depends on NAME through its
statement, its proof, or anything they use. A name that is not in the closure is refused.
With --show it only binds NAME into the spec hash, so that base statements match their receipt.
--show bypasses all caches (cacheBypassed: true, cacheHits: 0) and prints the
zero-cache kernel-elaborated transitive closure for every public theorem of MODULE and the
modules it imports, or only for --theorem NAME in MODULE.
--assay DEF and --check-emitters run sandboxed Assay definition-hole checks on executable Lean defs.
--check-emitters discovers emitters in MODULE via Lean metadata; use proofseam check to cover imported modules.
--assay-samples N requires --assay or --check-emitters.
--anti-theater BINDING mints and validates an anti-theater receipt for MODULE. BINDING is a JSON
file inside --cwd with moduleName, target, theorem, entry, seed, and artifactPath (relative to --cwd).
The mint fixes its own policy, so it takes only --project, --cwd, --spec-hash, and --json.
--base-receipt cannot be combined with --assay or --check-emitters; run them separately.
The first Assay run from an npm install builds the pinned Assay libraries with lake and git,
then caches them under XDG_CACHE_HOME (default ~/.cache) in proofseam/assay.
--json prints refusals with exit 2 as JSON on stdout; usage errors stay text on stderr.
A run that audits 0 theorems is refused unless --allow-empty is given; --show always refuses it.
Exit 0 on a kernel-checked accepted result, 1 on usage error, 2 on rejection, an empty run, or Assay refusal.`;

export const LOCK_USAGE = `proofseam lock [WORKFLOW]... [--script NAME]... [--governance PATH]... [--manifest PATH] [--cwd DIR] [--allow-continue-on-error] [--json]
proofseam lock --update [WORKFLOW]... [--script NAME]... [--governance PATH]... [--replace ID]... [--observed PATH] [--manifest PATH] [--cwd DIR] [--allow-continue-on-error] [--json]
proofseam lock --check [--base-manifest PATH] [--observed PATH] [--manifest PATH] [--cwd DIR] [--json]
Writes, updates, or checks a contract-lock manifest (default DIR/.github/contract-lock.json).
Without WORKFLOW, a new manifest locks every file in DIR/.github/workflows. Paths are relative to DIR.
Each lock pins the triggers, env, defaults, jobs, conditions, and local actions of the workflow.
--script NAME also locks a package.json script. --check and --update observe script locks themselves.
--governance PATH locks a repo-confined governance file by lowercase 64-hex SHA-256 digest.
--observed PATH supplies observations for other invariants, as in proofseam gate contract-lock.
--update adds entries and missing pins. With --governance or --replace governance:PATH, pass the workflow
path to add its first pins. Other unpinned workflows are skipped and reported.
--replace ID replaces an existing workflow rule or script lock. Use --replace governance:PATH to refresh
a governance digest. Other invariants with that ID are never replaced.
--allow-continue-on-error pins continue-on-error where a workflow uses it; otherwise it is refused.
A workflow is refused when the finished lock would not accept it, for example a job without permissions.
Exit 0 when the lock is written or holds, 1 on usage or IO error, 2 on refusal.`;
