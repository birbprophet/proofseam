import * as fs from "node:fs";
import * as path from "node:path";

import { NodeTerminal } from "@effect/platform-node";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Mint from "@proofseam/core/verifier/anti-theater-mint";
import * as VG from "@proofseam/core/verifier/vacuity-gate";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import type { CliError } from "effect/cli";
import * as Ctx from "effect/Context";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import type { FileSystem } from "effect/FileSystem";
import * as Layer from "effect/Layer";
import type { Path } from "effect/Path";
import type { ChildProcessSpawner } from "effect/process/ChildProcessSpawner";
import * as D from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Sink from "effect/Sink";
import * as Stdio from "effect/Stdio";
import * as Stream from "effect/Stream";
import * as T from "effect/String";

export type CliServices = ChildProcessSpawner | FileSystem | Path;
export const CLI_VERSION = "1.6.0";
export const STRICT = { onExcessProperty: "error" } as const;
export const UNPINNED = "unpinned";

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
export const GATE_USAGE = `proofseam gate anti-theater|transcript|quorum|boundary [INPUT] [--input PATH] [--json]
proofseam gate immutability [INPUT] [--base-receipt PATH --head-receipt PATH] [--base-statements PATH] [--head-statements PATH] [--closure-digest HASH] [--patch-digest HASH] [--json]
proofseam gate contract-lock [INPUT] [--manifest PATH] [--base-manifest PATH] [--observed PATH] [--cwd DIR] [--json]
proofseam gate coverage-drop [INPUT] [--input PATH] [--json]
proofseam gate seam-manifest [INPUT] [--input PATH | --manifest PATH] [--base-manifest PATH] [--cwd DIR] [--json]
proofseam gate decision-lock [INPUT] [--input PATH | --manifest PATH] [--base-manifest PATH] [--replace ID]... [--cwd DIR] [--json]
proofseam gate planted-fault [INPUT] [--input PATH] [--json]
proofseam gate zero-magic-constant [INPUT] [--input PATH] [--json]
proofseam gate refinement-precondition [INPUT] [--input PATH] [--cwd DIR] [--json]
proofseam gate adversarial-revert-cost [INPUT] [--input PATH] [--cwd DIR] [--json]
proofseam gate host-premise-witness [INPUT] [--input PATH] [--cwd DIR] [--json]
proofseam gate env-binding [INPUT] [--input PATH] [--cwd DIR] [--json]
proofseam gate test-receipt-integrity [INPUT] [--input PATH] [--cwd DIR] [--json]
proofseam gate cache-scope-key [INPUT] [--input PATH] [--cwd DIR] [--json]
proofseam gate config-parity [INPUT] [--input PATH] [--cwd DIR] [--json]
proofseam gate targeted-mutation [INPUT] [--input PATH] [--cwd DIR] [--json]
proofseam gate stateful-drift [INPUT] [--input PATH] [--known-violations FILE] [--json]
coverage-drop takes base and head specs.json manifests with per-file snapshots, and refuses untouched
code that lost its last covering suite or mutation break. The snapshots are trusted as supplied.
seam-manifest takes a seam manifest, the base-revision manifest or a bootstrap reason, and execution evidence.
It reads the named sources under DIR, refuses unwired entrypoints, controls, and parity streams, anything the base
manifest had and the head lost, controls not killed, and Rust/TypeScript vectors that differ or fall below their floor.
--manifest PATH names that same whole input document, not a bare manifest, and cannot be combined with INPUT.
--base-manifest PATH refuses an input that anchors to any other manifest or to a bootstrap; use it in CI.
It runs nothing itself: evidence is trusted as supplied, but only for the exact manifest and sources it names.
decision-lock takes a decision-lock/1 manifest of owner-approved decisions. Each active entry must name an anchor
symbol that is present in its file under DIR, and a bound policy field must exist in its JSON file.
--base-manifest PATH refuses any base entry that the manifest deletes, retires, or changes. --replace ID authorizes
changing or retiring one entry, and only with a new ownerApprovalRef; deletion is never authorized. Use it in CI.
decision-lock exits 0 on acceptance and 1 on refusal, usage, IO, or schema error.
planted-fault takes base and head specs.json manifests and optional signed-off waivers (fault-strength-diff/1), and
refuses a planted fault that was removed, collapsed, or weakened, a removed suite, and a manifest with no faults.
It runs no mutant: it compares the manifests as supplied, so run the mutants separately.
zero-magic-constant runs the fail-closed AST formula gate over declared money/risk math paths (TS/JS and Rust).
refinement-precondition checks formal proof preconditions against concrete runtime entrypoint discharge witnesses,
failing closed on missing, conditional, partial, unverified, deferred, or unmatched checks; --cwd DIR verifies
declared source files on disk with strict UTF-8 and symlink-free path checks and lexical guard symbol presence outside comments and string literals (not full AST/control-flow proof).
adversarial-revert-cost models worker admission, simulation, submission, and settlement (ok: true | false) under a 100% post-simulation revert adversary and mixed fault schedules,
proving bounded cumulative daily cost per identity and bounded global daily budget drain with shortest replayable witness traces; --cwd DIR verifies optional source guard symbols on disk with strict UTF-8 and symlink-free path checks.
host-premise-witness verifies live-chain host/sysvar parameter witnesses with exact rational arithmetic, top-level invariant discharge of completeness premises (without sorry, custom axioms, or cycles), and refinement-target integrity against abstract-state or post-state weakening; --cwd DIR verifies optional Lean source theorem symbols on disk with strict UTF-8 and symlink-free path checks.
env-binding verifies 1-to-1 coverage across worker runtime bindings, stack/IaC definitions, deploy wrapper scripts, and secret-grant static policy,
detecting silent wrapper stripping and enforcing explicit default-off behavior when unset; --cwd DIR verifies optional source files, guard symbols, and shell unset directives on disk with strict UTF-8 and symlink-free path checks.
test-receipt-integrity rejects skipped-only/todo-only/0-assertion "passed" test receipts, weak parser policies, count mismatches, missing required suites, and shared-worker globalThis/process.env/vi.mock mutations lacking active vi.resetModules() and class-matching teardown resets; --cwd DIR scans test source files on disk with strict UTF-8 and symlink-free path checks.
cache-scope-key verifies multi-scope worker cache keys and alert-dedup fingerprints declare every required scope discriminator dynamically, avoid ambiguous/raw concatenation collisions, and separate distinct severity/sign state transitions; --cwd DIR verifies declared source builders and discriminator references on disk with strict UTF-8 and symlink-free path checks.
config-parity verifies cross-language parity of constants, enums, and rule-tables across Lean, Rust, TypeScript, and JSON sources with exact numeric/structural comparison and fail-closed diff diagnostics; --cwd DIR reads declared source files on disk with strict UTF-8 and symlink-free path checks.
targeted-mutation applies AST-safe targeted mutations (mutateFnBody, flipGuard, replaceNumericLiteral, and legacy findReplace) for TypeScript/JS and Rust and enforces distinct-kill attribution (expectedInvariantId/expectedErrorCode), failing closed as WRONG_KILL or MASKED_KILL on unrelated or masking failures; --cwd DIR reads declared source files on disk with strict UTF-8 and symlink-free path checks.
Stateful drift exits 0 sealed, 2 violation or VACUOUS_CHECK, 3 boundary change, 1 infrastructure error.
--known-violations pins reproducing violations and fails stale entries with STALE_KNOWN_VIOLATION.
INPUT is a JSON input file. Use - or omit INPUT to read stdin.
Gate verdicts and IO/schema errors are structured JSON; usage errors are text on stderr. Exit 0 on acceptance, 1 on usage, IO, or schema error, 2 on gate refusal.
Trace seam receipts are gated by proofseam trace-audit --manifest PATH [RECEIPT...].`;

export const LOCK_USAGE = `proofseam lock [WORKFLOW]... [--script NAME]... [--governance PATH]... [--manifest PATH] [--cwd DIR] [--allow-continue-on-error] [--json]
proofseam lock --update [WORKFLOW]... [--script NAME]... [--governance PATH]... [--replace ID]... [--observed PATH] [--manifest PATH] [--cwd DIR] [--allow-continue-on-error] [--json]
proofseam lock --check [--base-manifest PATH] [--observed PATH] [--manifest PATH] [--cwd DIR] [--json]
Writes, updates, or checks a contract-lock manifest (default DIR/.github/contract-lock.json).
Without WORKFLOW, a new manifest locks every file in DIR/.github/workflows. Paths are relative to DIR.
Each lock pins the triggers, env, defaults, jobs, conditions, and local actions of the workflow.
--script NAME also locks a package.json script. --check and --update observe script locks themselves.
--governance PATH locks a repo-confined governance file by lowercase 64-hex SHA-256 digest.
--observed PATH supplies observations for other invariants, as in proofseam gate contract-lock.
--update adds missing pins. With --governance or --replace governance:PATH, only named workflows get new pins.
--update adds entries; it changes an existing workflow, script, or governance entry only when --replace
names its id (governance:PATH for governance files), and never another invariant with that id.
--allow-continue-on-error pins continue-on-error where a workflow uses it; otherwise it is refused.
A workflow is refused when the finished lock would not accept it, for example a job without permissions.
Exit 0 when the lock is written or holds, 1 on usage or IO error, 2 on refusal.`;

export class ProofseamCliError extends S.TaggedError<
  ProofseamCliError,
  { readonly brand: unique symbol }
>()("ProofseamCliError", {
  code: S.Literals([
    "usage",
    "io",
    "config",
    "schema",
    "dag",
    "conflict",
    "encode",
  ]),
  message: S.String,
}) {}
export const fail = (i: {
  readonly code: ProofseamCliError["code"];
  readonly message: string;
}) => ProofseamCliError.make(i);

export const Tier = S.Literals(["formal", "witness", "realize", "verifier"]);
export type Tier = typeof Tier.Type;
export const TIERS: ReadonlyArray<Tier> = [
  "formal",
  "witness",
  "realize",
  "verifier",
];
export const AntiTheaterEvidence = S.Struct({
  receipt: C.VerificationReceipt,
  minted: Mint.MintedAntiTheaterReceipt,
});
export type AntiTheaterEvidence = typeof AntiTheaterEvidence.Type;
export const TierOutcome = S.Struct({
  tier: Tier,
  ok: S.Boolean,
  exitCode: S.Number,
  summary: S.String,
  note: S.optionalKey(S.String),
  report: S.optionalKey(S.Unknown),
  antiTheater: S.optionalKey(S.Array(AntiTheaterEvidence)),
});
export type TierOutcome = typeof TierOutcome.Type;
export const DeclaredCheckKind = S.Literals([
  "gate:boundary",
  "gate:seam-manifest",
  "contract-lock",
  "trace-diff",
  "trace-audit",
]);
export type DeclaredCheckKind = typeof DeclaredCheckKind.Type;
export const DeclaredCheckOutcome = S.Struct({
  kind: DeclaredCheckKind,
  id: S.String,
  ok: S.Boolean,
  exitCode: S.Number,
  summary: S.String,
  report: S.optionalKey(S.Unknown),
});
export type DeclaredCheckOutcome = typeof DeclaredCheckOutcome.Type;
export const CheckReport = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("check"),
  mode: C.ProofseamMode,
  config: S.NullOr(S.String),
  ok: S.Boolean,
  ran: S.Array(Tier),
  skipped: S.Array(Tier),
  tiers: S.Array(TierOutcome),
  checks: S.optionalKey(S.Array(DeclaredCheckOutcome)),
});
export type CheckReport = typeof CheckReport.Type;
export const GateName = S.Literals([
  "anti-theater",
  "transcript",
  "quorum",
  "boundary",
  "stateful-drift",
  "immutability",
  "contract-lock",
  "coverage-drop",
  "seam-manifest",
  "decision-lock",
  "planted-fault",
  "zero-magic-constant",
  "refinement-precondition",
  "adversarial-revert-cost",
  "host-premise-witness",
  "env-binding",
  "test-receipt-integrity",
  "cache-scope-key",
  "config-parity",
  "targeted-mutation",
]);
export type GateName = typeof GateName.Type;
export const GateError = S.Struct({
  code: S.Literals(["io", "schema"]),
  message: S.String,
});
export type GateError = typeof GateError.Type;
export const GateReport = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("gate"),
  gate: GateName,
  ok: S.Boolean,
  verdict: S.NullOr(S.Unknown),
  error: S.NullOr(GateError),
  knownViolations: S.optionalKey(S.Array(C.KnownViolationAnnotation)),
});
export type GateReport = typeof GateReport.Type;

export const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !A.isArray(v);
export const propS = (o: {
  readonly v: unknown;
  readonly k: string;
}): string | null => {
  if (!isRec(o.v)) return null;
  const val = o.v[o.k];
  return typeof val === "string" ? val : null;
};
export const propN = (o: {
  readonly v: unknown;
  readonly k: string;
}): number | null => {
  if (!isRec(o.v)) return null;
  const val = o.v[o.k];
  return typeof val === "number" ? val : null;
};
export const ws = (s: string) => new Set(T.split(" ")(s));
export const isDir = (p: string) =>
  fs.statSync(p, { throwIfNoEntry: false })?.isDirectory() === true;
export const causeMsg = (e: unknown) =>
  e instanceof Error ? e.message : String(e);
export const lineAt = (o: { readonly src: string; readonly off: number }) =>
  T.split("\n")(T.slice(0, o.off)(o.src)).length;
const identOf = (v: unknown) =>
  propS({ v, k: "type" }) === "Identifier" ? propS({ v, k: "name" }) : null;
export const memberChain = (v: unknown): ReadonlyArray<string> | null => {
  const id = identOf(v);
  if (id !== null) return [id];
  if (!isRec(v) || v["type"] !== "MemberExpression" || v["computed"] === true)
    return null;
  const obj = memberChain(v["object"]);
  const p = identOf(v["property"]);
  return obj !== null && p !== null ? [...obj, p] : null;
};
export const stripGlobal = (c: ReadonlyArray<string>) =>
  c[0] === "globalThis" || c[0] === "window" || c[0] === "self"
    ? c.slice(1)
    : c;
export const walkAst = (o: {
  readonly node: unknown;
  readonly visit: (n: Record<string, unknown>) => void;
  readonly skip?: (n: Record<string, unknown>) => string;
}): void => {
  const pending = [o.node];
  while (pending.length > 0) {
    const n = pending.pop();
    if (A.isArray(n)) {
      for (let i = n.length - 1; i >= 0; i -= 1) pending.push(n[i]);
    } else if (isRec(n)) {
      o.visit(n);
      const sk = o.skip?.(n) ?? "";
      for (const [k, v] of D.toEntries(n).reverse())
        if (k !== sk) pending.push(v);
    }
  }
};

export const decJson = S.decodeUnknownResult(S.fromJsonString(S.Unknown));
export const encJson = S.encodeUnknownSync(S.fromJsonString(S.Unknown));
export const insideCwd = (i: {
  readonly cwd: string;
  readonly file: string;
}) => {
  const rel = path.relative(i.cwd, i.file);
  if (rel === "" || rel === ".." || path.isAbsolute(rel)) return undefined;
  return T.startsWith(`..${path.sep}`)(rel) ? undefined : rel;
};
export const regularFile = (i: {
  readonly cwd: string;
  readonly rel: string;
}): E.Effect<boolean, ProofseamCliError> => {
  const file = inspectUnlinkedPath({
    targetPath: path.resolve(i.cwd, i.rel),
    kind: "file",
    label: i.rel,
  });
  return R.isFailure(file)
    ? E.fail(fail({ code: "config", message: file.failure }))
    : E.succeed(file.success !== undefined);
};
export const errorMessage = (c: Cause.Cause<unknown>) =>
  causeMsg(Cause.squash(c));
export const DRIVER_CACHE = V.makeLeanDriverCache();
export const VerifyStepLimit = Ctx.Reference<number>(
  "@proofseam/cli/VerifyStepLimit",
  { defaultValue: () => 60_000 }
);

export type ModuleVerifyEntry =
  | {
      readonly moduleName: string;
      readonly ok: true;
      readonly receipt: C.VerificationReceipt;
      readonly errorMessage?: undefined;
    }
  | {
      readonly moduleName: string;
      readonly ok: false;
      readonly receipt?: undefined;
      readonly errorMessage: string;
    };

export const verifyModulesIsolated = (i: {
  readonly config: V.Lean4VerifierConfig;
  readonly requests: ReadonlyArray<V.VerifyRequest>;
}): E.Effect<ReadonlyArray<ModuleVerifyEntry>, never, CliServices> =>
  E.gen(function* () {
    const timeoutMs = yield* VerifyStepLimit;
    const buildSvc = Layer.build(
      V.makeLean4VerifierLayer({
        driverCache: DRIVER_CACHE,
        timeoutMs,
        ...i.config,
      })
    );
    const built = yield* E.exit(buildSvc);
    if (Exit.isFailure(built)) {
      const msg = errorMessage(built.cause);
      return A.map(i.requests, (r): ModuleVerifyEntry => ({
        moduleName: r.moduleName,
        ok: false,
        errorMessage: msg,
      }));
    }
    const backend = Ctx.get(built.value, V.VerifierBackend);
    return yield* E.forEach(
      i.requests,
      (r) =>
        E.exit(backend.verifyModule(r)).pipe(
          E.map((ex): ModuleVerifyEntry =>
            Exit.isSuccess(ex)
              ? {
                  moduleName: r.moduleName,
                  ok: true,
                  receipt: ex.value,
                }
              : {
                  moduleName: r.moduleName,
                  ok: false,
                  errorMessage: errorMessage(ex.cause),
                }
          )
        ),
      { concurrency: 1 }
    );
  }).pipe(E.scoped);

const VerifyRefusalError = S.Struct({
  code: S.Literal("refused"),
  message: S.NonEmptyString,
});
export const VerifyImmutabilityRefusal = S.Struct({
  ...V.StatementImmutabilityVerdict.fields,
  accepted: S.Literal(false),
  ok: S.Literal(false),
  error: VerifyRefusalError,
});
export const VerifyAssayReport = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("verify"),
  ok: S.Boolean,
  moduleName: C.WellFormedString,
  specHash: C.Sha256Digest,
  receipt: C.VerificationReceipt,
  targets: S.Array(C.WellFormedString),
  assay: S.Array(V.AssayReport),
  error: S.optionalKey(VerifyRefusalError),
}).check(
  S.makeFilter(
    (r) => r.ok === (r.error === undefined) || "error is present iff not ok"
  )
);
export type VerifyAssayReport = typeof VerifyAssayReport.Type;
export const VerifyAntiTheaterReport = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("verify"),
  ok: S.Literal(true),
  moduleName: C.WellFormedString,
  ...AntiTheaterEvidence.fields,
});

export const VerifyRefusal = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("verify"),
  ok: S.Literal(false),
  moduleName: S.String,
  error: VerifyRefusalError,
});
export type VerifyRefusal = typeof VerifyRefusal.Type;
const encRefusal = S.encodeSync(S.fromJsonString(VerifyRefusal));
export const renderVerifyRefusal = (i: {
  readonly json: boolean;
  readonly moduleName: string;
  readonly message: string;
}) =>
  i.json
    ? encRefusal({
        tool: "proofseam",
        command: "verify",
        ok: false,
        moduleName: i.moduleName,
        error: { code: "refused", message: i.message },
      })
    : `verify: ${i.message}`;

export const auditModuleStrict = (i: {
  readonly config: V.Lean4VerifierConfig;
  readonly request: V.VerifyRequest;
}) =>
  E.flatMap(VerifyStepLimit, (timeoutMs) =>
    V.runStrictLeanAudit({
      config: { driverCache: DRIVER_CACHE, timeoutMs, ...i.config },
      request: i.request,
    })
  );

export const verifyModuleWithAssay = (i: VG.VerifyModuleWithAssayGateInput) =>
  E.flatMap(VerifyStepLimit, (timeoutMs) =>
    VG.verifyModuleWithAssayGate({
      ...i,
      config: { driverCache: DRIVER_CACHE, timeoutMs, ...i.config },
    })
  );

export const formatAssaySummary = (
  reports: ReadonlyArray<V.AssayReport>
): string => {
  if (reports.length === 0) return "none";
  return A.join(
    A.map(
      reports,
      (r) =>
        `${r.target}=${r.verdict}(killed=${String(r.killed)}/${String(r.total)},holes=${String(r.holes)})`
    ),
    ", "
  );
};

export const assayRefusalMessage = (i: {
  readonly moduleName: string;
  readonly reports: ReadonlyArray<V.AssayReport>;
}) =>
  i.reports.length === 0
    ? `${i.moduleName} has no eligible Assay emitters`
    : `${i.moduleName} failed the Assay gate: ${formatAssaySummary(i.reports)}`;

const MIN_AUDIT_TIMEOUT_MS = 1;
const MAX_AUDIT_TIMEOUT_MS = 3_600_000;
const AUDIT_TIMEOUT_INT = /^[1-9]\d*$/u;
export const parseAuditTimeoutMs = (
  raw: string | undefined
): R.Result<number | undefined, string> => {
  if (raw === undefined) return R.succeed(undefined);
  if (!AUDIT_TIMEOUT_INT.test(raw))
    return R.fail(
      `Invalid --audit-timeout-ms: expected positive integer in ${String(MIN_AUDIT_TIMEOUT_MS)}..${String(MAX_AUDIT_TIMEOUT_MS)}, got ${raw}`
    );
  const n = Number(raw);
  if (
    !Number.isSafeInteger(n) ||
    n < MIN_AUDIT_TIMEOUT_MS ||
    n > MAX_AUDIT_TIMEOUT_MS
  )
    return R.fail(
      `Out-of-range --audit-timeout-ms: expected ${String(MIN_AUDIT_TIMEOUT_MS)}..${String(MAX_AUDIT_TIMEOUT_MS)}, got ${raw}`
    );
  return R.succeed(n);
};

const VAL_FLAGS = ws(
  "--cwd --config --project --source --sandbox --spec-hash --input --known-violations --cache-dir --key --dag --cache-key --receipt --baseline --theorem --assay --assay-samples --audit-timeout-ms --base-receipt --head-receipt --base-statements --head-statements --closure-digest --patch-digest --anti-theater --manifest --base-manifest --observed --script --governance --replace --include --exclude --math-path --lang --specs --seam-manifest"
);
const VERIFY_VAL_FLAGS = ws(
  "--lean-path --lean-dep --lean-meta-dep --olean-dir --max-tcb-loc --forbid-decl"
);
for (const flag of VERIFY_VAL_FLAGS) VAL_FLAGS.add(flag);
const BOOL_FLAGS = ws(
  "--json --preview --fix --dry-run --show --tui --reuse-oleans --check-emitters --allow-empty --check --update --allow-continue-on-error --strict-zero"
);
export const validateCliTokens = (av: ReadonlyArray<string>) => {
  const out: Array<string> = [];
  const bad = (message: string) => E.fail(fail({ code: "usage", message }));
  let auditTimeoutCount = 0;
  for (let i = 0; i < av.length; i += 1) {
    const a = av[i] ?? "";
    if (a === "--") {
      out.push(...av.slice(i));
      break;
    }
    if (
      a !== "-h" &&
      a.length > 1 &&
      T.startsWith("-")(a) &&
      !T.startsWith("--")(a)
    )
      return bad(`Unknown option: ${a}`);
    if (T.startsWith("--")(a)) {
      const eq = T.indexOf("=")(a);
      if (eq._tag === "Some") {
        const k = T.slice(0, eq.value)(a);
        if (!VAL_FLAGS.has(k) || BOOL_FLAGS.has(k))
          return bad(`Unknown option: ${a}`);
        const val = T.slice(eq.value + 1)(a);
        if (val === "") return bad(`Missing value: ${k}`);
        if (k === "--audit-timeout-ms") {
          auditTimeoutCount += 1;
          if (auditTimeoutCount > 1)
            return bad("Duplicate flag: --audit-timeout-ms");
          const parsed = parseAuditTimeoutMs(val);
          if (R.isFailure(parsed)) return bad(parsed.failure);
        }
      } else if (VAL_FLAGS.has(a)) {
        const nx = av[i + 1];
        if (nx === undefined || nx === "" || T.startsWith("--")(nx))
          return bad(`Missing value: ${a}`);
        if (a === "--audit-timeout-ms") {
          auditTimeoutCount += 1;
          if (auditTimeoutCount > 1)
            return bad("Duplicate flag: --audit-timeout-ms");
          const parsed = parseAuditTimeoutMs(nx);
          if (R.isFailure(parsed)) return bad(parsed.failure);
        }
        if (T.startsWith("-")(nx)) {
          out.push(`${a}=${nx}`);
          i += 1;
          continue;
        }
      } else if (a !== "--help" && !BOOL_FLAGS.has(a))
        return bad(`Unknown option: ${a}`);
    }
    out.push(a);
  }
  return E.succeed(out);
};

const UTF8_DECODER = new TextDecoder("utf-8", {
  fatal: true,
  ignoreBOM: true,
});

export const decodeStrictUtf8 = (i: {
  readonly bytes: Uint8Array;
  readonly label: string;
}): R.Result<string, string> =>
  R.try({
    try: () => UTF8_DECODER.decode(i.bytes),
    catch: () => `Invalid UTF-8 encoding: ${i.label}`,
  });

interface PathInput {
  readonly targetPath: string;
  readonly kind: "file" | "directory";
  readonly label: string;
}

export const inspectUnlinkedPath = (
  i: PathInput
): R.Result<string | undefined, string> => {
  const { targetPath, kind, label } = i;
  const abs = path.resolve(targetPath);
  const { root } = path.parse(abs);
  const rest = T.slice(root.length)(abs);
  const parts =
    rest === "" ? [] : A.filter(T.split(path.sep)(rest), (part) => part !== "");
  let cur = root;
  if (parts.length === 0) {
    const stRes = R.try({
      try: () => fs.lstatSync(cur, { throwIfNoEntry: false }),
      catch: () => `Unable to inspect ${label}: ${targetPath}`,
    });
    if (R.isFailure(stRes)) return R.fail(stRes.failure);
    const st = stRes.success;
    if (st === undefined || st.isSymbolicLink())
      return R.fail(
        `${label} is missing or traverses a symlink: ${targetPath}`
      );
    if (kind === "file" ? !st.isFile() : !st.isDirectory())
      return R.fail(
        `${label} is not a ${kind === "file" ? "regular file" : "directory"}: ${targetPath}`
      );
    return R.succeed(abs);
  }
  for (let idx = 0; idx < parts.length; idx += 1) {
    cur = path.join(cur, parts[idx] ?? "");
    const stRes = R.try({
      try: () => fs.lstatSync(cur, { throwIfNoEntry: false }),
      catch: () => `Unable to inspect ${label}: ${targetPath}`,
    });
    if (R.isFailure(stRes)) return R.fail(stRes.failure);
    const st = stRes.success;
    if (st === undefined) return R.succeed(undefined);
    if (st.isSymbolicLink())
      return R.fail(`${label} traverses a symlink: ${targetPath}`);
    const isLeaf = idx === parts.length - 1;
    if (!isLeaf && !st.isDirectory())
      return R.fail(`${label} parent is not a directory: ${targetPath}`);
    if (isLeaf && (kind === "file" ? !st.isFile() : !st.isDirectory()))
      return R.fail(
        `${label} is not a ${kind === "file" ? "regular file" : "directory"}: ${targetPath}`
      );
  }
  const realRes = R.try({
    try: () => fs.realpathSync.native(abs),
    catch: () => `Unable to resolve ${label}: ${targetPath}`,
  });
  if (R.isFailure(realRes)) return R.fail(realRes.failure);
  if (realRes.success !== abs)
    return R.fail(`${label} traverses a symlink: ${targetPath}`);
  return R.succeed(abs);
};

export const verifyUnlinkedPath = (i: PathInput): R.Result<string, string> =>
  R.flatMap(inspectUnlinkedPath(i), (file) =>
    file === undefined
      ? R.fail(`${i.label} is missing: ${i.targetPath}`)
      : R.succeed(file)
  );

export const requireUnlinkedPath = ({
  targetPath,
  kind,
}: Omit<PathInput, "label">) =>
  R.getOrThrowWith(
    verifyUnlinkedPath({ targetPath, kind, label: "Input" }),
    (message) => new Error(message)
  );

const READ_OPEN_FLAGS =
  fs.constants.O_RDONLY |
  fs.constants.O_NOFOLLOW |
  ("O_NONBLOCK" in fs.constants ? fs.constants.O_NONBLOCK : 0);

export const readUtf8Strict = (file: string | number) => {
  let bytes: Buffer;
  if (typeof file === "number") {
    bytes = fs.readFileSync(file);
  } else {
    const target = requireUnlinkedPath({ targetPath: file, kind: "file" });
    const fd = fs.openSync(target, READ_OPEN_FLAGS);
    try {
      if (!fs.fstatSync(fd).isFile())
        throw new Error(`Not a regular file: ${file}`);
      bytes = fs.readFileSync(fd);
    } finally {
      fs.closeSync(fd);
    }
  }
  return R.getOrThrowWith(
    decodeStrictUtf8({ bytes, label: String(file) }),
    (message) => new Error(message)
  );
};

export const readGateInput = E.fnUntraced(function* (
  input: string | undefined
) {
  const stdin = input === undefined || input === "-";
  const label = stdin ? "stdin" : input;
  const unreadable = `Input unreadable: ${label}`;
  return yield* E.result(
    E.try({
      try: () => readUtf8Strict(stdin ? 0 : input),
      catch: (cause) => `${unreadable}: ${causeMsg(cause)}`,
    })
  );
});

export const cliTerminalLayer = Layer.merge(
  Layer.succeed(
    Stdio.Stdio,
    Stdio.make({
      args: E.succeed([]),
      stdin: Stream.empty,
      stdout: () => Sink.drain,
      stderr: () => Sink.drain,
    })
  ),
  NodeTerminal.layer
);
export const cliErrMessage = (e: CliError.CliError) =>
  e._tag === "ShowHelp" && e.errors.length > 0
    ? (e.errors[0]?.message ?? e.message)
    : e.message;
