import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Mint from "@proofseam/core/verifier/anti-theater-mint";
import * as VG from "@proofseam/core/verifier/vacuity-gate";
import * as A from "effect/Array";
import * as Ctx from "effect/Context";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import type { FileSystem } from "effect/FileSystem";
import * as Layer from "effect/Layer";
import type { Path } from "effect/Path";
import type { ChildProcessSpawner } from "effect/process/ChildProcessSpawner";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import {
  causeMsg,
  cliErrMessage,
  cliTerminalLayer,
  decJson,
  decodeStrictUtf8,
  encJson,
  errorMessage,
  formatAssaySummary,
  insideCwd,
  inspectUnlinkedPath,
  isDir,
  isRec,
  lineAt,
  memberChain,
  parseAuditTimeoutMs,
  propN,
  propS,
  readGateInput,
  readUtf8Strict,
  requireUnlinkedPath,
  stripGlobal,
  verifyUnlinkedPath,
  walkAst,
  ws,
} from "./cli-fs.ts";
import {
  ANALYZE_USAGE,
  CHECK_USAGE,
  LOCK_USAGE,
  MCP_USAGE,
  VERIFY_USAGE,
  WATCH_USAGE,
} from "./cli-usage.ts";

export type { AnyRec, AnyRecValue } from "./cli-fs.ts";
export {
  ANALYZE_USAGE,
  causeMsg,
  CHECK_USAGE,
  cliErrMessage,
  cliTerminalLayer,
  decJson,
  decodeStrictUtf8,
  encJson,
  errorMessage,
  formatAssaySummary,
  insideCwd,
  inspectUnlinkedPath,
  isDir,
  isRec,
  lineAt,
  LOCK_USAGE,
  MCP_USAGE,
  memberChain,
  parseAuditTimeoutMs,
  propN,
  propS,
  readGateInput,
  readUtf8Strict,
  requireUnlinkedPath,
  stripGlobal,
  VERIFY_USAGE,
  verifyUnlinkedPath,
  walkAst,
  WATCH_USAGE,
  ws,
};

export type CliServices = ChildProcessSpawner | FileSystem | Path;
export const CLI_VERSION = "1.6.0";
export const STRICT = { onExcessProperty: "error" } as const;
export const UNPINNED = "unpinned";

export const GATE_USAGE = `proofseam gate anti-theater|transcript|quorum|boundary [INPUT] [--input PATH] [--json]
proofseam gate immutability [INPUT] [--base-receipt PATH --head-receipt PATH] [--base-statements PATH] [--head-statements PATH] [--closure-digest HASH] [--patch-digest HASH] [--json]
proofseam gate contract-lock [INPUT] [--manifest PATH] [--base-manifest PATH] [--observed PATH] [--cwd DIR] [--json]
proofseam gate coverage-drop [INPUT] [--input PATH] [--json]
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
proofseam gate mutation-uniqueness [INPUT] [--input PATH] [--cwd DIR] [--json]
proofseam gate arch-seams [INPUT] [--input PATH] [--cwd DIR] [--json]
proofseam gate stateful-drift [INPUT] [--input PATH] [--known-violations FILE] [--json]
coverage-drop takes base and head specs.json manifests with per-file snapshots, and refuses untouched
code that lost its last covering suite or mutation break. The snapshots are trusted as supplied.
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
mutation-uniqueness verifies planted fault byte-output uniqueness and non-vacuity, distinguishes universal (forall) Lean proofs from ground-example locks, and validates declarative one-sided seam mutations with mandatory MBT/property/Spock oracle bindings (accepts mutation-uniqueness/1 JSON or declarative proofseam.toml); --cwd DIR reads declared source and oracle files on disk with strict UTF-8 and symlink-free path checks.
arch-seams evaluates opt-in declarative architectural seams in proofseam.toml ([[spec-code-twin]], [[cross-lang-schema]], [[capability-isolation]], [[resource-registry]], [[workflow-ffi]]) fail-closed; --cwd DIR reads confined files on disk, hashes assets, resolves git sync commits, and runs isolated runtime capability probes.
Stateful drift exits 0 sealed, 2 violation or VACUOUS_CHECK, 3 boundary change, 1 infrastructure error.
--known-violations pins reproducing violations and fails stale entries with STALE_KNOWN_VIOLATION.
INPUT is a JSON input file. Use - or omit INPUT to read stdin.
Gate verdicts and IO/schema errors are structured JSON; usage errors are text on stderr. Exit 0 on acceptance, 1 on usage, IO, or schema error, 2 on gate refusal.
Trace seam receipts are gated by proofseam trace-audit --manifest PATH [RECEIPT...].`;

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
  "mutation-uniqueness",
  "arch-seams",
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

export const assayRefusalMessage = (i: {
  readonly moduleName: string;
  readonly reports: ReadonlyArray<V.AssayReport>;
}) =>
  i.reports.length === 0
    ? `${i.moduleName} has no eligible Assay emitters`
    : `${i.moduleName} failed the Assay gate: ${formatAssaySummary(i.reports)}`;

const VAL_FLAGS = ws(
  "--cwd --config --project --source --sandbox --spec-hash --input --known-violations --cache-dir --key --dag --cache-key --receipt --baseline --theorem --assay --assay-samples --audit-timeout-ms --base-receipt --head-receipt --base-statements --head-statements --closure-digest --patch-digest --anti-theater --manifest --base-manifest --observed --script --governance --replace --include --exclude --math-path --lang --specs --seam-manifest --base-dir --changed --jobs --seam-timeout-ms --total-timeout-ms"
);
const VERIFY_VAL_FLAGS = ws(
  "--lean-path --lean-dep --lean-meta-dep --olean-dir --max-tcb-loc --forbid-decl"
);
for (const flag of VERIFY_VAL_FLAGS) VAL_FLAGS.add(flag);
const BOOL_FLAGS = ws(
  "--json --preview --fix --dry-run --show --tui --reuse-oleans --check-emitters --allow-empty --check --update --allow-continue-on-error --strict-zero --full --no-cache"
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
