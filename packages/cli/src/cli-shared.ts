import * as fs from "node:fs";
import * as path from "node:path";

import { NodeTerminal } from "@effect/platform-node";
import * as C from "@proofseam/contract";
import * as V from "@proofseam/verifier";
import * as A from "effect/Array";
import * as Cause from "effect/Cause";
import type { CliError } from "effect/cli";
import * as Context from "effect/Context";
import * as E from "effect/Effect";
import type { FileSystem } from "effect/FileSystem";
import * as Layer from "effect/Layer";
import type { Path } from "effect/Path";
import type { ChildProcessSpawner } from "effect/process/ChildProcessSpawner";
import * as S from "effect/Schema";
import * as Sink from "effect/Sink";
import * as Stdio from "effect/Stdio";
import * as Stream from "effect/Stream";
import * as Str from "effect/String";

import type { AnalyzeReport } from "./analyze.ts";
import {
  DEFAULT_MERKLE_CACHE_DIR,
  MerkleReceiptCacheEntry,
} from "./merkle-cache.ts";

export type CliServices = ChildProcessSpawner | FileSystem | Path;

export const ANALYZE_USAGE = `proofseam analyze [--cwd DIR] [--preview] [--fix] [--dry-run] [--baseline init|update] [--json]
Scan source files for PROOFSEAM_* diagnostics, optionally preview or apply safe
mechanical rewrites (--fix [--dry-run]), or manage the monotonic baseline ratchet
(proofseam-baseline.json).
--dry-run requires --fix. --preview and --baseline init|update are mutually exclusive.
--fix and --baseline init|update are mutually exclusive.
Exit 0 on clean/preview/updated baseline, 1 on usage, IO, or schema error, 2 on findings or regression.`;

export const MCP_USAGE = `proofseam mcp
Run the Proofseam MCP JSON-RPC 2.0 diagnostics server over stdio.
Exposes tools: proofseam_explain, proofseam_analyze, proofseam_gate_boundary.
Exit 0 on clean EOF, 1 on usage or transport error.`;

export const CHECK_USAGE = `proofseam check [--cwd DIR] [--config PATH] [--json]
Runs formal, witness, realize, and verifier tiers that are enabled for DIR.
Exit 0 when every enabled tier passes, 1 on usage or config error, 2 on a failed tier.`;

export const VERIFY_USAGE = `proofseam verify MODULE [--project DIR] [--source PATH] [--cwd DIR]
  [--sandbox strict|auto|off] [--spec-hash HASH] [--show] [--theorem NAME]... [--json]
MODULE is a dotted Lean module name inside --project (default lean).
--source defaults to PROJECT/MODULE.lean; --spec-hash pins the closure hash.
--show bypasses all caches (cacheBypassed: true, cacheHits: 0) and prints the
zero-cache kernel-elaborated transitive closure for every public theorem (or --theorem NAME).
Exit 0 on a kernel-checked receipt, 1 on usage error, 2 on rejection.`;

export const GATE_USAGE = `proofseam gate anti-theater|transcript|quorum|boundary [INPUT] [--input PATH] [--json]
proofseam gate stateful-drift [INPUT] [--input PATH] [--json]
Stateful drift exits 0 sealed, 2 violation, 3 boundary change, 1 infrastructure error.
INPUT is a JSON input file. Use - or omit INPUT to read stdin.
Gate verdicts and IO/schema errors are structured JSON; usage errors are text on stderr. Exit 0 on acceptance, 1 on usage, IO, or schema error, 2 on gate refusal.
Trace seam receipts are gated by proofseam trace-audit --manifest PATH [RECEIPT...].`;

export const CACHE_USAGE = `proofseam cache key [INPUT] [--input PATH] [--json]
proofseam cache put (--key PATH | --dag PATH) --receipt PATH [--cache-dir DIR] [--json]
proofseam cache get (--key PATH | --dag PATH | --cache-key DIGEST) [--cache-dir DIR] [--json]
proofseam cache verify (--key PATH | --dag PATH | --cache-key DIGEST) [--cache-dir DIR] [--json]
Default --cache-dir is ${DEFAULT_MERKLE_CACHE_DIR}.
Exit 0 on hit/ok, 1 on usage, IO, schema, or DAG error, 2 on cache miss or tampered entry.`;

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

export const fail = ({
  code,
  message,
}: {
  readonly code: ProofseamCliError["code"];
  readonly message: string;
}) => ProofseamCliError.make({ code, message });

export const Tier = S.Literals(["formal", "witness", "realize", "verifier"]);
export type Tier = typeof Tier.Type;
export const TIERS: ReadonlyArray<Tier> = [
  "formal",
  "witness",
  "realize",
  "verifier",
];

export const TierOutcome = S.Struct({
  tier: Tier,
  ok: S.Boolean,
  exitCode: S.Number,
  summary: S.String,
  report: S.optionalKey(S.Unknown),
});
export type TierOutcome = typeof TierOutcome.Type;

export const CheckReport = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("check"),
  mode: C.ProofseamMode,
  config: S.NullOr(S.String),
  ok: S.Boolean,
  ran: S.Array(Tier),
  skipped: S.Array(Tier),
  tiers: S.Array(TierOutcome),
});
export type CheckReport = typeof CheckReport.Type;

export const GateName = S.Literals([
  "anti-theater",
  "transcript",
  "quorum",
  "boundary",
  "stateful-drift",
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
});
export type GateReport = typeof GateReport.Type;

export const CacheAction = S.Literals(["key", "put", "get", "verify"]);
export type CacheAction = typeof CacheAction.Type;

export const CacheReport = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("cache"),
  action: CacheAction,
  ok: S.Boolean,
  hit: S.NullOr(S.Boolean),
  status: S.Literals(["ok", "hit", "miss", "tampered"]),
  cacheDir: S.NullOr(S.String),
  entryPath: S.NullOr(S.String),
  key: S.NullOr(C.MerkleCacheKey),
  entry: S.NullOr(MerkleReceiptCacheEntry),
  reason: S.NullOr(S.String),
});
export type CacheReport = typeof CacheReport.Type;

export interface CliResult {
  readonly output: string;
  readonly exitCode: number;
  readonly check?: CheckReport | undefined;
  readonly analyze?: AnalyzeReport | undefined;
  readonly gate?: GateReport | undefined;
  readonly cache?: CacheReport | undefined;
}

export const UNPINNED = "unpinned";

export const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !A.isArray(v);

export const insideCwd = ({
  cwd,
  file,
}: {
  readonly cwd: string;
  readonly file: string;
}) => {
  const rel = path.relative(cwd, file);
  if (rel === "" || rel === ".." || path.isAbsolute(rel)) return undefined;
  return Str.startsWith(`..${path.sep}`)(rel) ? undefined : rel;
};

const probeFile = (cwd: string, rel: string): boolean | string => {
  const parts = Str.split(path.sep)(rel);
  let at = cwd;
  for (const [i, part] of parts.entries()) {
    at = path.join(at, part);
    const st = fs.lstatSync(at, { throwIfNoEntry: false });
    if (st === undefined) return false;
    if (st.isSymbolicLink()) return `${rel} must not traverse a symlink: ${at}`;
    const last = i === parts.length - 1;
    if (last && !st.isFile()) return `${rel} is not a regular file: ${at}`;
    if (!last && !st.isDirectory()) return false;
  }
  return true;
};

export const regularFile = ({
  cwd,
  rel,
}: {
  readonly cwd: string;
  readonly rel: string;
}) => {
  const probe = probeFile(cwd, rel);
  return typeof probe === "string"
    ? E.fail(fail({ code: "config", message: probe }))
    : E.succeed(probe);
};

export const errorMessage = (cause: Cause.Cause<unknown>) => {
  const e = Cause.squash(cause);
  return e instanceof Error ? e.message : String(e);
};

export const verifyModules = ({
  config,
  requests,
}: {
  readonly config: V.Lean4VerifierConfig;
  readonly requests: ReadonlyArray<V.VerifyRequest>;
}) =>
  E.gen(function* () {
    const services = yield* Layer.build(V.makeLean4VerifierLayer(config));
    const backend = Context.get(services, V.VerifierBackend);
    return yield* E.forEach(requests, (r) => backend.verifyModule(r), {
      concurrency: 1,
    });
  }).pipe(E.scoped);

const decJsonRaw = S.decodeUnknownResult(S.fromJsonString(S.Unknown));
export const decJson = (input: unknown) => decJsonRaw(input);

const NON_EMPTY_FLAGS = new Set([
  "--cwd",
  "--config",
  "--project",
  "--source",
  "--sandbox",
  "--spec-hash",
  "--input",
  "--cache-dir",
  "--key",
  "--dag",
  "--cache-key",
  "--receipt",
  "--baseline",
  "--theorem",
]);
const BOOL_FLAGS = new Set([
  "--json",
  "--preview",
  "--fix",
  "--dry-run",
  "--show",
]);

export const validateCliTokens = (
  av: ReadonlyArray<string>
): E.Effect<ReadonlyArray<string>, ProofseamCliError> => {
  const out: Array<string> = [];
  for (let i = 0; i < av.length; i += 1) {
    const a = av[i] ?? "";
    if (a === "--") {
      out.push(...av.slice(i));
      break;
    }
    if (
      a !== "-h" &&
      a.length > 1 &&
      Str.startsWith("-")(a) &&
      !Str.startsWith("--")(a)
    )
      return E.fail(fail({ code: "usage", message: `Unknown option: ${a}` }));
    if (Str.startsWith("--")(a)) {
      const eq = Str.indexOf("=")(a);
      if (eq._tag === "Some") {
        const k = Str.slice(0, eq.value)(a);
        const v = Str.slice(eq.value + 1)(a);
        if (!NON_EMPTY_FLAGS.has(k) || BOOL_FLAGS.has(k))
          return E.fail(
            fail({ code: "usage", message: `Unknown option: ${a}` })
          );
        if (v === "")
          return E.fail(
            fail({ code: "usage", message: `Missing value: ${k}` })
          );
      } else if (NON_EMPTY_FLAGS.has(a)) {
        const nx = av[i + 1];
        if (nx === undefined || nx === "" || Str.startsWith("--")(nx))
          return E.fail(
            fail({ code: "usage", message: `Missing value: ${a}` })
          );
        if (Str.startsWith("-")(nx)) {
          out.push(`${a}=${nx}`);
          i += 1;
          continue;
        }
      } else if (a !== "--help" && !BOOL_FLAGS.has(a))
        return E.fail(fail({ code: "usage", message: `Unknown option: ${a}` }));
    }
    out.push(a);
  }
  return E.succeed(out);
};

const cliStdioLayer = Layer.succeed(
  Stdio.Stdio,
  Stdio.make({
    args: E.succeed([]),
    stdin: Stream.empty,
    stdout: () => Sink.drain,
    stderr: () => Sink.drain,
  })
);
export const cliTerminalLayer = Layer.merge(cliStdioLayer, NodeTerminal.layer);

export const cliErrMessage = (e: CliError.CliError): string => {
  if (e._tag === "ShowHelp" && e.errors.length > 0)
    return e.errors[0]?.message ?? e.message;
  return e.message;
};
