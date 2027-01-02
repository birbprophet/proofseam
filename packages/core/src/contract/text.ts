import { createHash } from "node:crypto";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  isConfinedPath,
  isInSourceScope,
  SourceGlobs,
  type SourceScope,
  toSourcePath,
} from "./source-glob.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  AuditSurfaceMetrics,
  CompiledDefAuditEntry,
  CopyEnumStatus,
  DIAGNOSTIC_REGISTRY,
  type DiagnosticFinding,
  DifferentialSummary,
  type DiscrepancyKind,
  explainDiagnostic,
  formatExplain,
  HarnessCheckReport,
  type ObligationBudgetDetail,
  ProofseamDiagnosticCode,
  RepairRecipe,
  TaggedValue,
  WorkerReply,
  WorkerRequest,
} from "./text-diagnostics.ts";
import {
  ASSURANCE_RUNGS,
  AssuranceRung,
  by,
  type DagInput,
  decodeStrict,
  DepNode,
  DepNodeId,
  DepNodeKind,
  firstFailure,
  isSettledTrustStatus,
  isUnique,
  kit,
  meetsPercent,
  MerkleDagError,
  Nat,
  parseJson,
  Pos,
  rungRank,
  satisfiesRung,
  Sha256Digest,
  strict,
  strictlySorted,
  strictlySortedStrings,
  textPrimitiveOps,
  ToolchainPin,
  TrustStatus,
  VerifierBackendKind,
  WellFormedString,
  WellFormedText,
} from "./text-primitives.ts";

export {
  ASSURANCE_RUNGS,
  AssuranceRung,
  AuditSurfaceMetrics,
  by,
  CompiledDefAuditEntry,
  CopyEnumStatus,
  decodeStrict,
  DepNode,
  DepNodeId,
  DepNodeKind,
  DIAGNOSTIC_REGISTRY,
  type DiagnosticFinding,
  DifferentialSummary,
  type DiscrepancyKind,
  explainDiagnostic,
  firstFailure,
  formatExplain,
  HarnessCheckReport,
  isSettledTrustStatus,
  isUnique,
  kit,
  meetsPercent,
  MerkleDagError,
  Nat,
  type ObligationBudgetDetail,
  parseJson,
  Pos,
  ProofseamDiagnosticCode,
  RepairRecipe,
  rungRank,
  satisfiesRung,
  Sha256Digest,
  strict,
  strictlySorted,
  strictlySortedStrings,
  TaggedValue,
  ToolchainPin,
  TrustStatus,
  VerifierBackendKind,
  WellFormedString,
  WellFormedText,
  WorkerReply,
  WorkerRequest,
};

const { Struct: St, Array: A, makeFilter: F, optionalKey: Opt } = S;
const { Literal: L, Literals: Lit, Boolean: B, Union: U } = S;
const NE = WellFormedString;

export const sha256Digest = (c: string | Uint8Array): Sha256Digest =>
  `sha256:${createHash("sha256").update(c).digest("hex")}`;
const hashParts = (xs: ReadonlyArray<string>) =>
  sha256Digest(
    Arr.join(
      Arr.map(xs, (p) => `${String(p.length)}:${p},`),
      ""
    )
  );
const hashKey = (
  id: DepNodeId,
  kind: DepNodeKind,
  ch: Sha256Digest,
  p: ToolchainPin,
  policyDigest: Sha256Digest | undefined
) =>
  hashParts([
    "proofseam:merkle-cache/1",
    id,
    kind,
    ch,
    p.toolchain,
    p.backend,
    p.kernelVersion,
    ...(policyDigest === undefined ? [] : [`policy=${policyDigest}`]),
  ]);
export const MerkleCacheKey = St({
  schemaVersion: L("merkle-cache/1"),
  targetId: DepNodeId,
  targetKind: DepNodeKind,
  closureHash: Sha256Digest,
  pin: ToolchainPin,
  policyDigest: Opt(Sha256Digest),
  cacheKey: Sha256Digest,
}).check(
  F(
    (e) =>
      e.cacheKey ===
        hashKey(
          e.targetId,
          e.targetKind,
          e.closureHash,
          e.pin,
          e.policyDigest
        ) || "mismatch"
  )
);
export type MerkleCacheKey = typeof MerkleCacheKey.Type;
export const computeMerkleCacheKey = (
  i: DagInput & { readonly targetId: DepNodeId }
): Result.Result<MerkleCacheKey, MerkleDagError> =>
  Result.flatMap(
    textPrimitiveOps.resolveTargets({
      dag: i,
      targets: [i.targetId],
      hashParts,
      buildKey: (root, ch, pin, policyDigest) => ({
        schemaVersion: "merkle-cache/1" as const,
        targetId: root.id,
        targetKind: root.kind,
        closureHash: ch,
        pin,
        ...(policyDigest === undefined ? {} : { policyDigest }),
        cacheKey: hashKey(root.id, root.kind, ch, pin, policyDigest),
      }),
    }),
    (m) => {
      const key = m.get(i.targetId);
      return key === undefined
        ? textPrimitiveOps.miss(i.targetId)
        : Result.succeed(key);
    }
  );
const encodeJson = S.encodeSync(S.fromJsonString(S.Json));
export const digestOf: {
  (parts: ReadonlyArray<S.Json>): (tag: string) => Sha256Digest;
  (tag: string, parts: ReadonlyArray<S.Json>): Sha256Digest;
} = dual(2, (tag: string, parts: ReadonlyArray<S.Json>) =>
  sha256Digest(encodeJson([`proofseam:${tag}`, ...parts]))
);
export const PROOFSEAM_CONFIG_FILE = "proofseam.json";
export const MAX_CRATE_FILE_BYTES = 2_097_152;
const RepoPath = NE.check(
  F((p: string) => isConfinedPath(p) || "path escapes repo root")
).pipe(S.brand("RepoRelativePath"));
export const ProofseamMode = Lit(["advisory", "gate"]);
export type ProofseamMode = typeof ProofseamMode.Type;
export const RustCrateIdent = WellFormedString.check(
  S.isPattern(/^[a-z][a-z0-9_-]{0,63}$/u)
);
export const ExactCrateVersion = WellFormedString.check(
  S.isPattern(/^=\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?$/u)
);
export const AllowedNoStdDep = St({
  name: RustCrateIdent,
  exactVersion: ExactCrateVersion,
});
export type AllowedNoStdDep = typeof AllowedNoStdDep.Type;
export const AllowedCrateFeature = WellFormedString.check(
  S.isPattern(/^[a-z][a-z0-9_-]{0,63}(?:\/default)?$/u)
);
export const AllowedCrateType = Lit(["cdylib"]);
export type AllowedCrateType = typeof AllowedCrateType.Type;
const Crate = St({
  path: RepoPath,
  trimWorkspace: Opt(B),
  excludeCfgTest: Opt(B),
  allowedNoStdDeps: Opt(A(AllowedNoStdDep)),
  allowedFeatures: Opt(A(AllowedCrateFeature)),
  allowedCrateTypes: Opt(A(AllowedCrateType)),
  maxFileBytes: Opt(
    S.Int.check(S.isBetween({ minimum: 1, maximum: MAX_CRATE_FILE_BYTES }))
  ),
  workspace: Opt(RepoPath),
  request: Opt(RepoPath),
});
const Realize = St({
  check: Opt(Lit(["audit", "verify"])),
  crates: A(Crate),
  toolchainPins: Opt(St({ charonCommit: Opt(NE), aeneasVersion: Opt(NE) })),
}).check(
  F(
    ({ check, crates }) =>
      Arr.every(
        crates,
        ({ request, workspace }) =>
          (request !== undefined) === (check === "verify") &&
          (workspace === undefined || check === "verify")
      ) ||
      'realize.check "verify" needs a request for every crate; request and workspace need realize.check "verify"'
  )
);
const AssayTargetName = NE.check(
  F((s: string) => Str.trim(s) === s || "whitespace in Assay target")
);
const hasControlChars = (s: string): boolean => /\p{Cc}/u.test(s);
const isStrictConfinedPath = (p: string): boolean =>
  isConfinedPath(p) &&
  !hasControlChars(p) &&
  !Arr.some(Str.split("/")(p), (s) => s === "" || s === "." || s === "..");
const StrictRepoPath = NE.check(
  F((p: string) => isStrictConfinedPath(p) || "path escapes repo root"),
  F((p: string) => !Str.startsWith("-")(p) || "path must not start with '-'")
).pipe(S.brand("StrictRepoPath"));
const SafeText = NE.check(
  F(
    (s: string) =>
      (!hasControlChars(s) && Str.trim(s) !== "") ||
      "blank or control character not allowed"
  )
);
const ConfigToken = SafeText.check(
  F((s: string) => Str.trim(s) === s || "leading or trailing whitespace")
);
const NonFlagToken = ConfigToken.check(
  F((s: string) => !Str.startsWith("-")(s) || "leading '-' is not allowed")
);
const AuditTimeoutMs = S.Int.check(
  S.isBetween({ minimum: 1, maximum: 3_600_000 })
);
const TraceToleranceSpec = ConfigToken.check(
  F(
    (s: string) =>
      textPrimitiveOps.isValidTraceToleranceSpec(s) ||
      "invalid trace tolerance spec"
  )
);
const TraceSeed = U([S.Finite, SafeText]);
export const ConfiguredGate = St({
  kind: L("boundary"),
  input: StrictRepoPath,
});
export type ConfiguredGate = typeof ConfiguredGate.Type;
const configuredGateKey = (g: ConfiguredGate) => `boundary:${g.input}`;
export const ContractLockCheckConfig = St({
  manifest: StrictRepoPath,
  baseManifest: Opt(StrictRepoPath),
  observed: Opt(StrictRepoPath),
});
export type ContractLockCheckConfig = typeof ContractLockCheckConfig.Type;
export const TraceDiffCheckConfig = St({
  seam: NonFlagToken,
  refTrace: Opt(StrictRepoPath),
  portTrace: Opt(StrictRepoPath),
  refCmd: Opt(SafeText),
  portCmd: Opt(SafeText),
  refEntry: Opt(StrictRepoPath),
  portEntry: Opt(StrictRepoPath),
  negativeControlTrace: Opt(StrictRepoPath),
  negativeControlCmd: Opt(SafeText),
  negativeControlEntry: Opt(StrictRepoPath),
  tolerance: Opt(TraceToleranceSpec),
  float32: Opt(B),
  fieldTolerance: Opt(
    S.Record(ConfigToken, TraceToleranceSpec).check(
      F(
        (r) =>
          (Rec.keys(r).length > 0 &&
            Arr.every(
              Rec.keys(r),
              (k) => !Str.includes(",")(k) && !Str.includes("=")(k)
            )) ||
          "fieldTolerance must be non-empty without ',' or '=' in keys"
      )
    )
  ),
  minTicks: Opt(Pos),
  maxTicks: Opt(Pos),
  seed: Opt(TraceSeed),
  timeoutMs: Opt(Pos),
  auditTimeoutMs: Opt(AuditTimeoutMs),
  requireStateRevisit: Opt(B),
  outReceipt: Opt(StrictRepoPath),
  outVector: Opt(StrictRepoPath),
}).check(
  F((d) => {
    if ((d.refTrace === undefined) === (d.refCmd === undefined))
      return "traceChecks.diffs entry needs exactly one of refTrace or refCmd";
    if ((d.portTrace === undefined) === (d.portCmd === undefined))
      return "traceChecks.diffs entry needs exactly one of portTrace or portCmd";
    if (
      d.negativeControlTrace !== undefined &&
      d.negativeControlCmd !== undefined
    )
      return "traceChecks.diffs entry allows at most one negative control source";
    if (
      d.negativeControlEntry !== undefined &&
      d.negativeControlTrace === undefined &&
      d.negativeControlCmd === undefined
    )
      return "negativeControlEntry requires negativeControlTrace or negativeControlCmd";
    if (
      d.float32 === true &&
      (d.tolerance === undefined || !Str.startsWith("ulp:")(d.tolerance))
    )
      return "float32 requires a ulp tolerance";
    if (
      d.minTicks !== undefined &&
      d.maxTicks !== undefined &&
      d.minTicks > d.maxTicks
    )
      return "minTicks must be <= maxTicks";
    if (
      d.outReceipt !== undefined &&
      d.outVector !== undefined &&
      d.outReceipt === d.outVector
    )
      return "outReceipt and outVector must differ";
    return true;
  })
);
export type TraceDiffCheckConfig = typeof TraceDiffCheckConfig.Type;
export const TraceAuditCheckConfig = St({
  manifest: StrictRepoPath,
  receipts: Opt(
    S.NonEmptyArray(StrictRepoPath).check(
      F((rs) => isUnique(rs) || "duplicate trace audit receipt path")
    )
  ),
  auditTimeoutMs: Opt(AuditTimeoutMs),
});
export type TraceAuditCheckConfig = typeof TraceAuditCheckConfig.Type;
export const TraceChecksConfig = St({
  diffs: Opt(
    S.NonEmptyArray(TraceDiffCheckConfig).check(
      F(
        (ds) =>
          isUnique(Arr.map(ds, (d) => d.seam)) ||
          "duplicate traceChecks.diffs seam"
      ),
      F((ds) => {
        const outs: Array<string> = [];
        for (const d of ds) {
          if (d.outReceipt !== undefined) outs.push(d.outReceipt);
          if (d.outVector !== undefined) outs.push(d.outVector);
        }
        return isUnique(outs) || "duplicate traceChecks.diffs output path";
      })
    )
  ),
  audits: Opt(
    S.NonEmptyArray(TraceAuditCheckConfig).check(
      F(
        (as) =>
          isUnique(Arr.map(as, (a) => a.manifest)) ||
          "duplicate traceChecks.audits manifest"
      )
    )
  ),
}).check(
  F(
    (t) =>
      t.diffs !== undefined ||
      t.audits !== undefined ||
      "traceChecks must declare diffs or audits"
  )
);
export type TraceChecksConfig = typeof TraceChecksConfig.Type;
export const AntiTheaterBinding = St({
  moduleName: AssayTargetName,
  target: AssayTargetName,
  theorem: AssayTargetName,
  entry: AssayTargetName,
  seed: S.Int,
  artifactPath: RepoPath,
});
export type AntiTheaterBinding = typeof AntiTheaterBinding.Type;
export const decodeAntiTheaterBindingJson = (raw: string) =>
  S.decodeResult(S.fromJsonString(AntiTheaterBinding))(raw, strict);
export const GovernedModule = NE.check(
  F(
    (s: string) =>
      (!Str.startsWith(".")(s) && !/\s/u.test(s)) ||
      "governed module must be a package, repo path, or Rust path, never a relative specifier"
  )
);
const RESERVED_LEAN_DEP_ROOTS = new Set(["Init", "Lean", "Std", "Lake"]);
const LeanDepRoot = NE.check(
  F(
    (s: string) =>
      (/^[A-Za-z_][A-Za-z0-9_']*$/u.test(s) &&
        !RESERVED_LEAN_DEP_ROOTS.has(s)) ||
      "invalid or reserved Lean dependency root"
  )
);
export const VerifierLeanDep = St({
  root: LeanDepRoot,
  sha256: Sha256Digest,
  meta: Opt(B),
});
export type VerifierLeanDep = typeof VerifierLeanDep.Type;
const ProofseamConfigRaw = St({
  version: L(1),
  mode: ProofseamMode.pipe(
    S.withDecodingDefaultKey(Effect.succeed("advisory" as const))
  ),
  witness: Opt(
    St({
      specRoots: Opt(A(RepoPath)),
      baseline: Opt(RepoPath),
      immutability: Opt(B),
      theorems: Opt(A(NE)),
      include: Opt(SourceGlobs),
      exclude: Opt(SourceGlobs),
      mathPaths: Opt(SourceGlobs),
      governedConfigModules: Opt(A(GovernedModule)),
      liveStateCalls: Opt(A(NE)),
    })
  ),
  realize: Opt(Realize),
  verifier: Opt(
    St({
      leanRoots: Opt(S.NonEmptyArray(RepoPath)),
      leanPaths: Opt(
        S.NonEmptyArray(StrictRepoPath).check(
          F((ps) => isUnique(ps) || "duplicate verifier.leanPaths entry")
        )
      ),
      leanDeps: Opt(
        S.NonEmptyArray(VerifierLeanDep).check(
          F(
            (ds) =>
              isUnique(Arr.map(ds, (d) => d.root)) ||
              "duplicate verifier.leanDeps root"
          )
        )
      ),
      maxTcbLoc: Opt(Pos),
      checkEmitters: Opt(B),
      assayTargets: Opt(S.NonEmptyArray(AssayTargetName)),
      assaySamples: Opt(
        S.Int.check(S.isBetween({ minimum: 1, maximum: 100_000 }))
      ),
      antiTheater: Opt(
        S.NonEmptyArray(AntiTheaterBinding).check(
          F(
            (bs) =>
              isUnique(Arr.map(bs, (b) => `${b.moduleName} ${b.target}`)) ||
              "duplicate anti-theater binding"
          )
        )
      ),
    }).check(
      F(
        (v) =>
          (v.leanDeps === undefined) === (v.leanPaths === undefined) ||
          "verifier.leanPaths and verifier.leanDeps must be configured together"
      )
    )
  ),
  gates: Opt(
    S.NonEmptyArray(ConfiguredGate).check(
      F(
        (gs) =>
          isUnique(Arr.map(gs, configuredGateKey)) ||
          "duplicate gate declaration"
      )
    )
  ),
  contractLocks: Opt(
    S.NonEmptyArray(ContractLockCheckConfig).check(
      F(
        (ls) =>
          isUnique(Arr.map(ls, (l) => l.manifest)) ||
          "duplicate contract lock manifest"
      )
    )
  ),
  traceChecks: Opt(TraceChecksConfig),
});
export const ProofseamConfig = Object.assign(
  S.Unknown.check(
    F((v: unknown) => textPrimitiveOps.configPrecheckError(v))
  ).pipe(S.decodeTo(ProofseamConfigRaw)),
  {
    fields: ProofseamConfigRaw.fields,
    mapFields: ProofseamConfigRaw.mapFields.bind(ProofseamConfigRaw),
  }
);
export type ProofseamConfig = typeof ProofseamConfig.Type;
export const ProofseamConfigJson = S.fromJsonString(ProofseamConfig);
export const decodeProofseamConfig = (raw: string) =>
  Result.flatMap(parseStrictJson(raw), (json) =>
    S.decodeResult(ProofseamConfig)(json, strict)
  );
export const formatObligationBudgetMessage = (
  detail: ObligationBudgetDetail
): string =>
  `Unresolved proof obligation: work-limit budget exhausted (${String(detail.steps)} steps used, limit ${String(detail.workLimit)}). Split the file or simplify the obligation so analysis finishes within budget.`;
export const isBaselinable = (
  finding: ProofseamDiagnosticCode | DiagnosticFinding
): boolean => {
  if (typeof finding !== "string" && finding.refusal === true) return false;
  const code = typeof finding === "string" ? finding : finding.code;
  return code !== "PROOFSEAM_ANALYZER_REFUSAL";
};
const Entry = St({
  file: NE,
  codes: A(
    ProofseamDiagnosticCode.check(
      F((code) => isBaselinable(code) || "an analyzer refusal has no baseline")
    )
  ),
});
type BaselineEntry = typeof Entry.Type;
const dOf = (es: ReadonlyArray<BaselineEntry>) =>
  digestOf("baseline/1", [Arr.map(es, (e) => [e.file, e.codes])]);
export const BaselineManifest = St({
  schemaVersion: L("proofseam-baseline/1"),
  entries: A(Entry),
  digest: Sha256Digest,
}).check(
  F(
    (m) =>
      (kit.keysSorted(m.entries, (e) => e.file) &&
        !Arr.some(
          m.entries,
          (e) => e.codes.length === 0 || !strictlySortedStrings(e.codes)
        ) &&
        m.digest === dOf(m.entries)) ||
      "bad baseline"
  )
);
export type BaselineManifest = typeof BaselineManifest.Type;
const addCodes = (
  map: Map<string, Set<ProofseamDiagnosticCode>>,
  file: string,
  codes: ReadonlyArray<ProofseamDiagnosticCode>
) => map.set(file, new Set([...(map.get(file) ?? []), ...codes]));
export const makeBaselineManifest = (entries: ReadonlyArray<BaselineEntry>) => {
  const byF = new Map<string, Set<ProofseamDiagnosticCode>>();
  for (const e of entries)
    if (e.codes.length > 0) addCodes(byF, e.file, e.codes);
  const norm = kit.sortBy(
    Arr.map([...byF.entries()], ([file, cs]) => ({
      file,
      codes: Arr.sort([...cs], Order.String),
    })),
    (e) => e.file
  );
  return S.decodeResult(BaselineManifest)({
    schemaVersion: "proofseam-baseline/1" as const,
    entries: norm,
    digest: dOf(norm),
  });
};
export const ratchetBaseline = (i: {
  readonly baseline: BaselineManifest;
  readonly findings: ReadonlyArray<DiagnosticFinding>;
  readonly scope?: SourceScope | undefined;
  readonly separator?: string | undefined;
}) => {
  const separator = i.separator ?? "/";
  const baseMap = new Map<string, Set<ProofseamDiagnosticCode>>();
  for (const e of i.baseline.entries)
    addCodes(baseMap, toSourcePath({ path: e.file, separator }), e.codes);
  const foundMap = new Map<string, Set<ProofseamDiagnosticCode>>();
  const regressions: Array<DiagnosticFinding> = [];
  const refused = new Set<string>();
  const added = new Set<string>();
  for (const finding of i.findings) {
    const f = {
      ...finding,
      file: toSourcePath({ path: finding.file, separator }),
    };
    addCodes(foundMap, f.file, [f.code]);
    const allowed = baseMap.get(f.file);
    if (!allowed) added.add(f.file);
    const refusal = !isBaselinable(f);
    if (refusal) refused.add(f.file);
    if (refusal || !allowed?.has(f.code)) regressions.push(f);
  }
  const resolved: Array<string> = [];
  const remaining: Array<BaselineEntry> = [];
  for (const [file, codes] of baseMap) {
    const e = { file, codes: [...codes] };
    if (!isInSourceScope({ scope: i.scope ?? {}, file: e.file })) {
      remaining.push(e);
      continue;
    }
    const kept = Arr.filter(
      e.codes,
      (c) => refused.has(e.file) || (foundMap.get(e.file)?.has(c) ?? false)
    );
    if (kept.length === 0) resolved.push(e.file);
    else remaining.push({ file: e.file, codes: kept });
  }
  return {
    ok: regressions.length === 0,
    regressions,
    addedUnsealed: Arr.sort([...added], Order.String),
    resolved,
    next: makeBaselineManifest(remaining),
  };
};
