import { createHash } from "node:crypto";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import { dual } from "effect/Function";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";
declare global {
  interface String {
    isWellFormed(): boolean;
  }
}
const isWellFormed = (s: string): boolean => s.isWellFormed();
const wf = isWellFormed;
const wellFormed = S.makeFilter((s: string) => isWellFormed(s) || "bad UTF-16");
export const WellFormedText = S.String.check(wellFormed);
export const WellFormedString = S.NonEmptyString.check(wellFormed);
const NE = WellFormedString;
const Txt = WellFormedText;
export const VerifierBackendKind = S.Literals(["lean4", "independent-kernel"]);
export type VerifierBackendKind = typeof VerifierBackendKind.Type;
const hashParts = (xs: ReadonlyArray<string>): Sha256Digest =>
  sha256Digest(
    Arr.join(
      Arr.map(xs, (p) => `${String(p.length)}:${p},`),
      ""
    )
  );
export const DepNodeId = NE.pipe(S.brand("DepNodeId"));
export type DepNodeId = typeof DepNodeId.Type;
export const Sha256Digest = NE.check(S.isPattern(/^sha256:[0-9a-f]{64}$/));
export type Sha256Digest = typeof Sha256Digest.Type;
export const sha256Digest = (content: string | Uint8Array): Sha256Digest =>
  `sha256:${createHash("sha256").update(content).digest("hex")}`;
export const DepNodeKind = S.Literals(["module", "theorem"]);
export type DepNodeKind = typeof DepNodeKind.Type;
export const DepNode = S.Struct({
  id: DepNodeId,
  kind: DepNodeKind,
  contentHash: Sha256Digest,
  deps: S.Array(DepNodeId),
}).check(
  S.makeFilter(
    (n) =>
      (new Set(n.deps).size === n.deps.length && !Arr.contains(n.deps, n.id)) ||
      "bad deps"
  )
);
export type DepNode = typeof DepNode.Type;
export const ToolchainPin = S.Struct({
  toolchain: NE,
  backend: VerifierBackendKind,
  kernelVersion: NE,
});
export type ToolchainPin = typeof ToolchainPin.Type;
const hashKey = (
  id: DepNodeId,
  kind: DepNodeKind,
  ch: Sha256Digest,
  p: ToolchainPin
): Sha256Digest =>
  hashParts([
    "proofseam:merkle-cache/1",
    id,
    kind,
    ch,
    p.toolchain,
    p.backend,
    p.kernelVersion,
  ]);
export const MerkleCacheKey = S.Struct({
  schemaVersion: S.Literal("merkle-cache/1"),
  targetId: DepNodeId,
  targetKind: DepNodeKind,
  closureHash: Sha256Digest,
  pin: ToolchainPin,
  cacheKey: Sha256Digest,
}).check(
  S.makeFilter(
    (e) =>
      e.cacheKey === hashKey(e.targetId, e.targetKind, e.closureHash, e.pin) ||
      "mismatch"
  )
);
export type MerkleCacheKey = typeof MerkleCacheKey.Type;
export const MerkleDagError = S.TaggedUnion({
  DuplicateNode: { nodeId: DepNodeId },
  MissingNode: { nodeId: DepNodeId },
  CycleDetected: { path: S.NonEmptyArray(DepNodeId) },
  IllFormedString: { field: NE },
});
export type MerkleDagError = typeof MerkleDagError.Type;
const fail = (err: MerkleDagError) => Result.fail<MerkleDagError>(err);
const miss = (nodeId: DepNodeId) => fail({ _tag: "MissingNode", nodeId });
const ill = (field: string) => fail({ _tag: "IllFormedString", field });
const depsOf = (n: DepNode) => Arr.dedupe(Arr.sort(n.deps, Order.String));
type DagInput = {
  readonly nodes: ReadonlyArray<DepNode>;
  readonly pin: ToolchainPin;
};
const resolveTargets = (
  { nodes, pin }: DagInput,
  targets: ReadonlyArray<DepNodeId>
): Result.Result<ReadonlyMap<DepNodeId, MerkleCacheKey>, MerkleDagError> => {
  if (!wf(pin.toolchain) || !wf(pin.kernelVersion)) return ill("pin");
  const byId = new Map<DepNodeId, DepNode>();
  for (const n of nodes) {
    if (!wf(n.id) || !wf(n.contentHash) || !Arr.every(n.deps, wf))
      return ill("node");
    if (byId.has(n.id)) return fail({ _tag: "DuplicateNode", nodeId: n.id });
    byId.set(n.id, n);
  }
  const memo = new Map<DepNodeId, Sha256Digest>();
  const out = new Map<DepNodeId, MerkleCacheKey>();
  for (const tid of targets) {
    if (!wf(tid)) return ill("targetId");
    const root = byId.get(tid);
    if (root === undefined) return miss(tid);
    if (!memo.has(tid)) {
      const work = [{ n: root, ds: depsOf(root), i: 0 }];
      const vis = new Map<DepNodeId, number>([[tid, 0]]);
      while (work.length > 0) {
        const top = work[work.length - 1];
        if (top === undefined) break;
        if (top.i < top.ds.length) {
          const d = top.ds[top.i];
          top.i += 1;
          if (d === undefined || memo.has(d)) continue;
          const ch = byId.get(d);
          if (ch === undefined) return miss(d);
          const at0 = vis.get(d);
          if (at0 !== undefined)
            return fail({
              _tag: "CycleDetected",
              path: [d, ...Arr.map(work.slice(at0 + 1), (f) => f.n.id), d],
            });
          vis.set(d, work.length);
          work.push({ n: ch, ds: depsOf(ch), i: 0 });
        } else {
          work.pop();
          const { n, ds } = top;
          vis.delete(n.id);
          const ps = Arr.flatMap(ds, (d) => [d, memo.get(d) ?? ""]);
          memo.set(
            n.id,
            hashParts([
              "proofseam:merkle-node/1",
              n.id,
              n.kind,
              n.contentHash,
              ...ps,
            ])
          );
        }
      }
    }
    const ch = memo.get(tid);
    if (ch === undefined) return miss(tid);
    const cacheKey = hashKey(root.id, root.kind, ch, pin);
    out.set(tid, {
      schemaVersion: "merkle-cache/1",
      targetId: root.id,
      targetKind: root.kind,
      closureHash: ch,
      pin,
      cacheKey,
    });
  }
  return Result.succeed(out);
};
export const computeMerkleCacheKey = (
  input: DagInput & { readonly targetId: DepNodeId }
): Result.Result<MerkleCacheKey, MerkleDagError> =>
  Result.flatMap(resolveTargets(input, [input.targetId]), (m) => {
    const key = m.get(input.targetId);
    return key === undefined ? miss(input.targetId) : Result.succeed(key);
  });
export const TRUST_STATUSES = [
  "unknown",
  "unreviewed",
  "agent-reviewed",
  "reviewed",
  "enforced",
  "proved",
] as const;
export const TrustStatus = S.Literals(TRUST_STATUSES);
export type TrustStatus = typeof TrustStatus.Type;
const TRUST_STATUS_RANK = {
  unknown: 0,
  unreviewed: 1,
  "agent-reviewed": 2,
  reviewed: 3,
  enforced: 4,
  proved: 5,
} as const satisfies Record<TrustStatus, number>;
export const isSettledTrustStatus = (status: TrustStatus): boolean =>
  TRUST_STATUS_RANK[status] >= TRUST_STATUS_RANK.reviewed;
export const ASSURANCE_RUNGS = [
  "Differential",
  "SMT-Bounded",
  "Kernel-Proven",
] as const;
export const AssuranceRung = S.Literals(ASSURANCE_RUNGS);
export type AssuranceRung = typeof AssuranceRung.Type;
const RUNG_RANK = {
  Differential: 1,
  "SMT-Bounded": 2,
  "Kernel-Proven": 3,
} as const satisfies Record<AssuranceRung, number>;
export const rungRank = (rung: AssuranceRung): number => RUNG_RANK[rung];
export const satisfiesRung: {
  (required: AssuranceRung): (actual: AssuranceRung) => boolean;
  (actual: AssuranceRung, required: AssuranceRung): boolean;
} = dual(
  2,
  (actual: AssuranceRung, required: AssuranceRung): boolean =>
    RUNG_RANK[actual] >= RUNG_RANK[required]
);
const encodeJson = S.encodeSync(S.fromJsonString(S.Json));
export const digestOf: {
  (parts: ReadonlyArray<S.Json>): (tag: string) => Sha256Digest;
  (tag: string, parts: ReadonlyArray<S.Json>): Sha256Digest;
} = dual(2, (tag: string, parts: ReadonlyArray<S.Json>): Sha256Digest =>
  sha256Digest(encodeJson([`proofseam:${tag}`, ...parts]))
);
export const strictlySorted: {
  <A>(order: Order.Order<A>): (xs: ReadonlyArray<A>) => boolean;
  <A>(xs: ReadonlyArray<A>, order: Order.Order<A>): boolean;
} = dual(2, <A>(xs: ReadonlyArray<A>, order: Order.Order<A>): boolean =>
  Arr.every(xs, (x, i) => i === 0 || order(xs[i - 1] ?? x, x) === -1)
);
export const strictlySortedStrings = (xs: ReadonlyArray<string>): boolean =>
  strictlySorted(xs, Order.String);
export const meetsPercent: {
  (denominator: number, minPercent: number): (numerator: number) => boolean;
  (numerator: number, denominator: number, minPercent: number): boolean;
} = dual(
  3,
  (numerator: number, denominator: number, minPercent: number): boolean =>
    BigInt(numerator) * 100n >= BigInt(denominator) * BigInt(minPercent)
);
export const PROOFSEAM_CONFIG_FILE = "proofseam.json";
export const MAX_CRATE_FILE_BYTES = 2_097_152;
const confined = (p: string) =>
  !Str.startsWith("/")(p) &&
  !Str.includes("\\")(p) &&
  !Str.includes("\0")(p) &&
  !/^[A-Za-z]:/u.test(p) &&
  !Arr.contains(Str.split("/")(p), "..");
export const RepoRelativePath = WellFormedString.check(
  S.makeFilter((p: string) => confined(p) || "path escapes repo root")
).pipe(S.brand("RepoRelativePath"));
export type RepoRelativePath = typeof RepoRelativePath.Type;
export const ProofseamMode = S.Literals(["advisory", "gate"]);
export type ProofseamMode = typeof ProofseamMode.Type;
export const WitnessConfig = S.Struct({
  specRoots: S.optionalKey(S.Array(RepoRelativePath)),
  baseline: S.optionalKey(RepoRelativePath),
  immutability: S.optionalKey(S.Boolean),
  theorems: S.optionalKey(S.Array(WellFormedString)),
});
export type WitnessConfig = typeof WitnessConfig.Type;
export const RealizeCrateConfig = S.Struct({
  path: RepoRelativePath,
  trimWorkspace: S.optionalKey(S.Boolean),
  excludeCfgTest: S.optionalKey(S.Boolean),
  maxFileBytes: S.optionalKey(
    S.Int.check(S.isBetween({ minimum: 1, maximum: MAX_CRATE_FILE_BYTES }))
  ),
});
export type RealizeCrateConfig = typeof RealizeCrateConfig.Type;
export const RealizeConfig = S.Struct({
  crates: S.Array(RealizeCrateConfig),
});
export type RealizeConfig = typeof RealizeConfig.Type;
export const ProofseamConfig = S.Struct({
  version: S.Literal(1),
  mode: ProofseamMode.pipe(
    S.withDecodingDefaultKey(Effect.succeed("advisory" as const))
  ),
  witness: S.optionalKey(WitnessConfig),
  realize: S.optionalKey(RealizeConfig),
});
export type ProofseamConfig = typeof ProofseamConfig.Type;
export const ProofseamConfigJson = S.fromJsonString(ProofseamConfig);
export const decodeProofseamConfig = (raw: string) =>
  S.decodeResult(ProofseamConfigJson)(raw, {
    onExcessProperty: "error",
  });
const NonNegativeInt = S.Int.check(S.isGreaterThanOrEqualTo(0));
export const AuditSurfaceMetrics = S.Struct({
  customDefCount: NonNegativeInt,
  atomicAssumptionCount: NonNegativeInt,
  internalAxiomViolations: S.Array(WellFormedString),
  specAndAssumptionsLoc: NonNegativeInt,
  proofMachineryLoc: NonNegativeInt,
});
export type AuditSurfaceMetrics = typeof AuditSurfaceMetrics.Type;
export const CopyEnumStatus = S.Union([
  S.Struct({
    status: S.Literals(["compared", "support", "reached"]),
  }),
  S.Struct({
    status: S.Literal("left-out"),
    reason: WellFormedString,
  }),
]);
export type CopyEnumStatus = typeof CopyEnumStatus.Type;
export const CompiledDefKind = S.Literals([
  "def",
  "abbrev",
  "instance",
  "opaque",
]);
export type CompiledDefKind = typeof CompiledDefKind.Type;
export const CompiledDefAuditEntry = S.Struct({
  name: WellFormedString,
  moduleName: WellFormedString,
  kind: CompiledDefKind,
  bodyDigest: Sha256Digest,
  referencedByTheorems: S.Array(WellFormedString),
  copyStatus: CopyEnumStatus,
  duplicateCopies: S.Array(WellFormedString),
});
export type CompiledDefAuditEntry = typeof CompiledDefAuditEntry.Type;
export const ProofseamDiagnosticCode = S.Literals([
  "PROOFSEAM_FORBIDDEN_SYNTAX",
  "PROOFSEAM_UNEXPECTED_AXIOM",
  "PROOFSEAM_NONDETERMINISM",
  "PROOFSEAM_UNSAFE_CODE",
  "PROOFSEAM_BASELINE_REGRESSION",
]);
export type ProofseamDiagnosticCode = typeof ProofseamDiagnosticCode.Type;
export const RepairRecipe = S.Struct({
  code: ProofseamDiagnosticCode,
  category: S.Literals(["verifier", "boundary", "baseline"]),
  title: NE,
  summary: NE,
  before: NE,
  after: NE,
});
export type RepairRecipe = typeof RepairRecipe.Type;
export interface DiagnosticFinding {
  readonly code: ProofseamDiagnosticCode;
  readonly severity: "error" | "warning";
  readonly file: string;
  readonly line?: number;
  readonly message: string;
}
const RECIPES: ReadonlyArray<RepairRecipe> = [
  {
    code: "PROOFSEAM_FORBIDDEN_SYNTAX",
    category: "verifier",
    title: "Forbidden Lean syntax",
    summary: "Remove sorry/admit/skipKernelTC.",
    before: "theorem ok := by sorry",
    after: "theorem ok := trivial",
  },
  {
    code: "PROOFSEAM_UNEXPECTED_AXIOM",
    category: "verifier",
    title: "Unexpected axiom",
    summary: "Replace axiom with a proved theorem.",
    before: "axiom ok : P",
    after: "theorem ok : P := by omega",
  },
  {
    code: "PROOFSEAM_NONDETERMINISM",
    category: "boundary",
    title: "Nondeterministic global",
    summary: "Use Effect Clock or Random.",
    before: "Date.now()",
    after: "yield* Clock.currentTimeMillis",
  },
  {
    code: "PROOFSEAM_UNSAFE_CODE",
    category: "boundary",
    title: "Unsafe/dynamic code",
    summary: "Remove eval or new Function.",
    before: "new Function('x', 'return x')",
    after: "(x: number) => x",
  },
  {
    code: "PROOFSEAM_BASELINE_REGRESSION",
    category: "baseline",
    title: "Baseline regression",
    summary: "Fix finding; baselines never regress.",
    before: "New finding in sealed file",
    after: "Resolve finding in sealed file",
  },
];
export const DIAGNOSTIC_REGISTRY: ReadonlyMap<
  ProofseamDiagnosticCode,
  RepairRecipe
> = new Map(Arr.map(RECIPES, (rec) => [rec.code, rec] as const));
export const explainDiagnostic = (code: string): Option.Option<RepairRecipe> =>
  S.is(ProofseamDiagnosticCode)(code)
    ? Option.fromNullishOr(DIAGNOSTIC_REGISTRY.get(code))
    : Option.none();
export const formatExplain = (x: RepairRecipe): string =>
  `${x.code} [${x.category}] - ${x.title}\n${x.summary}\nBefore: ${x.before}\nAfter:  ${x.after}`;
const Entry = S.Struct({ file: NE, codes: S.Array(ProofseamDiagnosticCode) });
type BaselineEntry = typeof Entry.Type;
const dOf = (es: ReadonlyArray<BaselineEntry>) =>
  digestOf("baseline/1", [Arr.map(es, (e) => [e.file, e.codes])]);
export const BaselineManifest = S.Struct({
  schemaVersion: S.Literal("proofseam-baseline/1"),
  entries: S.Array(Entry),
  digest: Sha256Digest,
}).check(
  S.makeFilter(
    (m) =>
      (strictlySortedStrings(Arr.map(m.entries, (e) => e.file)) &&
        !Arr.some(
          m.entries,
          (e) => e.codes.length === 0 || !strictlySortedStrings(e.codes)
        ) &&
        m.digest === dOf(m.entries)) ||
      "bad baseline"
  )
);
export type BaselineManifest = typeof BaselineManifest.Type;
export const makeBaselineManifest = (entries: ReadonlyArray<BaselineEntry>) => {
  const byF = new Map<string, Set<ProofseamDiagnosticCode>>();
  for (const e of entries)
    if (e.codes.length > 0)
      byF.set(e.file, new Set([...(byF.get(e.file) ?? []), ...e.codes]));
  const norm = Arr.sort(
    Arr.map([...byF.entries()], ([file, cs]) => ({
      file,
      codes: Arr.sort([...cs], Order.String),
    })),
    Order.mapInput(Order.String, (e: BaselineEntry) => e.file)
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
}) => {
  const baseMap = new Map(
    Arr.map(i.baseline.entries, (e) => [e.file, new Set(e.codes)] as const)
  );
  const foundMap = new Map<string, Set<ProofseamDiagnosticCode>>();
  const regressions: Array<DiagnosticFinding> = [];
  const addedSet = new Set<string>();
  for (const f of i.findings) {
    foundMap.set(f.file, new Set([...(foundMap.get(f.file) ?? []), f.code]));
    const allowed = baseMap.get(f.file);
    if (!allowed) addedSet.add(f.file);
    if (!allowed?.has(f.code)) regressions.push(f);
  }
  const [resolved, remaining] = [
    [] as Array<string>,
    [] as Array<BaselineEntry>,
  ];
  for (const e of i.baseline.entries) {
    const kept = Arr.filter(
      e.codes,
      (c) => foundMap.get(e.file)?.has(c) ?? false
    );
    if (kept.length === 0) resolved.push(e.file);
    else remaining.push({ file: e.file, codes: kept });
  }
  return {
    ok: regressions.length === 0,
    regressions,
    addedUnsealed: Arr.sort([...addedSet], Order.String),
    resolved,
    next: makeBaselineManifest(remaining),
  };
};
const [St, A, F, U] = [S.Struct, S.Array, S.makeFilter, S.TaggedUnion];
const N0 = S.Int.check(S.isGreaterThanOrEqualTo(0));
const Unit = S.Finite.check(S.isBetween({ minimum: 0, maximum: 1 }));
const IntS = S.String.check(S.isPattern(/^(?:0|-?[1-9][0-9]*)$/));
const HexS = S.String.check(S.isPattern(/^(?:[0-9a-f]{2})*$/));
type TV =
  | { readonly _tag: "none" }
  | { readonly _tag: "bool"; readonly value: boolean }
  | { readonly _tag: "int" | "str" | "bytes" | "enum"; readonly value: string }
  | { readonly _tag: "list" | "tuple"; readonly value: ReadonlyArray<TV> }
  | { readonly _tag: "struct"; readonly value: Record<string, TV> };
export type TaggedValue = TV;
const isNE = S.is(NE);
const recKey = F(
  (r: Record<string, TV>) => Arr.every(Rec.keys(r), isNE) || "k"
);
export const TaggedValue: S.Codec<TV> = S.suspend(() =>
  U({
    none: {},
    bool: { value: S.Boolean },
    int: { value: IntS },
    str: { value: Txt },
    bytes: { value: HexS },
    list: { value: A(TaggedValue) },
    tuple: { value: A(TaggedValue) },
    struct: { value: S.Record(S.String, TaggedValue).check(recKey) },
    enum: { value: NE },
  })
);
export const WorkerRequest = U({
  echo: { value: TaggedValue },
  eval: { input: TaggedValue },
  check_q: { input: TaggedValue, output: TaggedValue },
});
export const WorkerReply = U({
  ok: { value: TaggedValue },
  err: { code: NE, message: NE },
});
export const HarnessCheckReport = St({
  preflight: S.Boolean,
  codecEcho: S.Boolean,
  determinism: S.Boolean,
  fixtureCitation: S.Boolean,
  targetInvocation: S.Boolean,
  acceptanceRate: S.Boolean,
  mutantKill: S.Boolean,
  failures: A(NE),
  acceptRate: Unit,
  mutantKillRate: S.NullOr(Unit),
  plantedMutantsTotal: N0,
  plantedMutantsKilled: N0,
  durationMs: N0,
}).check(
  F((r) => r.plantedMutantsKilled <= r.plantedMutantsTotal || "mutants")
);
const Kind = S.Literals([
  "value_mismatch",
  "error_mismatch",
  "refusal_asymmetry",
  "postcondition_violation",
  "protocol_error",
]);
export const DifferentialStatus = S.Literals(["conclusive", "inconclusive"]);
export type DifferentialStatus = typeof DifferentialStatus.Type;
export const DifferentialSummary = St({
  total: N0,
  accepted: N0,
  agreed: N0,
  discrepancies: N0,
  inconclusive: S.optionalKey(N0),
  status: S.optionalKey(DifferentialStatus),
  acceptRate: Unit,
  mutantKillRate: S.NullOr(Unit),
  durationMs: N0,
  counterexamples: A(
    St({
      kind: Kind,
      shrunk: TaggedValue,
      left: WorkerReply,
      right: WorkerReply,
      steps: N0,
    })
  ),
}).check(
  F((s) => {
    const inc = s.inconclusive ?? 0;
    const statusOk =
      s.status === undefined ||
      s.status === (inc > 0 ? "inconclusive" : "conclusive");
    return (
      (Num.between(s.accepted, { minimum: s.agreed, maximum: s.total }) &&
        s.accepted + inc <= s.total &&
        statusOk) ||
      "n"
    );
  })
);
export type WorkerRequest = typeof WorkerRequest.Type;
export type WorkerReply = typeof WorkerReply.Type;
export type HarnessCheckReport = typeof HarnessCheckReport.Type;
export type DiscrepancyKind = typeof Kind.Type;
export type DifferentialSummary = typeof DifferentialSummary.Type;
