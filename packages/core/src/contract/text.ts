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

import {
  isConfinedPath,
  isInSourceScope,
  SourceGlobs,
  type SourceScope,
  toSourcePath,
} from "./source-glob.ts";
import {
  DEFAULT_STRICT_JSON_MAX_DEPTH,
  parseStrictJson,
} from "./strict-json.ts";

declare global {
  interface String {
    isWellFormed(): boolean;
  }
}
const { Struct: St, Array: A, makeFilter: F, optionalKey: Opt } = S;
const { Literal: L, Literals: Lit, Boolean: B, Union: U } = S;
export const Nat = S.Int.check(S.isGreaterThanOrEqualTo(0));
export const Pos = S.Int.check(S.isGreaterThanOrEqualTo(1));
const Unit = S.Finite.check(S.isBetween({ minimum: 0, maximum: 1 }));
export const strict = { onExcessProperty: "error" } as const;
export const decodeStrict =
  <A, I>(s: S.Codec<A, I>) =>
  (x: unknown) =>
    S.decodeUnknownResult(s)(x, strict);
export const parseJson = S.decodeUnknownResult(S.fromJsonString(S.Unknown));
export const isUnique = <T>(xs: ReadonlyArray<T>) =>
  new Set(xs).size === xs.length;
export const by = <T>(k: (a: T) => string) => Order.mapInput(Order.String, k);
export const firstFailure = (ps: ReadonlyArray<readonly [boolean, string]>) => {
  for (const [ok, reason] of ps) if (!ok) return reason;
  return undefined;
};
const wf = (s: string) => s.isWellFormed();
const wfF = F((s: string) => wf(s) || "bad UTF-16");
export const WellFormedText = S.String.check(wfF);
export const WellFormedString = S.NonEmptyString.check(wfF);
const [NE, Txt] = [WellFormedString, WellFormedText];
export const VerifierBackendKind = Lit(["lean4", "independent-kernel"]);
export type VerifierBackendKind = typeof VerifierBackendKind.Type;
export const Sha256Digest = NE.check(S.isPattern(/^sha256:[0-9a-f]{64}$/));
export type Sha256Digest = typeof Sha256Digest.Type;
export const sha256Digest = (c: string | Uint8Array): Sha256Digest =>
  `sha256:${createHash("sha256").update(c).digest("hex")}`;
const hashParts = (xs: ReadonlyArray<string>) =>
  sha256Digest(
    Arr.join(
      Arr.map(xs, (p) => `${String(p.length)}:${p},`),
      ""
    )
  );
export const DepNodeId = NE.pipe(S.brand("DepNodeId"));
export type DepNodeId = typeof DepNodeId.Type;
export const DepNodeKind = Lit(["module", "theorem"]);
export type DepNodeKind = typeof DepNodeKind.Type;
export const DepNode = St({
  id: DepNodeId,
  kind: DepNodeKind,
  contentHash: Sha256Digest,
  deps: A(DepNodeId),
}).check(
  F((n) => (isUnique(n.deps) && !Arr.contains(n.deps, n.id)) || "bad deps")
);
export type DepNode = typeof DepNode.Type;
export const ToolchainPin = St({
  toolchain: NE,
  backend: VerifierBackendKind,
  kernelVersion: NE,
});
export type ToolchainPin = typeof ToolchainPin.Type;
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
  readonly policyDigest?: Sha256Digest | undefined;
};
const resolveTargets = (
  { nodes, pin, policyDigest }: DagInput,
  targets: ReadonlyArray<DepNodeId>
) => {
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
    if (!root) return miss(tid);
    if (!memo.has(tid)) {
      const work = [{ n: root, ds: depsOf(root), i: 0 }];
      const vis = new Map<DepNodeId, number>([[tid, 0]]);
      while (work.length > 0) {
        const top = work[work.length - 1];
        if (!top) break;
        if (top.i < top.ds.length) {
          const d = top.ds[top.i++];
          if (d === undefined || memo.has(d)) continue;
          const ch = byId.get(d);
          if (!ch) return miss(d);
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
          memo.set(
            n.id,
            hashParts([
              "proofseam:merkle-node/1",
              n.id,
              n.kind,
              n.contentHash,
              ...Arr.flatMap(ds, (d) => [d, memo.get(d) ?? ""]),
            ])
          );
        }
      }
    }
    const ch = memo.get(tid);
    if (!ch) return miss(tid);
    out.set(tid, {
      schemaVersion: "merkle-cache/1",
      targetId: root.id,
      targetKind: root.kind,
      closureHash: ch,
      pin,
      ...(policyDigest === undefined ? {} : { policyDigest }),
      cacheKey: hashKey(root.id, root.kind, ch, pin, policyDigest),
    });
  }
  return Result.succeed(out);
};
export const computeMerkleCacheKey = (
  i: DagInput & { readonly targetId: DepNodeId }
): Result.Result<MerkleCacheKey, MerkleDagError> =>
  Result.flatMap(resolveTargets(i, [i.targetId]), (m) => {
    const key = m.get(i.targetId);
    return key === undefined ? miss(i.targetId) : Result.succeed(key);
  });
const TRUST = [
  "unknown",
  "unreviewed",
  "agent-reviewed",
  "reviewed",
  "enforced",
  "proved",
] as const;
export const TrustStatus = Lit(TRUST);
export type TrustStatus = typeof TrustStatus.Type;
export const isSettledTrustStatus = (s: TrustStatus) => TRUST.indexOf(s) >= 3;
export const ASSURANCE_RUNGS = [
  "Differential",
  "SMT-Bounded",
  "Kernel-Proven",
] as const;
export const AssuranceRung = Lit(ASSURANCE_RUNGS);
export type AssuranceRung = typeof AssuranceRung.Type;
export const rungRank = (r: AssuranceRung) => ASSURANCE_RUNGS.indexOf(r) + 1;
export const satisfiesRung: {
  (required: AssuranceRung): (actual: AssuranceRung) => boolean;
  (actual: AssuranceRung, required: AssuranceRung): boolean;
} = dual(2, (a: AssuranceRung, r: AssuranceRung) => rungRank(a) >= rungRank(r));
const encodeJson = S.encodeSync(S.fromJsonString(S.Json));
export const digestOf: {
  (parts: ReadonlyArray<S.Json>): (tag: string) => Sha256Digest;
  (tag: string, parts: ReadonlyArray<S.Json>): Sha256Digest;
} = dual(2, (tag: string, parts: ReadonlyArray<S.Json>) =>
  sha256Digest(encodeJson([`proofseam:${tag}`, ...parts]))
);
export const strictlySorted: {
  <T>(order: Order.Order<T>): (xs: ReadonlyArray<T>) => boolean;
  <T>(xs: ReadonlyArray<T>, order: Order.Order<T>): boolean;
} = dual(2, <T>(xs: ReadonlyArray<T>, o: Order.Order<T>) =>
  Arr.every(xs, (x, i) => i === 0 || o(xs[i - 1] ?? x, x) === -1)
);
export const strictlySortedStrings = (xs: ReadonlyArray<string>) =>
  strictlySorted(xs, Order.String);
export const meetsPercent: {
  (d: number, minPct: number): (n: number) => boolean;
  (n: number, d: number, minPct: number): boolean;
} = dual(
  3,
  (n: number, d: number, minPct: number) =>
    BigInt(n) * 100n >= BigInt(d) * BigInt(minPct)
);
export const kit = {
  uniqueBy: <T>(xs: ReadonlyArray<T>, k: (a: T) => string) =>
    isUnique(Arr.map(xs, k)),
  sortBy: <T>(xs: ReadonlyArray<T>, k: (a: T) => string) => Arr.sort(xs, by(k)),
  keysSorted: <T>(xs: ReadonlyArray<T>, k: (a: T) => string) =>
    strictlySortedStrings(Arr.map(xs, k)),
  refusals: <K extends string>(
    cs: ReadonlyArray<K>,
    fn: (c: K) => string | undefined
  ) =>
    Arr.flatMap(cs, (check) => {
      const reason = fn(check);
      return reason === undefined ? [] : [{ check, reason }];
    }),
};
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
const FORBIDDEN_PROTO_KEYS = new Set(["__proto__", "constructor", "prototype"]);
const configPrecheckError = (
  value: unknown,
  maxDepth = DEFAULT_STRICT_JSON_MAX_DEPTH
): string | undefined => {
  if (typeof value !== "object" || value === null) return undefined;
  const active = new Set<object>();
  const heights = new Map<object, number>();
  type Node = {
    readonly value: object;
    maxChildHeight: number;
  };
  type Frame =
    | {
        readonly kind: "enter";
        readonly value: object;
        readonly depth: number;
        readonly parent: Node | undefined;
      }
    | {
        readonly kind: "exit";
        readonly node: Node;
        readonly parent: Node | undefined;
      };
  const stack: Array<Frame> = [
    { kind: "enter", value, depth: 0, parent: undefined },
  ];
  while (stack.length > 0) {
    const frame = stack.pop();
    if (frame === undefined) break;
    if (frame.kind === "exit") {
      active.delete(frame.node.value);
      heights.set(frame.node.value, frame.node.maxChildHeight);
      if (frame.parent !== undefined) {
        const candidate = frame.node.maxChildHeight + 1;
        if (candidate > frame.parent.maxChildHeight)
          frame.parent.maxChildHeight = candidate;
      }
      continue;
    }
    const { value: current, depth, parent } = frame;
    if (depth > maxDepth)
      return `proofseam.json exceeds maximum nesting depth of ${String(maxDepth)}`;
    if (active.has(current))
      return "proofseam.json contains circular reference";
    const knownHeight = heights.get(current);
    if (knownHeight !== undefined) {
      if (depth + knownHeight > maxDepth)
        return `proofseam.json exceeds maximum nesting depth of ${String(maxDepth)}`;
      if (parent !== undefined) {
        const candidate = knownHeight + 1;
        if (candidate > parent.maxChildHeight)
          parent.maxChildHeight = candidate;
      }
      continue;
    }
    if (Object.getOwnPropertySymbols(current).length > 0)
      return "proofseam.json contains unsupported symbol property";
    active.add(current);
    const node: Node = { value: current, maxChildHeight: 0 };
    stack.push({ kind: "exit", node, parent });
    for (const key of Object.getOwnPropertyNames(current)) {
      if (FORBIDDEN_PROTO_KEYS.has(key))
        return `prototype-polluting key in proofseam.json: ${key}`;
      const descriptor = Object.getOwnPropertyDescriptor(current, key);
      if (descriptor?.get !== undefined || descriptor?.set !== undefined)
        return "ProofseamConfig contains unsupported accessor property";
      const child: unknown = descriptor?.value;
      if (typeof child === "object" && child !== null) {
        stack.push({
          kind: "enter",
          value: child,
          depth: depth + 1,
          parent: node,
        });
      }
    }
  }
  return undefined;
};
const AuditTimeoutMs = S.Int.check(
  S.isBetween({ minimum: 1, maximum: 3_600_000 })
);
const TRACE_TOL_INT = /^(?:0|[1-9]\d*)$/u;
const TRACE_TOL_DEC = /^(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?$/u;
const isValidTraceToleranceSpec = (spec: string): boolean => {
  const parts = Str.split(":")(spec);
  if (parts.length === 1) return parts[0] === "exact";
  if (parts.length === 2 && parts[0] === "abs") {
    const val = parts[1] ?? "";
    return TRACE_TOL_DEC.test(val) && Number.isFinite(Number(val));
  }
  if (
    (parts.length === 2 || parts.length === 3) &&
    parts[0] === "ulp" &&
    TRACE_TOL_INT.test(parts[1] ?? "") &&
    Number.isSafeInteger(Number(parts[1] ?? ""))
  )
    return parts.length === 2 || parts[2] === "f32" || parts[2] === "f64";
  return false;
};
const TraceToleranceSpec = ConfigToken.check(
  F(
    (s: string) =>
      isValidTraceToleranceSpec(s) || "invalid trace tolerance spec"
  )
);
const TraceSeed = U([S.Finite, SafeText]);
export const BoundaryGateConfig = St({
  kind: L("boundary"),
  input: StrictRepoPath,
});
export const SeamManifestGateConfig = St({
  kind: L("seam-manifest"),
  manifest: StrictRepoPath,
  baseManifest: Opt(StrictRepoPath),
});
export const ConfiguredGate = U([BoundaryGateConfig, SeamManifestGateConfig]);
export type ConfiguredGate = typeof ConfiguredGate.Type;
const configuredGateKey = (g: ConfiguredGate) =>
  g.kind === "boundary" ? `boundary:${g.input}` : `seam-manifest:${g.manifest}`;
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
    })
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
  S.Unknown.check(F((v: unknown) => configPrecheckError(v))).pipe(
    S.decodeTo(ProofseamConfigRaw)
  ),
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
export const AuditSurfaceMetrics = St({
  customDefCount: Nat,
  atomicAssumptionCount: Nat,
  internalAxiomViolations: A(NE),
  specAndAssumptionsLoc: Nat,
  proofMachineryLoc: Nat,
});
export type AuditSurfaceMetrics = typeof AuditSurfaceMetrics.Type;
export const CopyEnumStatus = U([
  St({ status: Lit(["compared", "support", "reached"]) }),
  St({ status: L("left-out"), reason: NE }),
]);
export type CopyEnumStatus = typeof CopyEnumStatus.Type;
export const CompiledDefAuditEntry = St({
  name: NE,
  moduleName: NE,
  kind: Lit(["def", "abbrev", "instance", "opaque"]),
  bodyDigest: Sha256Digest,
  referencedByTheorems: A(NE),
  copyStatus: CopyEnumStatus,
  duplicateCopies: A(NE),
});
export type CompiledDefAuditEntry = typeof CompiledDefAuditEntry.Type;
export const ProofseamDiagnosticCode = Lit([
  "PROOFSEAM_FORBIDDEN_SYNTAX",
  "PROOFSEAM_UNEXPECTED_AXIOM",
  "PROOFSEAM_NONDETERMINISM",
  "PROOFSEAM_UNSAFE_CODE",
  "PROOFSEAM_BASELINE_REGRESSION",
  "PROOFSEAM_CIRCULAR_OBLIGATION",
  "PROOFSEAM_VACUOUS_OBLIGATION",
  "PROOFSEAM_UNRESOLVED_OBLIGATION",
  "PROOFSEAM_MAGIC_CONSTANT",
  "PROOFSEAM_ANALYZER_REFUSAL",
]);
export type ProofseamDiagnosticCode = typeof ProofseamDiagnosticCode.Type;
export const RepairRecipe = St({
  code: ProofseamDiagnosticCode,
  category: Lit(["verifier", "boundary", "baseline"]),
  title: NE,
  summary: NE,
  before: NE,
  after: NE,
});
export type RepairRecipe = typeof RepairRecipe.Type;
export interface DiagnosticFinding {
  readonly refusal?: true;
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
  {
    code: "PROOFSEAM_CIRCULAR_OBLIGATION",
    category: "verifier",
    title: "Circular proof obligation",
    summary: "Derive the compared value independently of its expected value.",
    before: "const installed = target; assert(installed === target)",
    after: "const installed = install(request); assert(installed === target)",
  },
  {
    code: "PROOFSEAM_VACUOUS_OBLIGATION",
    category: "verifier",
    title: "Vacuous proof obligation",
    summary:
      "State a condition that some input or reachable state can falsify.",
    before: "assert(fee === fee)",
    after: "assert(fee === mulDivBps(amount, 5n, 10_000n))",
  },
  {
    code: "PROOFSEAM_UNRESOLVED_OBLIGATION",
    category: "verifier",
    title: "Unresolved proof obligation",
    summary:
      "Fix the syntax error, or split the file if analysis exhausted its work-limit budget, so its obligations resolve.",
    before: "checkTape({ gen, prop: (x) => { assert(x === f(x) })",
    after: "checkTape({ gen, prop: (x) => { assert(x === f(x)); } })",
  },
  {
    code: "PROOFSEAM_MAGIC_CONSTANT",
    category: "boundary",
    title: "Hardcoded magic constant in money/risk math",
    summary:
      "Read economic and risk parameters from versioned governed config or live chain state.",
    before: "const fee = (amount * 30n) / 10_000n;",
    after: "const fee = (amount * config.feeBps) / config.bpsScale;",
  },
  {
    code: "PROOFSEAM_ANALYZER_REFUSAL",
    category: "boundary",
    title: "Declared math file was not analyzed",
    summary:
      "Fix the syntax error, unsupported file type, or missing parser. A baseline cannot accept this.",
    before: "src/math/fee.py under --math-path src/math/**",
    after: "src/math/fee.ts under --math-path src/math/**",
  },
];
export const DIAGNOSTIC_REGISTRY: ReadonlyMap<
  ProofseamDiagnosticCode,
  RepairRecipe
> = new Map(Arr.map(RECIPES, (r) => [r.code, r] as const));
export const explainDiagnostic = (code: string): Option.Option<RepairRecipe> =>
  S.is(ProofseamDiagnosticCode)(code)
    ? Option.fromNullishOr(DIAGNOSTIC_REGISTRY.get(code))
    : Option.none();
export const formatExplain = (x: RepairRecipe) =>
  `${x.code} [${x.category}] - ${x.title}\n${x.summary}\nBefore: ${x.before}\nAfter:  ${x.after}`;
export interface ObligationBudgetDetail {
  readonly steps: number;
  readonly workLimit: number;
}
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
  S.TaggedUnion({
    none: {},
    bool: { value: B },
    int: { value: S.String.check(S.isPattern(/^(?:0|-?[1-9][0-9]*)$/)) },
    str: { value: Txt },
    bytes: { value: S.String.check(S.isPattern(/^(?:[0-9a-f]{2})*$/)) },
    list: { value: A(TaggedValue) },
    tuple: { value: A(TaggedValue) },
    struct: { value: S.Record(S.String, TaggedValue).check(recKey) },
    enum: { value: NE },
  })
);
export const WorkerRequest = S.TaggedUnion({
  echo: { value: TaggedValue },
  eval: { input: TaggedValue },
  check_q: { input: TaggedValue, output: TaggedValue },
});
export const WorkerReply = S.TaggedUnion({
  ok: { value: TaggedValue },
  err: { code: NE, message: NE },
});
export const HarnessCheckReport = St({
  preflight: B,
  codecEcho: B,
  determinism: B,
  fixtureCitation: B,
  targetInvocation: B,
  acceptanceRate: B,
  mutantKill: B,
  failures: A(NE),
  acceptRate: Unit,
  mutantKillRate: S.NullOr(Unit),
  plantedMutantsTotal: Nat,
  plantedMutantsKilled: Nat,
  durationMs: Nat,
}).check(
  F((r) => r.plantedMutantsKilled <= r.plantedMutantsTotal || "mutants")
);
const Kind = Lit([
  "value_mismatch",
  "error_mismatch",
  "refusal_asymmetry",
  "postcondition_violation",
  "protocol_error",
]);
export const DifferentialSummary = St({
  total: Nat,
  accepted: Nat,
  agreed: Nat,
  discrepancies: Nat,
  inconclusive: Opt(Nat),
  status: Opt(Lit(["conclusive", "inconclusive"])),
  acceptRate: Unit,
  mutantKillRate: S.NullOr(Unit),
  durationMs: Nat,
  counterexamples: A(
    St({
      kind: Kind,
      shrunk: TaggedValue,
      left: WorkerReply,
      right: WorkerReply,
      steps: Nat,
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
