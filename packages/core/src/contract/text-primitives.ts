import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { DEFAULT_STRICT_JSON_MAX_DEPTH } from "./strict-json.ts";

declare global {
  interface String {
    isWellFormed(): boolean;
  }
}

const { Struct: St, Array: A, makeFilter: F, Literals: Lit } = S;

export const Nat = S.Int.check(S.isGreaterThanOrEqualTo(0));
export const Pos = S.Int.check(S.isGreaterThanOrEqualTo(1));
export const Unit = S.Finite.check(S.isBetween({ minimum: 0, maximum: 1 }));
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
const NE = WellFormedString;
export const VerifierBackendKind = Lit(["lean4", "independent-kernel"]);
export type VerifierBackendKind = typeof VerifierBackendKind.Type;
export const Sha256Digest = NE.check(S.isPattern(/^sha256:[0-9a-f]{64}$/));
export type Sha256Digest = typeof Sha256Digest.Type;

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
export const MerkleDagError = S.TaggedUnion({
  DuplicateNode: { nodeId: DepNodeId },
  MissingNode: { nodeId: DepNodeId },
  CycleDetected: { path: S.NonEmptyArray(DepNodeId) },
  IllFormedString: { field: NE },
});
export type MerkleDagError = typeof MerkleDagError.Type;

export interface DagInput {
  readonly nodes: ReadonlyArray<DepNode>;
  readonly pin: ToolchainPin;
  readonly policyDigest?: Sha256Digest | undefined;
}

const fail = (err: MerkleDagError) => Result.fail<MerkleDagError>(err);
const miss = (nodeId: DepNodeId) => fail({ _tag: "MissingNode", nodeId });
const ill = (field: string) => fail({ _tag: "IllFormedString", field });
const depsOf = (n: DepNode) => Arr.dedupe(Arr.sort(n.deps, Order.String));

const resolveTargets = <K>(i: {
  readonly dag: DagInput;
  readonly targets: ReadonlyArray<DepNodeId>;
  readonly hashParts: (xs: ReadonlyArray<string>) => Sha256Digest;
  readonly buildKey: (
    root: DepNode,
    ch: Sha256Digest,
    pin: ToolchainPin,
    policyDigest: Sha256Digest | undefined
  ) => K;
}): Result.Result<Map<DepNodeId, K>, MerkleDagError> => {
  const {
    dag: { nodes, pin, policyDigest },
    targets,
    hashParts,
    buildKey,
  } = i;
  if (!wf(pin.toolchain) || !wf(pin.kernelVersion)) return ill("pin");
  const byId = new Map<DepNodeId, DepNode>();
  for (const n of nodes) {
    if (!wf(n.id) || !wf(n.contentHash) || !Arr.every(n.deps, wf))
      return ill("node");
    if (byId.has(n.id)) return fail({ _tag: "DuplicateNode", nodeId: n.id });
    byId.set(n.id, n);
  }
  const memo = new Map<DepNodeId, Sha256Digest>();
  const out = new Map<DepNodeId, K>();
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
    out.set(tid, buildKey(root, ch, pin, policyDigest));
  }
  return Result.succeed(out);
};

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

export const textPrimitiveOps = {
  miss,
  resolveTargets,
  configPrecheckError,
  isValidTraceToleranceSpec,
};
