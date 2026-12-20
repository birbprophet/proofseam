import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { digestOf, strictlySorted, strictlySortedStrings } from "./internal.ts";
import { Sha256Digest } from "./merkle.ts";
import { WellFormedString as NE } from "./text.ts";

const St = S.Struct;
const A = S.Array;
const by = <T>(k: (a: T) => string) => Order.mapInput(Order.String, k);

export const TRUST_NODE_KINDS = ["pinned", "prop", "fn", "assumption"] as const;
export const TrustNodeKind = S.Literals(TRUST_NODE_KINDS);
export type TrustNodeKind = typeof TrustNodeKind.Type;

export const TRUST_EDGE_KINDS = ["calls", "uses", "needs", "assumes"] as const;
export const TrustEdgeKind = S.Literals(TRUST_EDGE_KINDS);
export type TrustEdgeKind = typeof TrustEdgeKind.Type;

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

export const SETTLED_TRUST_STATUSES = [
  "reviewed",
  "enforced",
  "proved",
] as const;
export const UNSETTLED_TRUST_STATUSES = [
  "unknown",
  "unreviewed",
  "agent-reviewed",
] as const;

const TRUST_STATUS_RANK = {
  unknown: 0,
  unreviewed: 1,
  "agent-reviewed": 2,
  reviewed: 3,
  enforced: 4,
  proved: 5,
} as const satisfies Record<TrustStatus, number>;

const TRUST_NODE_KIND_PRIORITY = {
  assumption: 0,
  fn: 1,
  prop: 2,
  pinned: 3,
} as const satisfies Record<TrustNodeKind, number>;

export const trustStatusRank = (status: TrustStatus): number =>
  TRUST_STATUS_RANK[status];

export const isSettledTrustStatus = (status: TrustStatus): boolean =>
  TRUST_STATUS_RANK[status] >= TRUST_STATUS_RANK.reviewed;

export const satisfiesTrustStatus: {
  (required: TrustStatus): (actual: TrustStatus) => boolean;
  (actual: TrustStatus, required: TrustStatus): boolean;
} = dual(2, (actual: TrustStatus, required: TrustStatus): boolean => {
  if (actual === "unknown" || required === "unknown") return false;
  return TRUST_STATUS_RANK[actual] >= TRUST_STATUS_RANK[required];
});

export const meetTrustStatus: {
  (other: TrustStatus): (self: TrustStatus) => TrustStatus;
  (self: TrustStatus, other: TrustStatus): TrustStatus;
} = dual(2, (self: TrustStatus, other: TrustStatus): TrustStatus =>
  TRUST_STATUS_RANK[self] <= TRUST_STATUS_RANK[other] ? self : other
);

export const leastSettledTrustStatus = (
  statuses: ReadonlyArray<TrustStatus>
): TrustStatus => {
  const first = statuses[0];
  if (first === undefined) return "unknown";
  return Arr.reduce(statuses.slice(1), first, (acc, next) =>
    meetTrustStatus(acc, next)
  );
};

export const TrustNode = St({
  id: NE,
  kind: TrustNodeKind,
  status: TrustStatus,
  layer: S.optionalKey(NE),
  evidence: S.optionalKey(NE),
}).check(
  S.makeFilter((n) =>
    n.kind === "assumption" && n.status === "proved"
      ? "assumption node cannot claim proved status"
      : undefined
  )
);
export type TrustNode = typeof TrustNode.Type;

export const TrustEdge = St({
  from: NE,
  to: NE,
  kind: TrustEdgeKind,
});
export type TrustEdge = typeof TrustEdge.Type;

const trustNodeOrder: Order.Order<TrustNode> = Order.mapInput(
  Order.Tuple([
    Order.String,
    Order.String,
    Order.String,
    Order.String,
    Order.String,
  ]),
  (n: TrustNode) =>
    [n.id, n.layer ?? "", n.kind, n.status, n.evidence ?? ""] as const
);

const trustEdgeOrder: Order.Order<TrustEdge> = Order.mapInput(
  Order.Tuple([Order.String, Order.String, Order.String]),
  (e: TrustEdge) => [e.from, e.to, e.kind] as const
);

const sortUnique = <T>(
  xs: ReadonlyArray<T>,
  order: Order.Order<T>
): Array<T> => {
  const sorted = Arr.sort(xs, order);
  const out: Array<T> = [];
  for (const item of sorted) {
    const prev = out[out.length - 1];
    if (prev === undefined || order(prev, item) !== 0) out.push(item);
  }
  return out;
};

const sameStrings = (
  a: ReadonlyArray<string>,
  b: ReadonlyArray<string>
): boolean =>
  a.length === b.length && Arr.every(a, (value, index) => value === b[index]);

export const trustGraphDigest = (
  g: Omit<TrustGraph, "graphDigest">
): Sha256Digest =>
  digestOf("trust-graph/1", [
    g.schemaVersion,
    Arr.map(g.nodes, (n) => [
      n.id,
      n.kind,
      n.status,
      n.layer ?? null,
      n.evidence ?? null,
    ]),
    Arr.map(g.edges, (e) => [e.from, e.to, e.kind]),
  ]);

export const TrustGraph = St({
  schemaVersion: S.Literal("trust-graph/1"),
  nodes: A(TrustNode),
  edges: A(TrustEdge),
  graphDigest: Sha256Digest,
}).check(
  S.makeFilter((g) => {
    if (!strictlySorted(g.nodes, trustNodeOrder))
      return "non-canonical trust graph nodes";
    if (!strictlySorted(g.edges, trustEdgeOrder))
      return "non-canonical trust graph edges";
    return (
      g.graphDigest === trustGraphDigest(g) || "trust graph digest mismatch"
    );
  })
);
export type TrustGraph = typeof TrustGraph.Type;

export interface TrustGraphInput {
  readonly nodes: ReadonlyArray<TrustNode>;
  readonly edges: ReadonlyArray<TrustEdge>;
}

export const makeTrustGraph = (
  input: TrustGraphInput
): Result.Result<TrustGraph, S.SchemaError> => {
  const body = {
    schemaVersion: "trust-graph/1" as const,
    nodes: sortUnique(input.nodes, trustNodeOrder),
    edges: sortUnique(input.edges, trustEdgeOrder),
  };
  return S.decodeResult(TrustGraph)({
    ...body,
    graphDigest: trustGraphDigest(body),
  });
};

export const ResolvedTrustNode = St({
  id: NE,
  kind: TrustNodeKind,
  status: TrustStatus,
  declarationCount: S.Int.check(S.isGreaterThanOrEqualTo(1)),
  kindConflict: S.Boolean,
});
export type ResolvedTrustNode = typeof ResolvedTrustNode.Type;

const conservativeKind = (kinds: ReadonlySet<TrustNodeKind>): TrustNodeKind => {
  let chosen: TrustNodeKind = "pinned";
  for (const kind of kinds) {
    if (TRUST_NODE_KIND_PRIORITY[kind] < TRUST_NODE_KIND_PRIORITY[chosen])
      chosen = kind;
  }
  return chosen;
};

interface NodeAccumulator {
  readonly kinds: Set<TrustNodeKind>;
  status: TrustStatus;
  declarationCount: number;
  layerConsistent: boolean;
  layer: string | undefined;
  evidenceConsistent: boolean;
  evidence: string | undefined;
}

const accumulateNodes = (
  nodes: ReadonlyArray<TrustNode>
): Map<string, NodeAccumulator> => {
  const groups = new Map<string, NodeAccumulator>();
  for (const node of nodes) {
    const existing = groups.get(node.id);
    if (existing === undefined) {
      groups.set(node.id, {
        kinds: new Set([node.kind]),
        status: node.status,
        declarationCount: 1,
        layerConsistent: node.layer !== undefined,
        layer: node.layer,
        evidenceConsistent: node.evidence !== undefined,
        evidence: node.evidence,
      });
    } else {
      existing.kinds.add(node.kind);
      existing.status = meetTrustStatus(existing.status, node.status);
      existing.declarationCount += 1;
      if (
        !existing.layerConsistent ||
        node.layer === undefined ||
        existing.layer !== node.layer
      ) {
        existing.layerConsistent = false;
        existing.layer = undefined;
      }
      if (
        !existing.evidenceConsistent ||
        node.evidence === undefined ||
        existing.evidence !== node.evidence
      ) {
        existing.evidenceConsistent = false;
        existing.evidence = undefined;
      }
    }
  }
  return groups;
};

const resolveNodesInternal = (
  graph: TrustGraph,
  extraStatuses?: ReadonlyMap<string, TrustStatus>,
  extraKinds?: ReadonlyMap<string, TrustNodeKind>
): ReadonlyMap<string, ResolvedTrustNode> => {
  const groups = accumulateNodes(graph.nodes);
  const resolved = new Map<string, ResolvedTrustNode>();
  for (const [id, acc] of groups) {
    const extraKind = extraKinds?.get(id);
    const kinds =
      extraKind === undefined ? acc.kinds : new Set([...acc.kinds, extraKind]);
    const kindConflict = kinds.size > 1;
    const kind = conservativeKind(kinds);
    const extra = extraStatuses?.get(id);
    const mergedStatus =
      extra === undefined ? acc.status : meetTrustStatus(acc.status, extra);
    resolved.set(id, {
      id,
      kind,
      status: kindConflict ? "unknown" : mergedStatus,
      declarationCount: acc.declarationCount,
      kindConflict,
    });
  }
  return resolved;
};

export const resolveTrustNodes = (
  graph: TrustGraph
): ReadonlyMap<string, ResolvedTrustNode> => resolveNodesInternal(graph);

export const mergeTrustGraphs = (
  graphs: ReadonlyArray<TrustGraph>
): Result.Result<TrustGraph, S.SchemaError> => {
  const allNodes = Arr.flatMap(graphs, (g) => g.nodes);
  const allEdges = Arr.flatMap(graphs, (g) => g.edges);
  const groups = accumulateNodes(allNodes);
  const mergedNodes: Array<TrustNode> = [];
  for (const [id, acc] of groups) {
    const kindConflict = acc.kinds.size > 1;
    const kind = conservativeKind(acc.kinds);
    const status: TrustStatus = kindConflict ? "unknown" : acc.status;
    mergedNodes.push({
      id,
      kind,
      status,
      ...(acc.layerConsistent && acc.layer !== undefined
        ? { layer: acc.layer }
        : {}),
      ...(acc.evidenceConsistent && acc.evidence !== undefined
        ? { evidence: acc.evidence }
        : {}),
    });
  }
  return makeTrustGraph({ nodes: mergedNodes, edges: allEdges });
};

export const TrustUnsettledDependency = St({
  id: NE,
  status: TrustStatus,
  missing: S.Boolean,
  kindConflict: S.Boolean,
}).check(
  S.makeFilter((d) => {
    if (isSettledTrustStatus(d.status))
      return "unsettled dependency cannot have settled status";
    if (d.missing && d.status !== "unknown")
      return "missing dependency must have unknown status";
    if (d.kindConflict && d.status !== "unknown")
      return "kind conflict must have unknown status";
    return undefined;
  })
);
export type TrustUnsettledDependency = typeof TrustUnsettledDependency.Type;

export const TrustClaimClosure = St({
  targetId: NE,
  targetKind: S.Literals([...TRUST_NODE_KINDS, "unknown"]),
  ownStatus: TrustStatus,
  effectiveStatus: TrustStatus,
  closedTrust: S.Boolean,
  hasCycle: S.Boolean,
  transitiveDependencies: A(NE),
  unsettledDependencies: A(TrustUnsettledDependency),
  missingDependencies: A(NE),
}).check(
  S.makeFilter((c) => {
    if (!strictlySortedStrings(c.transitiveDependencies))
      return "non-canonical transitive dependencies";
    if (
      !strictlySorted(
        c.unsettledDependencies,
        by((d: TrustUnsettledDependency) => d.id)
      )
    )
      return "non-canonical unsettled dependencies";
    if (!strictlySortedStrings(c.missingDependencies))
      return "non-canonical missing dependencies";
    const expectedMissing = Arr.map(
      Arr.filter(c.unsettledDependencies, (u) => u.missing),
      (u) => u.id
    );
    if (!sameStrings(c.missingDependencies, expectedMissing))
      return "missingDependencies must match missing unsettledDependencies";
    if (
      c.closedTrust !==
      (isSettledTrustStatus(c.ownStatus) &&
        isSettledTrustStatus(c.effectiveStatus) &&
        c.unsettledDependencies.length === 0 &&
        c.missingDependencies.length === 0)
    )
      return "closedTrust inconsistent with status and unsettled dependencies";
    if (c.targetKind === "unknown" && c.ownStatus !== "unknown")
      return "unknown target must have unknown ownStatus";
    if (trustStatusRank(c.effectiveStatus) > trustStatusRank(c.ownStatus))
      return "effectiveStatus cannot exceed ownStatus";
    if (
      c.unsettledDependencies.length > 0 &&
      c.effectiveStatus !==
        leastSettledTrustStatus([
          c.ownStatus,
          ...Arr.map(c.unsettledDependencies, (u) => u.status),
        ])
    )
      return "effectiveStatus must equal least-settled status across unsettled dependencies";
    return undefined;
  })
);
export type TrustClaimClosure = typeof TrustClaimClosure.Type;

export const trustClosureReportDigest = (
  r: Omit<TrustClosureReport, "reportDigest">
): Sha256Digest =>
  digestOf("trust-closure/1", [
    r.schemaVersion,
    r.graphDigest,
    Arr.map(r.claims, (c) => [
      c.targetId,
      c.targetKind,
      c.ownStatus,
      c.effectiveStatus,
      c.closedTrust,
      c.hasCycle,
      c.transitiveDependencies,
      Arr.map(c.unsettledDependencies, (u) => [
        u.id,
        u.status,
        u.missing,
        u.kindConflict,
      ]),
      c.missingDependencies,
    ]),
    r.provedWithClosedTrust,
    r.provedWithUnsettledDependencies,
    r.unprovedClaims,
  ]);

export const TrustClosureReport = St({
  schemaVersion: S.Literal("trust-closure/1"),
  graphDigest: Sha256Digest,
  claims: A(TrustClaimClosure),
  provedWithClosedTrust: A(NE),
  provedWithUnsettledDependencies: A(NE),
  unprovedClaims: A(NE),
  reportDigest: Sha256Digest,
}).check(
  S.makeFilter((r) => {
    if (
      !strictlySorted(
        r.claims,
        by((c: TrustClaimClosure) => c.targetId)
      )
    )
      return "non-canonical trust closure claims";
    if (!strictlySortedStrings(r.provedWithClosedTrust))
      return "non-canonical provedWithClosedTrust";
    if (!strictlySortedStrings(r.provedWithUnsettledDependencies))
      return "non-canonical provedWithUnsettledDependencies";
    if (!strictlySortedStrings(r.unprovedClaims))
      return "non-canonical unprovedClaims";
    const expectedClosed = Arr.map(
      Arr.filter(r.claims, (c) => c.ownStatus === "proved" && c.closedTrust),
      (c) => c.targetId
    );
    const expectedUnsettled = Arr.map(
      Arr.filter(r.claims, (c) => c.ownStatus === "proved" && !c.closedTrust),
      (c) => c.targetId
    );
    const expectedUnproved = Arr.map(
      Arr.filter(r.claims, (c) => c.ownStatus !== "proved"),
      (c) => c.targetId
    );
    if (
      !sameStrings(r.provedWithClosedTrust, expectedClosed) ||
      !sameStrings(r.provedWithUnsettledDependencies, expectedUnsettled) ||
      !sameStrings(r.unprovedClaims, expectedUnproved)
    )
      return "trust closure partitions do not match claims";
    return (
      r.reportDigest === trustClosureReportDigest(r) ||
      "trust closure report digest mismatch"
    );
  })
);
export type TrustClosureReport = typeof TrustClosureReport.Type;

const buildAdjacency = (
  edges: ReadonlyArray<TrustEdge>
): ReadonlyMap<string, ReadonlyArray<TrustEdge>> => {
  const map = new Map<string, Array<TrustEdge>>();
  for (const edge of edges) {
    const list = map.get(edge.from);
    if (list === undefined) map.set(edge.from, [edge]);
    else list.push(edge);
  }
  return map;
};

const traverseClosure = (
  startId: string,
  adjacency: ReadonlyMap<string, ReadonlyArray<TrustEdge>>
): { readonly deps: ReadonlyArray<string>; readonly hasCycle: boolean } => {
  const color = new Map<string, 1 | 2>();
  const deps = new Set<string>();
  let hasCycle = false;
  color.set(startId, 1);
  const stack: Array<{ readonly id: string; idx: number }> = [
    { id: startId, idx: 0 },
  ];
  while (stack.length > 0) {
    const frame = stack[stack.length - 1];
    if (frame === undefined) break;
    const edges = adjacency.get(frame.id) ?? [];
    if (frame.idx < edges.length) {
      const edge = edges[frame.idx];
      frame.idx += 1;
      if (edge === undefined) continue;
      const next = edge.to;
      deps.add(next);
      const state = color.get(next);
      if (state === 1) {
        hasCycle = true;
      } else if (state === undefined) {
        color.set(next, 1);
        stack.push({ id: next, idx: 0 });
      }
    } else {
      color.set(frame.id, 2);
      stack.pop();
    }
  }
  return { deps: sortUnique([...deps], Order.String), hasCycle };
};

export const declaredPropNodeIds = (graph: TrustGraph): ReadonlyArray<string> =>
  sortUnique(
    Arr.map(
      Arr.filter(graph.nodes, (n) => n.kind === "prop"),
      (n) => n.id
    ),
    Order.String
  );

export interface TrustGraphClosureCheckInput {
  readonly graph: TrustGraph;
  readonly extraStatuses?: ReadonlyMap<string, TrustStatus>;
  readonly extraKinds?: ReadonlyMap<string, TrustNodeKind>;
}

export const isTrustGraphClosed = (
  input: TrustGraph | TrustGraphClosureCheckInput
): boolean => {
  const graph = "schemaVersion" in input ? input : input.graph;
  const extraStatuses =
    "schemaVersion" in input ? undefined : input.extraStatuses;
  const extraKinds = "schemaVersion" in input ? undefined : input.extraKinds;
  const resolved = resolveNodesInternal(graph, extraStatuses, extraKinds);
  for (const node of resolved.values()) {
    if (!isSettledTrustStatus(node.status)) return false;
  }
  for (const edge of graph.edges) {
    if (!resolved.has(edge.from) || !resolved.has(edge.to)) return false;
  }
  return true;
};

export interface ComputeTrustClosureInput {
  readonly graph: TrustGraph;
  readonly targets?: ReadonlyArray<string>;
  readonly extraStatuses?: ReadonlyMap<string, TrustStatus>;
  readonly extraKinds?: ReadonlyMap<string, TrustNodeKind>;
}

export const computeTrustClosure = (
  input: TrustGraph | ComputeTrustClosureInput
): Result.Result<TrustClosureReport, S.SchemaError> => {
  const graph = "schemaVersion" in input ? input : input.graph;
  const extraStatuses =
    "schemaVersion" in input ? undefined : input.extraStatuses;
  const extraKinds = "schemaVersion" in input ? undefined : input.extraKinds;
  const requestedTargets = "schemaVersion" in input ? undefined : input.targets;
  const resolved = resolveNodesInternal(graph, extraStatuses, extraKinds);
  const adjacency = buildAdjacency(graph.edges);
  const rawTargets = requestedTargets ?? declaredPropNodeIds(graph);
  const targets = sortUnique(rawTargets, Order.String);
  const claims: Array<TrustClaimClosure> = [];
  const provedWithClosedTrust: Array<string> = [];
  const provedWithUnsettledDependencies: Array<string> = [];
  const unprovedClaims: Array<string> = [];

  for (const targetId of targets) {
    const { deps, hasCycle } = traverseClosure(targetId, adjacency);
    const selfNode = resolved.get(targetId);
    const targetKind = selfNode === undefined ? "unknown" : selfNode.kind;
    const ownStatus: TrustStatus =
      selfNode === undefined ? "unknown" : selfNode.status;
    let effectiveStatus: TrustStatus = ownStatus;
    const unsettledMap = new Map<string, TrustUnsettledDependency>();
    const missingSet = new Set<string>();

    if (selfNode === undefined) {
      missingSet.add(targetId);
      unsettledMap.set(targetId, {
        id: targetId,
        status: "unknown",
        missing: true,
        kindConflict: false,
      });
    } else if (!isSettledTrustStatus(selfNode.status)) {
      unsettledMap.set(targetId, {
        id: targetId,
        status: selfNode.status,
        missing: false,
        kindConflict: selfNode.kindConflict,
      });
    }

    for (const depId of deps) {
      const depNode = resolved.get(depId);
      if (depNode === undefined) {
        effectiveStatus = meetTrustStatus(effectiveStatus, "unknown");
        missingSet.add(depId);
        unsettledMap.set(depId, {
          id: depId,
          status: "unknown",
          missing: true,
          kindConflict: false,
        });
      } else {
        effectiveStatus = meetTrustStatus(effectiveStatus, depNode.status);
        if (!isSettledTrustStatus(depNode.status)) {
          unsettledMap.set(depId, {
            id: depId,
            status: depNode.status,
            missing: false,
            kindConflict: depNode.kindConflict,
          });
        }
      }
    }

    const unsettledDependencies = Arr.sort(
      [...unsettledMap.values()],
      by((u: TrustUnsettledDependency) => u.id)
    );
    const missingDependencies = sortUnique([...missingSet], Order.String);
    const closedTrust =
      isSettledTrustStatus(ownStatus) &&
      isSettledTrustStatus(effectiveStatus) &&
      unsettledDependencies.length === 0 &&
      missingDependencies.length === 0;

    claims.push({
      targetId,
      targetKind,
      ownStatus,
      effectiveStatus,
      closedTrust,
      hasCycle,
      transitiveDependencies: deps,
      unsettledDependencies,
      missingDependencies,
    });

    if (ownStatus === "proved") {
      if (closedTrust) provedWithClosedTrust.push(targetId);
      else provedWithUnsettledDependencies.push(targetId);
    } else {
      unprovedClaims.push(targetId);
    }
  }

  const body = {
    schemaVersion: "trust-closure/1" as const,
    graphDigest: graph.graphDigest,
    claims,
    provedWithClosedTrust,
    provedWithUnsettledDependencies,
    unprovedClaims,
  };
  return S.decodeResult(TrustClosureReport)({
    ...body,
    reportDigest: trustClosureReportDigest(body),
  });
};
