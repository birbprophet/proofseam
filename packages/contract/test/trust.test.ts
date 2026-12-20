import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as H from "./helpers.ts";

const { allFail, fails, h, mkManifest, must } = H;
const { ax, rt, tamperHits } = H.F;

const node = (
  id: string,
  kind: C.TrustNodeKind,
  status: C.TrustStatus,
  extra?: { readonly layer?: string; readonly evidence?: string }
): C.TrustNode => ({
  id,
  kind,
  status,
  ...(extra?.layer === undefined ? {} : { layer: extra.layer }),
  ...(extra?.evidence === undefined ? {} : { evidence: extra.evidence }),
});

const edge = (
  from: string,
  to: string,
  kind: C.TrustEdgeKind
): C.TrustEdge => ({
  from,
  to,
  kind,
});

const mkGraph = (
  nodes: ReadonlyArray<C.TrustNode>,
  edges: ReadonlyArray<C.TrustEdge>
) => must(C.makeTrustGraph({ nodes, edges }));

describe("Trust Graph & Transitive Trust-Closure Lattice", () => {
  it("models all node and edge kinds canonically with 1-byte tamper detection", () => {
    const pinned = node("pinned:std", "pinned", "reviewed", {
      layer: "lean",
      evidence: "human-signoff",
    });
    const nodes = [
      pinned,
      node("prop:Arith.comm", "prop", "proved", {
        layer: "lean",
        evidence: "kernel",
      }),
      node("fn:add", "fn", "enforced", { layer: "rust", evidence: "no-std" }),
      node("asmp:bounds", "assumption", "reviewed", {
        layer: "spec",
        evidence: "review-1",
      }),
    ];
    const usesAdd = edge("prop:Arith.comm", "fn:add", "uses");
    const edges = [
      usesAdd,
      edge("fn:add", "pinned:std", "calls"),
      edge("fn:add", "asmp:bounds", "assumes"),
      edge("prop:Arith.comm", "asmp:bounds", "needs"),
    ];
    const g1 = mkGraph(nodes, edges);
    const g2 = mkGraph(
      [...Arr.reverse(nodes), pinned],
      [...Arr.reverse(edges), usesAdd]
    );
    assert.deepStrictEqual(g1, g2);
    assert.strictEqual(g1.schemaVersion, "trust-graph/1");
    rt(C.TrustGraph, g1);
    assert.deepStrictEqual(tamperHits(C.TrustGraph, g1), []);

    const decG = S.decodeUnknownResult(C.TrustGraph);
    allFail([
      C.makeTrustGraph({
        nodes: [node("", "fn", "proved")],
        edges: [],
      }),
      C.makeTrustGraph({
        nodes: [node("fn:bad\uD800", "fn", "proved")],
        edges: [],
      }),
      decG({
        ...g1,
        nodes: Arr.reverse(g1.nodes),
      }),
      decG({
        ...g1,
        edges: Arr.reverse(g1.edges),
      }),
      decG({
        ...g1,
        graphDigest: h("wrong"),
      }),
      S.decodeUnknownResult(C.TrustNodeKind)("invalid"),
      S.decodeUnknownResult(C.TrustEdgeKind)("imports"),
      S.decodeUnknownResult(C.TrustStatus)("self-approved"),
    ]);
  });

  it("enforces trust status lattice laws and refuses agent-reviewed as human reviewed", () => {
    assert.isFalse(C.isSettledTrustStatus("unknown"));
    assert.isFalse(C.isSettledTrustStatus("unreviewed"));
    assert.isFalse(C.isSettledTrustStatus("agent-reviewed"));
    assert.isTrue(C.isSettledTrustStatus("reviewed"));
    assert.isTrue(C.isSettledTrustStatus("enforced"));
    assert.isTrue(C.isSettledTrustStatus("proved"));

    assert.isFalse(C.satisfiesTrustStatus("agent-reviewed", "reviewed"));
    assert.isFalse(C.satisfiesTrustStatus("agent-reviewed", "enforced"));
    assert.isFalse(C.satisfiesTrustStatus("agent-reviewed", "proved"));
    assert.isFalse(C.satisfiesTrustStatus("unreviewed", "reviewed"));
    assert.isFalse(C.satisfiesTrustStatus("unknown", "reviewed"));
    assert.isFalse(C.satisfiesTrustStatus("unknown", "unknown"));
    assert.isFalse(C.satisfiesTrustStatus("proved", "unknown"));

    assert.isTrue(C.satisfiesTrustStatus("reviewed", "reviewed"));
    assert.isTrue(C.satisfiesTrustStatus("enforced", "reviewed"));
    assert.isTrue(C.satisfiesTrustStatus("proved", "reviewed"));
    assert.isTrue(C.satisfiesTrustStatus("proved", "enforced"));
    assert.isTrue(C.satisfiesTrustStatus("proved", "proved"));
    assert.isFalse(C.satisfiesTrustStatus("reviewed", "enforced"));
    assert.isFalse(C.satisfiesTrustStatus("enforced", "proved"));

    assert.isFalse(C.satisfiesTrustStatus("reviewed")("agent-reviewed"));
    assert.isTrue(C.satisfiesTrustStatus("reviewed")("enforced"));

    assert.strictEqual(C.leastSettledTrustStatus([]), "unknown");
    assert.strictEqual(
      C.leastSettledTrustStatus(["proved", "enforced", "reviewed"]),
      "reviewed"
    );
    assert.strictEqual(
      C.leastSettledTrustStatus(["proved", "reviewed", "agent-reviewed"]),
      "agent-reviewed"
    );
    assert.strictEqual(
      C.leastSettledTrustStatus(["agent-reviewed", "unreviewed"]),
      "unreviewed"
    );
    assert.strictEqual(
      C.leastSettledTrustStatus(["proved", "unknown"]),
      "unknown"
    );

    for (const a of C.TRUST_STATUSES) {
      assert.strictEqual(C.meetTrustStatus(a, a), a);
      assert.strictEqual(C.meetTrustStatus(a, "unknown"), "unknown");
      assert.strictEqual(C.meetTrustStatus(a, "proved"), a);
      for (const b of C.TRUST_STATUSES) {
        assert.strictEqual(C.meetTrustStatus(a, b), C.meetTrustStatus(b, a));
        assert.strictEqual(C.meetTrustStatus(b)(a), C.meetTrustStatus(a, b));
        for (const c of C.TRUST_STATUSES) {
          assert.strictEqual(
            C.meetTrustStatus(C.meetTrustStatus(a, b), c),
            C.meetTrustStatus(a, C.meetTrustStatus(b, c))
          );
        }
      }
    }
  });

  it("resolves duplicate and overlapping cross-layer declarations to least-settled status", () => {
    const g = mkGraph(
      [
        node("prop:T", "prop", "proved", { layer: "lean" }),
        node("fn:core", "fn", "proved", { layer: "lean" }),
        node("fn:core", "fn", "enforced", { layer: "rust" }),
        node("fn:core", "fn", "agent-reviewed", { layer: "ts" }),
        node("asmp:io", "assumption", "reviewed", { layer: "lean" }),
        node("asmp:io", "assumption", "unreviewed", { layer: "ts" }),
      ],
      [edge("prop:T", "fn:core", "uses"), edge("fn:core", "asmp:io", "assumes")]
    );
    const resolved = C.resolveTrustNodes(g);
    assert.strictEqual(resolved.get("fn:core")?.status, "agent-reviewed");
    assert.strictEqual(resolved.get("fn:core")?.declarationCount, 3);
    assert.isFalse(resolved.get("fn:core")?.kindConflict);
    assert.strictEqual(resolved.get("asmp:io")?.status, "unreviewed");
    assert.strictEqual(resolved.get("asmp:io")?.declarationCount, 2);

    const closure = must(C.computeTrustClosure(g));
    assert.deepStrictEqual(closure.provedWithClosedTrust, []);
    assert.deepStrictEqual(closure.provedWithUnsettledDependencies, ["prop:T"]);
    assert.strictEqual(closure.claims[0]?.effectiveStatus, "unreviewed");
    assert.deepStrictEqual(closure.claims[0]?.unsettledDependencies, [
      {
        id: "asmp:io",
        status: "unreviewed",
        missing: false,
        kindConflict: false,
      },
      {
        id: "fn:core",
        status: "agent-reviewed",
        missing: false,
        kindConflict: false,
      },
    ]);

    const layerLean = mkGraph(
      [
        node("prop:T", "prop", "proved", { layer: "lean" }),
        node("fn:core", "fn", "proved", { layer: "lean" }),
      ],
      [edge("prop:T", "fn:core", "uses")]
    );
    const layerAgent = mkGraph(
      [
        node("prop:T", "prop", "proved", { layer: "agent" }),
        node("fn:core", "fn", "agent-reviewed", { layer: "agent" }),
      ],
      [edge("fn:core", "asmp:extra", "assumes")]
    );
    const layerHuman = mkGraph(
      [node("asmp:extra", "assumption", "reviewed", { layer: "human" })],
      []
    );

    const mergedAB = must(C.mergeTrustGraphs([layerLean, layerAgent]));
    const mergedBA = must(C.mergeTrustGraphs([layerAgent, layerLean]));
    assert.deepStrictEqual(mergedAB, mergedBA);
    assert.deepStrictEqual(
      must(C.mergeTrustGraphs([mergedAB, layerHuman])),
      must(
        C.mergeTrustGraphs([
          layerLean,
          must(C.mergeTrustGraphs([layerAgent, layerHuman])),
        ])
      )
    );
    assert.deepStrictEqual(
      must(C.mergeTrustGraphs([layerLean, layerLean])),
      layerLean
    );

    const mergedAll = must(
      C.mergeTrustGraphs([layerLean, layerAgent, layerHuman])
    );
    const mergedClosure = must(C.computeTrustClosure(mergedAll));
    assert.deepStrictEqual(mergedClosure.provedWithClosedTrust, []);
    assert.deepStrictEqual(mergedClosure.provedWithUnsettledDependencies, [
      "prop:T",
    ]);
    assert.deepStrictEqual(mergedClosure.claims[0]?.unsettledDependencies, [
      {
        id: "fn:core",
        status: "agent-reviewed",
        missing: false,
        kindConflict: false,
      },
    ]);
  });

  it("fails closed on conflicting node kinds across layers and prevents prop hiding", () => {
    const layerA = mkGraph(
      [
        node("prop:T", "prop", "proved", { layer: "lean" }),
        node("shared:x", "fn", "proved", { layer: "lean" }),
      ],
      [edge("prop:T", "shared:x", "uses")]
    );
    const layerB = mkGraph(
      [
        node("prop:T", "fn", "proved", { layer: "spoof" }),
        node("shared:x", "assumption", "reviewed", { layer: "spoof" }),
      ],
      []
    );

    const combined = mkGraph(
      [...layerA.nodes, ...layerB.nodes],
      [...layerA.edges, ...layerB.edges]
    );
    const resolved = C.resolveTrustNodes(combined);
    assert.strictEqual(resolved.get("prop:T")?.status, "unknown");
    assert.isTrue(resolved.get("prop:T")?.kindConflict);
    assert.strictEqual(resolved.get("shared:x")?.status, "unknown");
    assert.strictEqual(resolved.get("shared:x")?.kind, "assumption");
    assert.isTrue(resolved.get("shared:x")?.kindConflict);

    const closure = must(C.computeTrustClosure(combined));
    assert.deepStrictEqual(closure.provedWithClosedTrust, []);
    assert.deepStrictEqual(closure.provedWithUnsettledDependencies, []);
    assert.deepStrictEqual(closure.unprovedClaims, ["prop:T"]);
    assert.strictEqual(closure.claims[0]?.ownStatus, "unknown");
    assert.isFalse(closure.claims[0]?.closedTrust);

    const mergedAB = must(C.mergeTrustGraphs([layerA, layerB]));
    const mergedBA = must(C.mergeTrustGraphs([layerB, layerA]));
    assert.deepStrictEqual(mergedAB, mergedBA);
    assert.isFalse(C.isTrustGraphClosed(mergedAB));
  });

  it("fails closed on unknown and missing transitive targets including hidden chains behind ghosts", () => {
    const g = mkGraph(
      [
        node("prop:deep", "prop", "proved"),
        node("prop:explicitUnknown", "prop", "proved"),
        node("fn:a", "fn", "proved"),
        node("fn:b", "fn", "enforced"),
        node("asmp:hiddenUnreviewed", "assumption", "unreviewed"),
        node("asmp:unknownNode", "assumption", "unknown"),
      ],
      [
        edge("prop:deep", "fn:a", "uses"),
        edge("fn:a", "fn:b", "calls"),
        edge("fn:b", "fn:ghost", "calls"),
        edge("fn:ghost", "asmp:hiddenUnreviewed", "assumes"),
        edge("prop:explicitUnknown", "asmp:unknownNode", "assumes"),
      ]
    );

    assert.isFalse(C.isTrustGraphClosed(g));
    const report = must(
      C.computeTrustClosure({
        graph: g,
        targets: ["prop:deep", "prop:explicitUnknown", "prop:missingRoot"],
      })
    );
    rt(C.TrustClosureReport, report);
    assert.deepStrictEqual(tamperHits(C.TrustClosureReport, report), []);

    assert.deepStrictEqual(report.provedWithClosedTrust, []);
    assert.deepStrictEqual(report.provedWithUnsettledDependencies, [
      "prop:deep",
      "prop:explicitUnknown",
    ]);
    assert.deepStrictEqual(report.unprovedClaims, ["prop:missingRoot"]);

    const claimOf = (id: string) =>
      Option.getOrUndefined(
        Arr.findFirst(report.claims, (c) => c.targetId === id)
      );
    const deep = claimOf("prop:deep");
    assert.strictEqual(deep?.effectiveStatus, "unknown");
    assert.deepStrictEqual(deep?.missingDependencies, ["fn:ghost"]);
    assert.deepStrictEqual(deep?.unsettledDependencies, [
      {
        id: "asmp:hiddenUnreviewed",
        status: "unreviewed",
        missing: false,
        kindConflict: false,
      },
      {
        id: "fn:ghost",
        status: "unknown",
        missing: true,
        kindConflict: false,
      },
    ]);

    const expUnknown = claimOf("prop:explicitUnknown");
    assert.strictEqual(expUnknown?.effectiveStatus, "unknown");
    assert.deepStrictEqual(expUnknown?.missingDependencies, []);
    assert.deepStrictEqual(expUnknown?.unsettledDependencies, [
      {
        id: "asmp:unknownNode",
        status: "unknown",
        missing: false,
        kindConflict: false,
      },
    ]);

    const missingRoot = claimOf("prop:missingRoot");
    assert.strictEqual(missingRoot?.targetKind, "unknown");
    assert.strictEqual(missingRoot?.ownStatus, "unknown");
    assert.isFalse(missingRoot?.closedTrust);
    assert.deepStrictEqual(missingRoot.missingDependencies, [
      "prop:missingRoot",
    ]);
  });

  it("handles cycles, self-loops, diamond DAGs, and deep chains without infinite recursion", () => {
    const diamondAndCycles = mkGraph(
      [
        node("prop:diamond", "prop", "proved"),
        node("prop:recSettled", "prop", "proved"),
        node("prop:cycleUnsettled", "prop", "proved"),
        node("prop:cycleMissing", "prop", "proved"),
        node("fn:left", "fn", "enforced"),
        node("fn:right", "fn", "proved"),
        node("pinned:base", "pinned", "reviewed"),
        node("fn:even", "fn", "proved"),
        node("fn:odd", "fn", "proved"),
        node("fn:loopA", "fn", "proved"),
        node("fn:loopB", "fn", "agent-reviewed"),
        node("fn:mA", "fn", "proved"),
        node("fn:mB", "fn", "proved"),
      ],
      [
        edge("prop:diamond", "fn:left", "uses"),
        edge("prop:diamond", "fn:right", "uses"),
        edge("fn:left", "pinned:base", "needs"),
        edge("fn:right", "pinned:base", "needs"),
        edge("prop:recSettled", "fn:even", "calls"),
        edge("fn:even", "fn:odd", "calls"),
        edge("fn:odd", "fn:even", "calls"),
        edge("fn:even", "fn:even", "calls"),
        edge("prop:cycleUnsettled", "fn:loopA", "calls"),
        edge("fn:loopA", "fn:loopB", "calls"),
        edge("fn:loopB", "fn:loopA", "calls"),
        edge("prop:cycleMissing", "fn:mA", "calls"),
        edge("fn:mA", "fn:mB", "calls"),
        edge("fn:mB", "fn:mA", "calls"),
        edge("fn:mB", "asmp:missing", "assumes"),
      ]
    );

    const report = must(C.computeTrustClosure(diamondAndCycles));
    assert.deepStrictEqual(report.provedWithClosedTrust, [
      "prop:diamond",
      "prop:recSettled",
    ]);
    assert.deepStrictEqual(report.provedWithUnsettledDependencies, [
      "prop:cycleMissing",
      "prop:cycleUnsettled",
    ]);

    const byId = new Map(
      Arr.map(report.claims, (c) => [c.targetId, c] as const)
    );
    assert.isFalse(byId.get("prop:diamond")?.hasCycle);
    assert.isTrue(byId.get("prop:diamond")?.closedTrust);
    assert.isTrue(byId.get("prop:recSettled")?.hasCycle);
    assert.isTrue(byId.get("prop:recSettled")?.closedTrust);
    assert.isTrue(byId.get("prop:cycleUnsettled")?.hasCycle);
    assert.isFalse(byId.get("prop:cycleUnsettled")?.closedTrust);
    assert.strictEqual(
      byId.get("prop:cycleUnsettled")?.effectiveStatus,
      "agent-reviewed"
    );
    assert.isTrue(byId.get("prop:cycleMissing")?.hasCycle);
    assert.deepStrictEqual(byId.get("prop:cycleMissing")?.missingDependencies, [
      "asmp:missing",
    ]);

    const depth = 600;
    const chainNodes: Array<C.TrustNode> = [
      node("prop:root", "prop", "proved"),
      ...Arr.map(Arr.range(1, depth - 1), (i) =>
        node(`fn:n${String(i)}`, "fn", "proved")
      ),
      node(`asmp:n${String(depth)}`, "assumption", "agent-reviewed"),
    ];
    const chainEdges: Array<C.TrustEdge> = [
      edge("prop:root", "fn:n1", "uses"),
      ...Arr.map(Arr.range(1, depth - 2), (i) =>
        edge(`fn:n${String(i)}`, `fn:n${String(i + 1)}`, "calls")
      ),
      edge(`fn:n${String(depth - 1)}`, `asmp:n${String(depth)}`, "assumes"),
    ];
    const deepReport = must(
      C.computeTrustClosure(mkGraph(chainNodes, chainEdges))
    );
    assert.deepStrictEqual(deepReport.provedWithClosedTrust, []);
    assert.deepStrictEqual(deepReport.provedWithUnsettledDependencies, [
      "prop:root",
    ]);
    assert.strictEqual(
      deepReport.claims[0]?.transitiveDependencies.length,
      depth
    );
    assert.strictEqual(deepReport.claims[0]?.effectiveStatus, "agent-reviewed");
  });

  it("integrates trust closure fail-closed into AssumptionsLedger and AssuranceManifest", () => {
    const closedGraph = mkGraph(
      [
        node("Arith.comm", "prop", "proved"),
        node("Arith.assoc", "prop", "proved"),
        node("fn:add", "fn", "enforced"),
        node("pinned:nat", "pinned", "reviewed"),
      ],
      [
        edge("Arith.comm", "fn:add", "uses"),
        edge("Arith.assoc", "fn:add", "uses"),
        edge("fn:add", "pinned:nat", "needs"),
      ]
    );
    const verifiedLedger = must(
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [{ ...ax("ax:p"), trustStatus: "reviewed" }],
        trustGraph: closedGraph,
      })
    );
    rt(C.AssumptionsLedger, verifiedLedger);

    const verifiedManifest = must(
      mkManifest({
        assumptions: verifiedLedger,
        receipt: H.baseReceipt,
      })
    );
    assert.strictEqual(verifiedManifest.status, "verified");
    assert.deepStrictEqual(
      verifiedManifest.trustClosure?.provedWithClosedTrust,
      ["Arith.assoc", "Arith.comm"]
    );
    assert.deepStrictEqual(
      verifiedManifest.trustClosure?.provedWithUnsettledDependencies,
      []
    );
    rt(C.AssuranceManifest, verifiedManifest);

    const mixedGraph = mkGraph(
      [
        node("Arith.comm", "prop", "proved"),
        node("Arith.assoc", "prop", "proved"),
        node("fn:add", "fn", "proved"),
        node("asmp:human", "assumption", "reviewed"),
        node("asmp:agentOnly", "assumption", "agent-reviewed"),
      ],
      [
        edge("Arith.comm", "fn:add", "uses"),
        edge("fn:add", "asmp:human", "assumes"),
        edge("Arith.assoc", "fn:add", "uses"),
        edge("Arith.assoc", "asmp:agentOnly", "assumes"),
      ]
    );

    allFail([
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [ax("ax:p")],
        trustGraph: mixedGraph,
      }),
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [{ ...ax("ax:p"), trustStatus: "agent-reviewed" }],
      }),
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [{ ...ax("ax:p"), trustStatus: "unreviewed" }],
      }),
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [{ ...ax("ax:p"), trustStatus: "unknown" }],
      }),
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [{ ...ax("pinned:nat"), trustStatus: "agent-reviewed" }],
        trustGraph: closedGraph,
      }),
    ]);

    const assumedLedger = must(
      C.makeAssumptionsLedger({
        status: "assumed",
        sealed: true,
        entries: [ax("asmp:agentOnly", "assumption")],
        trustGraph: mixedGraph,
      })
    );
    const ledgerClosure = must(C.computeLedgerTrustClosure(assumedLedger));
    assert.deepStrictEqual(ledgerClosure.provedWithClosedTrust, ["Arith.comm"]);
    assert.deepStrictEqual(ledgerClosure.provedWithUnsettledDependencies, [
      "Arith.assoc",
    ]);
    fails(C.computeLedgerTrustClosure(H.verifiedLedger));

    const mixedManifest = must(
      mkManifest({
        assumptions: assumedLedger,
        receipt: H.baseReceipt,
      })
    );
    assert.strictEqual(mixedManifest.status, "assumed");
    assert.deepStrictEqual(mixedManifest.trustClosure?.provedWithClosedTrust, [
      "Arith.comm",
    ]);
    assert.deepStrictEqual(
      mixedManifest.trustClosure?.provedWithUnsettledDependencies,
      ["Arith.assoc"]
    );
    fails(
      mkManifest({
        status: "verified",
        assumptions: assumedLedger,
        receipt: H.baseReceipt,
      })
    );

    const crossLayerDowngradeLedger = must(
      C.makeAssumptionsLedger({
        status: "assumed",
        sealed: true,
        entries: [{ ...ax("pinned:nat"), trustStatus: "agent-reviewed" }],
        trustGraph: closedGraph,
      })
    );
    const downgradedManifest = must(
      mkManifest({
        assumptions: crossLayerDowngradeLedger,
        receipt: H.baseReceipt,
      })
    );
    assert.strictEqual(downgradedManifest.status, "assumed");
    assert.deepStrictEqual(
      downgradedManifest.trustClosure?.provedWithClosedTrust,
      []
    );
    assert.deepStrictEqual(
      downgradedManifest.trustClosure?.provedWithUnsettledDependencies,
      ["Arith.assoc", "Arith.comm"]
    );

    const partialGraph = mkGraph([node("Arith.comm", "prop", "proved")], []);
    const partialLedger = must(
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [ax("ax:p")],
        trustGraph: partialGraph,
      })
    );
    const missingTheoremManifest = must(
      mkManifest({
        assumptions: partialLedger,
        receipt: H.baseReceipt,
      })
    );
    assert.strictEqual(missingTheoremManifest.status, "inconclusive");
    assert.deepStrictEqual(
      missingTheoremManifest.trustClosure?.provedWithClosedTrust,
      ["Arith.comm"]
    );
    assert.deepStrictEqual(
      missingTheoremManifest.trustClosure?.unprovedClaims,
      ["Arith.assoc"]
    );
    fails(
      mkManifest({
        status: "verified",
        assumptions: partialLedger,
        receipt: H.baseReceipt,
      })
    );

    const decM = S.decodeUnknownResult(C.AssuranceManifest);
    const { trustClosure: _dropped, ...withoutClosure } = verifiedManifest;
    const baseManifest = must(mkManifest());
    allFail([
      decM(withoutClosure),
      decM({ ...baseManifest, trustClosure: verifiedManifest.trustClosure }),
      decM({
        ...mixedManifest,
        trustClosure: verifiedManifest.trustClosure,
      }),
    ]);

    const forgedClosure = verifiedManifest.trustClosure;
    assert.isDefined(forgedClosure);
    const decR = S.decodeUnknownResult(C.TrustClosureReport);
    allFail([
      decR({
        ...forgedClosure,
        provedWithClosedTrust: [],
        provedWithUnsettledDependencies: ["Arith.assoc", "Arith.comm"],
      }),
      decR({
        ...forgedClosure,
        reportDigest: h("fake"),
      }),
    ]);
    const decDep = S.decodeUnknownResult(C.TrustUnsettledDependency);
    allFail([
      decDep({
        id: "x",
        status: "reviewed",
        missing: false,
        kindConflict: false,
      }),
      decDep({
        id: "x",
        status: "agent-reviewed",
        missing: true,
        kindConflict: false,
      }),
      decDep({
        id: "x",
        status: "unreviewed",
        missing: false,
        kindConflict: true,
      }),
    ]);
    assert.isTrue(Result.isSuccess(decR(forgedClosure)));
  });

  it("blocks assumption laundering in TrustNode, verified ledgers, and cross-layer entries", () => {
    allFail([
      C.makeTrustGraph({
        nodes: [node("asmp:io", "assumption", "proved")],
        edges: [],
      }),
      S.decodeResult(C.TrustNode)(node("asmp:io", "assumption", "proved")),
    ]);

    const reviewedAsmpGraph = mkGraph(
      [
        node("Arith.comm", "prop", "proved"),
        node("asmp:io", "assumption", "reviewed"),
      ],
      [edge("Arith.comm", "asmp:io", "assumes")]
    );
    const enforcedAsmpGraph = mkGraph(
      [
        node("Arith.comm", "prop", "proved"),
        node("asmp:io", "assumption", "enforced"),
      ],
      [edge("Arith.comm", "asmp:io", "assumes")]
    );
    const mislabeledAssumesEdgeGraph = mkGraph(
      [
        node("Arith.comm", "prop", "proved"),
        node("pinned:io", "pinned", "reviewed"),
      ],
      [edge("Arith.comm", "pinned:io", "assumes")]
    );

    allFail([
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [ax("ax:p")],
        trustGraph: reviewedAsmpGraph,
      }),
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [ax("ax:p")],
        trustGraph: enforcedAsmpGraph,
      }),
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [ax("ax:p")],
        trustGraph: mislabeledAssumesEdgeGraph,
      }),
    ]);

    const spoofPinnedGraph = mkGraph(
      [
        node("Arith.comm", "prop", "proved"),
        node("Arith.assoc", "prop", "proved"),
        node("io", "pinned", "proved"),
      ],
      [edge("Arith.comm", "io", "uses"), edge("Arith.assoc", "io", "uses")]
    );
    const conflictingLedger = must(
      C.makeAssumptionsLedger({
        status: "assumed",
        sealed: true,
        entries: [ax("io", "assumption")],
        trustGraph: spoofPinnedGraph,
      })
    );
    const conflictClosure = must(
      C.computeLedgerTrustClosure(conflictingLedger)
    );
    assert.deepStrictEqual(conflictClosure.provedWithClosedTrust, []);
    assert.deepStrictEqual(conflictClosure.provedWithUnsettledDependencies, [
      "Arith.assoc",
      "Arith.comm",
    ]);
    assert.deepStrictEqual(conflictClosure.claims[0]?.unsettledDependencies, [
      {
        id: "io",
        status: "unknown",
        missing: false,
        kindConflict: true,
      },
    ]);

    const decClaim = S.decodeUnknownResult(C.TrustClaimClosure);
    allFail([
      decClaim({
        targetId: "prop:t",
        targetKind: "prop",
        ownStatus: "reviewed",
        effectiveStatus: "proved",
        closedTrust: true,
        hasCycle: false,
        transitiveDependencies: [],
        unsettledDependencies: [],
        missingDependencies: [],
      }),
      decClaim({
        targetId: "prop:t",
        targetKind: "prop",
        ownStatus: "proved",
        effectiveStatus: "agent-reviewed",
        closedTrust: false,
        hasCycle: false,
        transitiveDependencies: ["asmp:u"],
        unsettledDependencies: [
          {
            id: "asmp:u",
            status: "unreviewed",
            missing: false,
            kindConflict: false,
          },
        ],
        missingDependencies: [],
      }),
      decClaim({
        targetId: "prop:t",
        targetKind: "prop",
        ownStatus: "proved",
        effectiveStatus: "unknown",
        closedTrust: false,
        hasCycle: false,
        transitiveDependencies: ["fn:ghost"],
        unsettledDependencies: [
          {
            id: "fn:ghost",
            status: "unknown",
            missing: true,
            kindConflict: false,
          },
        ],
        missingDependencies: [],
      }),
    ]);

    const directPropGraph = mkGraph(
      [
        node("Arith.comm", "prop", "proved"),
        node("Arith.assoc", "prop", "proved"),
      ],
      []
    );
    const depFnGraph = mkGraph(
      [
        node("Arith.comm", "prop", "proved"),
        node("Arith.assoc", "prop", "proved"),
        node("fn:dep", "fn", "proved"),
      ],
      [
        edge("Arith.comm", "fn:dep", "uses"),
        edge("Arith.assoc", "fn:dep", "uses"),
      ]
    );

    allFail([
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [ax("Arith.comm", "axiom")],
        trustGraph: directPropGraph,
      }),
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [ax("Arith.comm", "precondition")],
        trustGraph: directPropGraph,
      }),
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [ax("fn:dep", "axiom")],
        trustGraph: depFnGraph,
      }),
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [ax("fn:dep", "precondition")],
        trustGraph: depFnGraph,
      }),
    ]);

    const axiomDepAssumed = must(
      C.makeAssumptionsLedger({
        status: "assumed",
        sealed: true,
        entries: [ax("fn:dep", "axiom"), ax("asmp:x", "assumption")],
        trustGraph: depFnGraph,
      })
    );
    const axiomDepClosure = must(C.computeLedgerTrustClosure(axiomDepAssumed));
    assert.deepStrictEqual(axiomDepClosure.provedWithClosedTrust, []);
    assert.deepStrictEqual(axiomDepClosure.provedWithUnsettledDependencies, [
      "Arith.assoc",
      "Arith.comm",
    ]);
    assert.deepStrictEqual(axiomDepClosure.claims[0]?.unsettledDependencies, [
      {
        id: "fn:dep",
        status: "unknown",
        missing: false,
        kindConflict: true,
      },
    ]);

    const nonPropTheoremGraph = mkGraph(
      [
        node("Arith.comm", "pinned", "proved"),
        node("Arith.assoc", "fn", "proved"),
      ],
      []
    );
    const nonPropLedger = must(
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [ax("ax:p")],
        trustGraph: nonPropTheoremGraph,
      })
    );
    const nonPropManifest = must(
      mkManifest({
        assumptions: nonPropLedger,
        receipt: H.baseReceipt,
      })
    );
    assert.strictEqual(nonPropManifest.status, "inconclusive");
    fails(
      mkManifest({
        status: "verified",
        assumptions: nonPropLedger,
        receipt: H.baseReceipt,
      })
    );
  });

  it("rejects every single-byte mutation of a trust-sealed AssumptionsLedger and trust fields of AssuranceManifest", () => {
    const smallGraph = mkGraph([node("Arith.comm", "prop", "proved")], []);
    const ledger = must(
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [{ ...ax("ax:p"), trustStatus: "reviewed" }],
        trustGraph: smallGraph,
      })
    );
    assert.deepStrictEqual(tamperHits(C.AssumptionsLedger, ledger), []);

    const fullGraph = mkGraph(
      [
        node("Arith.comm", "prop", "proved"),
        node("Arith.assoc", "prop", "proved"),
      ],
      []
    );
    const fullLedger = must(
      C.makeAssumptionsLedger({
        status: "verified",
        sealed: true,
        entries: [{ ...ax("ax:p"), trustStatus: "reviewed" }],
        trustGraph: fullGraph,
      })
    );
    const manifest = must(
      mkManifest({
        assumptions: fullLedger,
        receipt: H.baseReceipt,
      })
    );
    const codec = S.fromJsonString(C.AssuranceManifest);
    const encoded = S.encodeSync(codec)(manifest);
    const markers = [
      "trustGraph",
      "trustClosure",
      "provedWithClosedTrust",
      "reportDigest",
      "graphDigest",
      "trustStatus",
      "manifestDigest",
    ];
    for (const marker of markers) {
      const idx = Option.getOrElse(Str.indexOf(marker)(encoded), () => -1);
      assert.isAtLeast(idx, 0, marker);
      const positions = [idx, idx + marker.length + 3, idx + marker.length + 8];
      for (const pos of positions) {
        if (pos < encoded.length) {
          fails(S.decodeResult(codec)(H.F.flip(encoded, pos)));
        }
      }
    }
  });
});
