import { createHmac } from "node:crypto";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import {
  mintAntiTheaterReceipt,
  verifyMintedAntiTheaterReceipt,
} from "@proofseam/core/verifier/anti-theater-mint";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  type AntiTheaterEvidence,
  assembleAntiTheaterCandidate,
} from "../../src/verifier/anti-theater-evidence.ts";

type Check = C.AntiTheaterVerdict["refusals"][number]["check"];
type Audit = AntiTheaterEvidence["audit"];
type Def = NonNullable<Audit["elaboratedDefs"]>[number];
type Fault = readonly [
  Check,
  string,
  (e: AntiTheaterEvidence) => AntiTheaterEvidence,
];

const def = (name: string, calls: ReadonlyArray<string>): Def => ({
  name,
  moduleName: "M",
  kind: "def",
  isPublic: true,
  isAuxiliary: false,
  isProp: false,
  isType: false,
  isDerived: false,
  isChoiceSpec: false,
  calls,
});

const onAudit =
  (f: (a: Audit) => Partial<Audit>) =>
  (e: AntiTheaterEvidence): AntiTheaterEvidence => ({
    ...e,
    audit: { ...e.audit, ...f(e.audit) },
  });
const onReceipt = (f: (r: Audit["receipt"]) => Partial<Audit["receipt"]>) =>
  onAudit((a) => ({ receipt: { ...a.receipt, ...f(a.receipt) } }));
const onDef = (name: string, patch: Partial<Def>) =>
  onAudit((a) => ({
    elaboratedDefs: Arr.map(a.elaboratedDefs ?? [], (d) =>
      d.name === name ? { ...d, ...patch } : d
    ),
  }));
const onTheorem = (
  patch: Partial<NonNullable<Audit["elaboratedTheorems"]>[number]>
) =>
  onAudit((a) => ({
    elaboratedTheorems: Arr.map(a.elaboratedTheorems ?? [], (t) => ({
      ...t,
      ...patch,
    })),
  }));
const onReport =
  (patch: Partial<AntiTheaterEvidence["assay"]["reports"][number]>) =>
  (e: AntiTheaterEvidence): AntiTheaterEvidence => ({
    ...e,
    assay: {
      ...e.assay,
      reports: Arr.map(e.assay.reports, (r) => ({ ...r, ...patch })),
    },
  });
const onEmission =
  (patch: Partial<NonNullable<AntiTheaterEvidence["assay"]["emission"]>>) =>
  (e: AntiTheaterEvidence): AntiTheaterEvidence =>
    e.assay.emission === undefined
      ? e
      : {
          ...e,
          assay: { ...e.assay, emission: { ...e.assay.emission, ...patch } },
        };
const onVacuity = (status: "vacuous" | "unwitnessed" | "witnessed") =>
  onAudit((a) => ({
    vacuity: Arr.map(a.vacuity, (v) => ({
      name: v.name,
      hypothesisCount: 1,
      status,
    })),
  }));
const evidenceText = (axioms: string) =>
  onReceipt((r) => ({
    claims: Arr.map(r.claims, (c) => ({
      ...c,
      evidence: `lean4 kernel proof; axioms: ${axioms}; mem=watchdog; sandbox=bwrap`,
    })),
  }));

const other = C.sha256Digest("other");
const FAULTS: ReadonlyArray<Fault> = [
  ["non-vacuity", "unwitnessed premise", onVacuity("unwitnessed")],
  ["non-vacuity", "witness without a theorem", onVacuity("witnessed")],
  ["non-vacuity", "missing vacuity row", onAudit(() => ({ vacuity: [] }))],
  [
    "universal-statement",
    "ground theorem",
    onTheorem({ universality: "groundRfl" }),
  ],
  [
    "universal-statement",
    "theorem about something else",
    onTheorem({ typeRefs: ["entry"] }),
  ],
  [
    "universal-statement",
    "auxiliary theorem",
    onTheorem({ isAuxiliary: true }),
  ],
  ["callgraph-binding", "isolated target", onDef("entry", { calls: [] })],
  [
    "callgraph-binding",
    "entry is the target",
    (e) => ({ ...onDef("target", { calls: ["target"] })(e), entry: "target" }),
  ],
  ["callgraph-binding", "private entry", onDef("entry", { isPublic: false })],
  ["callgraph-binding", "foreign entry", onDef("entry", { moduleName: "N" })],
  ["callgraph-binding", "derived type", onDef("target", { isType: true })],
  ["callgraph-binding", "artifact drift", onEmission({ outputDigest: other })],
  [
    "callgraph-binding",
    "emission of another entry",
    onEmission({ entry: "x" }),
  ],
  [
    "callgraph-binding",
    "no emission",
    (e) => ({
      ...e,
      assay: {
        moduleName: e.assay.moduleName,
        specHash: e.assay.specHash,
        reports: e.assay.reports,
      },
    }),
  ],
  [
    "mutant-floor",
    "equivalent mutant counts against the floor",
    (e) =>
      onReport({
        equivalent: 1,
        total: (e.assay.reports[0]?.total ?? 0) + 1,
      })(e),
  ],
  ["mutant-floor", "report of another target", onReport({ target: "entry" })],
  ["conclusive-status", "Assay hole", onReport({ verdict: "vacuous" })],
  ["conclusive-status", "Assay warning", onReport({ warnings: ["w"] })],
  [
    "conclusive-status",
    "duplicate reports",
    (e) => ({
      ...e,
      assay: {
        ...e.assay,
        reports: [...e.assay.reports, ...e.assay.reports],
      },
    }),
  ],
  [
    "conclusive-status",
    "diagnostic audit",
    onReceipt(() => ({ mode: "diagnostic" })),
  ],
  [
    "conclusive-status",
    "over budget",
    onReceipt((r) => ({ tcbLoc: r.deBruijnBudgetLoc + 1 })),
  ],
  [
    "assumptions-closed",
    "non-standard axiom",
    evidenceText("propext,Extra.axiom"),
  ],
  [
    "assumptions-closed",
    "malformed evidence",
    onReceipt((r) => ({
      claims: Arr.map(r.claims, (c) => ({ ...c, evidence: "trust me" })),
    })),
  ],
  [
    "assumptions-closed",
    "laundered theorem",
    onAudit(() => ({ parameterLaunderingTheorems: ["pin"] })),
  ],
  [
    "assumptions-closed",
    "internal axiom",
    onAudit((a) => ({
      metrics: { ...a.metrics, internalAxiomViolations: ["Init.bad"] },
    })),
  ],
  [
    "assumptions-closed",
    "assumed sibling claim",
    onReceipt((r) => ({
      claims: [
        ...r.claims,
        { name: "ax", status: "assumed", evidence: "expected axiom" },
      ],
    })),
  ],
  [
    "kernel-replay",
    "no replayed modules",
    (e) => ({ ...e, replay: { ...e.replay, modules: [], rehashed: [] } }),
  ],
  [
    "kernel-replay",
    "replay of another module",
    (e) => ({
      ...e,
      replay: {
        ...e.replay,
        modules: [{ moduleName: "N", sha256: other }],
        rehashed: [{ moduleName: "N", sha256: other }],
      },
    }),
  ],
  [
    "kernel-replay",
    "olean changed during replay",
    (e) => ({
      ...e,
      replay: { ...e.replay, rehashed: [{ moduleName: "M", sha256: other }] },
    }),
  ],
  [
    "kernel-replay",
    "extra rehashed module",
    (e) => ({
      ...e,
      replay: {
        ...e.replay,
        rehashed: [...e.replay.rehashed, { moduleName: "N", sha256: other }],
      },
    }),
  ],
  [
    "digest-integrity",
    "spec drift between audit and Assay",
    (e) => ({ ...e, assay: { ...e.assay, specHash: other } }),
  ],
  [
    "digest-integrity",
    "Assay of another module",
    (e) => ({ ...e, assay: { ...e.assay, moduleName: "N" } }),
  ],
];

const build = (relays: number, killed: number, witnessed: boolean) => {
  const spec = C.sha256Digest(`spec-${String(relays)}-${String(killed)}`);
  const artifact = C.sha256Digest(`artifact-${String(killed)}`);
  const relay = (i: number) => (i === relays ? "target" : `relay${String(i)}`);
  const evidence: AntiTheaterEvidence = {
    target: "target",
    theorem: "pin",
    entry: "entry",
    audit: {
      receipt: {
        moduleName: "M",
        specHash: spec,
        backend: "lean4",
        toolchain: "lean",
        tcbLoc: 10,
        deBruijnBudgetLoc: 2200,
        theoremCount: 1,
        mode: "strict",
        claims: [
          {
            name: "pin",
            status: "proven",
            evidence:
              "lean4 kernel proof; axioms: propext; mem=watchdog; sandbox=bwrap",
          },
        ],
      },
      metrics: {
        customDefCount: 1,
        atomicAssumptionCount: 0,
        internalAxiomViolations: [],
        specAndAssumptionsLoc: 1,
        proofMachineryLoc: 0,
      },
      parameterLaunderingTheorems: [],
      compiledDefs: [],
      vacuity: [
        witnessed
          ? {
              name: "pin",
              hypothesisCount: 1,
              status: "witnessed",
              witnessTheorem: "pin_nonvacuous",
            }
          : { name: "pin", hypothesisCount: 0, status: "unconditioned" },
      ],
      vacuousTheorems: [],
      elaboratedDefs: [
        def("entry", ["entry", relay(0)]),
        ...Arr.makeBy(relays, (i) => def(`relay${String(i)}`, [relay(i + 1)])),
        def("target", []),
        def("unrelated", ["target"]),
      ],
      elaboratedTheorems: [
        {
          name: "pin",
          moduleName: "M",
          universality: "universal",
          isDerived: false,
          typeRefs: ["target"],
          valueRefs: [],
        },
      ],
    },
    replay: {
      checkerDigest: C.sha256Digest("checker"),
      modules: [{ moduleName: "M", sha256: C.sha256Digest("olean") }],
      rehashed: [{ moduleName: "M", sha256: C.sha256Digest("olean") }],
    },
    assay: {
      moduleName: "M",
      specHash: spec,
      reports: [
        {
          target: "target",
          verdict: "sound",
          total: killed + 1,
          killed,
          holes: 0,
          untested: 0,
          equivalent: 0,
          timedOut: 0,
          stillborn: 1,
          holeMessages: [],
          warnings: [],
        },
      ],
      emission: {
        entry: "entry",
        seed: killed,
        artifactDigest: artifact,
        outputDigest: artifact,
      },
    },
  };
  return evidence;
};

const checksOf = (e: AntiTheaterEvidence) =>
  Arr.map(
    C.acceptAntiTheaterReceipt(assembleAntiTheaterCandidate(e).receipt)
      .refusals,
    (r) => r.check
  );

it.effect(
  "derives every refusal from verifier evidence and accepts only bound evidence",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x185b_0001,
        runs: 60,
        gen: (t) => ({
          relays: t.int(1, 5),
          killed: t.int(1, 9),
          witnessed: t.int(0, 1) === 1,
        }),
        prop: ({ relays, killed, witnessed }) =>
          Effect.sync(() => {
            const clean = build(relays, killed, witnessed);
            assert.deepStrictEqual(checksOf(clean), []);
            const { nodes, receipt } = assembleAntiTheaterCandidate(clean);
            const name = (id: number | null | undefined) =>
              nodes[id ?? -1] ?? "";
            assert.strictEqual(
              name(receipt.witness),
              witnessed
                ? "premise:witness:pin_nonvacuous"
                : "premise:unconditioned:pin"
            );
            assert.strictEqual(
              name(receipt.surface.productionEntries[0]),
              "entry"
            );
            assert.isTrue(
              Str.startsWith("artifact:sha256:")(
                name(receipt.surface.liveSinks[0])
              )
            );
            assert.strictEqual(receipt.surface.calls.length, relays + 1);
            assert.isTrue(
              Arr.every(
                [...receipt.surface.calls, ...receipt.surface.flows],
                ([a, b]) => a !== b
              )
            );
            assert.notInclude(nodes, "unrelated");
            for (const [check, label, inject] of FAULTS)
              assert.include(checksOf(inject(clean)), check, label);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "refuses reflexive surfaces and forged mints",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x185b_0002,
        runs: 60,
        gen: (t) => ({
          node: t.int(0, 40),
          field: t.int(50, 90),
          key: t.int(0, 0xffff),
        }),
        prop: ({ node, field, key }) =>
          Effect.sync(() => {
            const evidence = build(1, 3, false);
            const { nodes, receipt } = assembleAntiTheaterCandidate(evidence);
            const surface = {
              productionEntries: [node],
              calls: [[node, node]] as ReadonlyArray<readonly [number, number]>,
              verifiedFunction: node,
              verifiedOutputField: field,
              flows: [[field, field + 1]] as ReadonlyArray<
                readonly [number, number]
              >,
              liveSinks: [field + 1],
            };
            const reasons = (s: typeof surface) =>
              Arr.map(
                C.acceptAntiTheaterReceipt({ ...receipt, surface: s }).refusals,
                (r) => r.reason
              );
            assert.deepStrictEqual(reasons(surface), [
              "no production entry reaches verified function",
            ]);
            assert.deepStrictEqual(
              reasons({
                ...surface,
                productionEntries: [node + 1],
                calls: [[node + 1, node]],
                flows: [[field, field]],
                liveSinks: [field],
              }),
              ["verified output reaches no live sink"]
            );
            const body = {
              schemaVersion: "anti-theater-mint/1" as const,
              moduleName: "M",
              target: "target",
              theorem: "pin",
              entry: "entry",
              seed: 3,
              specHash: evidence.assay.specHash,
              policyDigest: evidence.assay.specHash,
              nodes,
              assay: evidence.assay,
              receipt,
            };
            const seal = `hmac-sha256:${createHmac("sha256", String(key))
              .update(JSON.stringify(body))
              .digest("hex")}`;
            const forged = verifyMintedAntiTheaterReceipt({ ...body, seal });
            assert.isTrue(Result.isFailure(forged));
            if (Result.isFailure(forged))
              assert.strictEqual(
                forged.failure,
                "seal was not minted by this verifier process"
              );
            assert.isTrue(
              Result.isFailure(verifyMintedAntiTheaterReceipt(body))
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "refuses unpinned or injected mint requests before running Lean",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x185b_0006,
        runs: 40,
        gen: (t) => ({
          field: t.pick(["target", "theorem", "entry"] as const) ?? "target",
          bad: t.pick(["a b", "", "a\n#eval 1", "(x)", "a;b"] as const) ?? "",
          unpinned: t.int(0, 1) === 1,
        }),
        prop: ({ field, bad, unpinned }) =>
          Effect.gen(function* () {
            const result = yield* mintAntiTheaterReceipt({
              projectDir: "/nonexistent",
              moduleName: "M",
              specHash: unpinned ? "unpinned" : other,
              target: "t",
              theorem: "p",
              entry: "e",
              seed: 1,
              artifactPath: "/nonexistent/artifact",
              [field]: bad,
            }).pipe(Effect.result);
            assert.isTrue(Result.isFailure(result));
            if (Result.isFailure(result))
              assert.include(
                result.failure.message,
                unpinned ? "pinned spec hash" : "Invalid declaration name"
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);
