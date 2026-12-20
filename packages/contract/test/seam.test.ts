import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import * as H from "./helpers.ts";

const { allFail, h, mkManifest, must } = H;
const { ax, claim, rt } = H.F;

const ladder = C.ASSURANCE_RUNGS;
const verified = must(mkManifest({ receipt: H.baseReceipt }));
const kernel = must(
  mkManifest({ receipt: H.baseReceipt, rung: "Kernel-Proven" })
);
const inconclusive = must(
  mkManifest({ ...H.emptyProof, rung: "Differential" })
);
const solid = C.solidSpecHash(kernel);

const propGraph = (status: C.TrustStatus) =>
  must(
    C.makeTrustGraph({
      nodes: [
        { id: "Arith.assoc", kind: "prop", status },
        { id: "Arith.comm", kind: "prop", status },
      ],
      edges: [],
    })
  );
const closureManifest = (status: C.TrustStatus, rung: C.AssuranceRung) =>
  mkManifest({
    rung,
    assumptions: must(
      C.makeAssumptionsLedger({
        status: "inconclusive",
        sealed: false,
        entries: [ax("ax:p")],
        trustGraph: propGraph(status),
      })
    ),
  });

const cex = must(
  C.makeWitnessEnvelope({
    seamId: "seam:add",
    property: "commutes",
    kind: "counterexample",
    input: { b: 2, a: [1, { y: null, x: true }] },
    observed: 3,
  })
);
const trace = (k: number) =>
  must(
    C.makeWitnessEnvelope({
      seamId: "seam:counter",
      property: "never-negative",
      kind: "trace",
      initialState: { count: 0 },
      events: Arr.map(Arr.range(1, k), (i) => ({ dec: i })),
    })
  );

const pass = (requiredRung: C.AssuranceRung = "Kernel-Proven") =>
  C.decideGate({ baseSolidSpecHash: solid, requiredRung, manifest: kernel });

describe("Assurance rungs", () => {
  it("orders the ladder totally and maps rungs monotonically onto trust", () => {
    for (const a of ladder)
      for (const b of ladder) {
        const ok = C.rungRank(a) >= C.rungRank(b);
        assert.strictEqual(C.satisfiesRung(a, b), ok);
        assert.strictEqual(
          ok,
          C.satisfiesTrustStatus(C.RUNG_TRUST_FLOOR[a], C.RUNG_TRUST_FLOOR[b])
        );
      }
    assert.isFalse(C.satisfiesRung("SMT-Bounded", "Kernel-Proven"));
  });

  it("binds the receipt rung into its digest and rejects spoofed kernel rungs", () => {
    const tagged = { ...H.baseReceipt, rung: "Kernel-Proven" as const };
    rt(C.VerificationReceipt, tagged);
    const digests = new Set(
      Arr.map(
        [H.baseReceipt, tagged, { ...tagged, rung: "Differential" as const }],
        C.receiptDigest
      )
    );
    assert.strictEqual(digests.size, 3);
    const assumed = {
      ...tagged,
      claims: [claim("Arith.comm"), claim("Arith.assoc", "assumed")],
    };
    const dup = {
      ...tagged,
      claims: [claim("Arith.comm", "proven", "a"), claim("Arith.comm")],
    };
    const decode = S.decodeResult(C.VerificationReceipt);
    const rejected = [
      decode(assumed),
      decode({ ...assumed, rung: "Differential" }),
      decode({ ...tagged, rung: "SMT-Bounded", theoremCount: 0, claims: [] }),
      decode({ ...tagged, rung: "SMT-Bounded", tcbLoc: 99_999 }),
      decode(dup),
    ];
    assert.isTrue(Arr.every(rejected, Result.isFailure));
    assert.isTrue(
      Result.isSuccess(decode({ ...H.baseReceipt, claims: assumed.claims }))
    );
  });

  it("never lets a weaker or incomplete receipt seal a kernel manifest", () => {
    const diff = { ...H.baseReceipt, rung: "Differential" as const };
    const sloppy = {
      ...H.baseReceipt,
      tcbLoc: 99_999,
      theoremCount: 3,
      claims: [...H.baseReceipt.claims, claim("Extra.sorry", "assumed")],
    };
    const withReceipt = (
      receipt: C.VerificationReceipt,
      rung?: C.AssuranceRung
    ) =>
      mkManifest({
        receipt,
        receiptDigest: C.receiptDigest(receipt),
        ...(rung === undefined ? {} : { rung }),
      });
    assert.strictEqual(must(withReceipt(diff)).status, "inconclusive");
    assert.strictEqual(
      must(withReceipt(diff, "Differential")).rung,
      "Differential"
    );
    allFail([
      withReceipt(diff, "Kernel-Proven"),
      withReceipt(sloppy, "Kernel-Proven"),
    ]);
  });

  it("seals manifest rungs only up to the evidence ceiling", () => {
    rt(C.AssuranceManifest, kernel);
    rt(C.AssuranceManifest, inconclusive);
    assert.notStrictEqual(kernel.manifestDigest, verified.manifestDigest);
    assert.strictEqual(verified.rung, undefined);
    assert.deepStrictEqual(
      C.manifestRungCeiling(verified),
      Option.some("Kernel-Proven")
    );
    assert.deepStrictEqual(
      C.manifestRungCeiling(inconclusive),
      Option.some("Differential")
    );
    assert.isTrue(
      Option.isNone(C.manifestRungCeiling({ ...inconclusive, vectorCount: 0 }))
    );
    const smt = must(closureManifest("enforced", "SMT-Bounded"));
    assert.strictEqual(smt.status, "inconclusive");
    assert.deepStrictEqual(
      C.manifestRungCeiling(smt),
      Option.some("SMT-Bounded")
    );
    must(closureManifest("reviewed", "Differential"));
    allFail([
      closureManifest("agent-reviewed", "Differential"),
      closureManifest("unknown", "Differential"),
      mkManifest({ ...H.emptyProof, rung: "Kernel-Proven" }),
      mkManifest({ ...H.emptyProof, rung: "SMT-Bounded" }),
      mkManifest({
        ...H.emptyProof,
        differentialVectors: [],
        rung: "Differential",
      }),
      closureManifest("enforced", "Kernel-Proven"),
      closureManifest("reviewed", "SMT-Bounded"),
      mkManifest({
        receipt: { ...H.baseReceipt, rung: "SMT-Bounded" },
        receiptDigest: C.receiptDigest({
          ...H.baseReceipt,
          rung: "SMT-Bounded",
        }),
        rung: "Kernel-Proven",
      }),
    ]);
  });

  it("ignores non-prop or unsettled closure claims when capping rungs", () => {
    const ledger = (nodes: ReadonlyArray<C.TrustNode>) =>
      must(
        C.makeAssumptionsLedger({
          status: "inconclusive",
          sealed: false,
          entries: [],
          trustGraph: must(C.makeTrustGraph({ nodes, edges: [] })),
        })
      );
    const asAssumption = ledger([
      { id: "Arith.assoc", kind: "assumption", status: "enforced" },
      { id: "Arith.comm", kind: "fn", status: "enforced" },
    ]);
    const extraUnsettled = ledger([
      { id: "Arith.assoc", kind: "prop", status: "enforced" },
      { id: "Arith.comm", kind: "prop", status: "enforced" },
      { id: "Other", kind: "prop", status: "agent-reviewed" },
    ]);
    const results = [
      mkManifest({ assumptions: asAssumption, rung: "SMT-Bounded" }),
      mkManifest({ assumptions: extraUnsettled, rung: "SMT-Bounded" }),
      mkManifest({ assumptions: extraUnsettled, rung: "Differential" }),
    ];
    assert.isTrue(Arr.every(results, Result.isFailure));
  });

  it("rejects a weaker manifest relabelled as a stronger rung", () => {
    const relabel = (m: C.AssuranceManifest, rung: C.AssuranceRung) =>
      S.decodeResult(C.AssuranceManifest)({ ...m, rung });
    const results = [
      relabel(inconclusive, "SMT-Bounded"),
      relabel(inconclusive, "Kernel-Proven"),
      relabel(kernel, "Differential"),
    ];
    assert.isTrue(Arr.every(results, Result.isFailure));
  });
});

describe("Witness envelope", () => {
  it("round-trips counterexamples and stateful traces under one schema", () => {
    for (const w of [cex, trace(3)]) rt(C.WitnessEnvelope, w);
    assert.strictEqual(trace(2).kind, "trace");
    allFail([
      S.decodeUnknownResult(C.WitnessEnvelope)({ ...cex, observed: 4 }),
      S.decodeUnknownResult(C.WitnessEnvelope)({ ...trace(2), events: [] }),
      S.decodeUnknownResult(C.WitnessEnvelope)({ ...cex, kind: "trace" }),
    ]);
  });

  it("hashes canonical JSON independent of object key order", () => {
    const reordered = must(
      C.makeWitnessEnvelope({
        seamId: "seam:add",
        property: "commutes",
        kind: "counterexample",
        input: { a: [1, { x: true, y: null }], b: 2 },
        observed: 3,
      })
    );
    assert.strictEqual(reordered.witnessDigest, cex.witnessDigest);
  });

  it("renders canonical JSON text with sorted keys and rejects non-finite numbers", () => {
    const cases: ReadonlyArray<readonly [S.Json, string]> = [
      [null, "null"],
      [-1.5, "-1.5"],
      ["\u00e9", '"\u00e9"'],
      [[], "[]"],
      [{}, "{}"],
      [
        { "2": 2, "10": 1, b: [{ d: 1, c: 2 }] },
        '{"10":1,"2":2,"b":[{"c":2,"d":1}]}',
      ],
    ];
    for (const [j, text] of cases) {
      assert.strictEqual(C.canonicalJson(j), text);
      assert.deepStrictEqual(S.decodeSync(S.fromJsonString(S.Json))(text), j);
    }
    const base = {
      seamId: "s",
      property: "p",
      kind: "counterexample" as const,
    };
    allFail([
      C.makeWitnessEnvelope({ ...base, input: Number.NaN }),
      C.makeWitnessEnvelope({
        ...base,
        input: { x: Number.POSITIVE_INFINITY },
      }),
    ]);
  });
});

describe("Split-exit gate verdict", () => {
  it("maps each verdict to its exit code", () => {
    const sealed = pass();
    const violation = C.decideGate({
      baseSolidSpecHash: solid,
      requiredRung: "Kernel-Proven",
      manifest: kernel,
      counterexample: cex,
    });
    const boundary = C.decideGate({
      baseSolidSpecHash: h("old-spec"),
      requiredRung: "Kernel-Proven",
      manifest: kernel,
      counterexample: cex,
      boundaryWitnesses: [trace(2), cex, trace(1), cex],
    });
    const infra = C.decideGate({
      baseSolidSpecHash: solid,
      requiredRung: "Differential",
      infraError: "sandbox-timeout",
    });
    const got = Arr.map([sealed, infra, violation, boundary], (v) => [
      v.verdict,
      C.gateExitCode(v),
    ]);
    assert.deepStrictEqual(got, [
      ["PASS_SEALED", 0],
      ["INFRA_ERROR", 1],
      ["IMPL_VIOLATION", 2],
      ["BOUNDARY_CHANGE", 3],
    ]);
    assert.strictEqual(
      boundary.verdict === "BOUNDARY_CHANGE" ? boundary.witnesses.length : 0,
      3
    );
    for (const v of [sealed, infra, violation, boundary]) rt(C.GateVerdict, v);
  });

  it("fails closed on missing evidence and insufficient rungs", () => {
    const reason = (v: C.GateVerdict) =>
      v.verdict === "INFRA_ERROR" ? v.reason : v.verdict;
    const tampered = { ...cex, observed: 999 };
    const at = (p: Partial<C.GateEvidence>) =>
      reason(
        C.decideGate({
          baseSolidSpecHash: solid,
          requiredRung: "Differential",
          manifest: kernel,
          ...p,
        })
      );
    const boundary = (boundaryWitnesses: ReadonlyArray<C.WitnessEnvelope>) =>
      C.decideGate({
        baseSolidSpecHash: h("old"),
        requiredRung: "Differential",
        manifest: kernel,
        boundaryWitnesses,
      });
    assert.deepStrictEqual(
      [
        reason(
          C.decideGate({
            baseSolidSpecHash: solid,
            requiredRung: "Differential",
            manifest: { ...kernel, rung: "Differential" },
          })
        ),
        reason(
          C.decideGate({
            baseSolidSpecHash: C.solidSpecHash(verified),
            requiredRung: "Differential",
            manifest: verified,
          })
        ),
        reason(
          C.decideGate({
            baseSolidSpecHash: C.solidSpecHash(inconclusive),
            requiredRung: "SMT-Bounded",
            manifest: inconclusive,
          })
        ),
        reason(boundary([])),
        reason(boundary(Arr.map(Arr.range(1, 6), trace))),
        reason(boundary(Arr.map(Arr.range(1, 5), trace))),
        reason(pass("Differential")),
        at({ boundaryWitnesses: [cex] }),
        at({ baseSolidSpecHash: h("old"), boundaryWitnesses: [cex, tampered] }),
        at({ baseSolidSpecHash: h("old"), boundaryWitnesses: [tampered] }),
        at({ counterexample: tampered }),
        at({ baseSolidSpecHash: "not-a-sha256" as C.Sha256Digest }),
        at({ infraError: "" }),
      ],
      [
        "invalid-manifest",
        "rung-below-required",
        "rung-below-required",
        "boundary-witnesses-required",
        "boundary-witness-budget-exceeded",
        "BOUNDARY_CHANGE",
        "PASS_SEALED",
        "unexpected-boundary-witnesses",
        "invalid-boundary-witness",
        "invalid-boundary-witness",
        "invalid-counterexample",
        "invalid-gate-request",
        "unspecified-infra-error",
      ]
    );
  });

  it("returns INFRA_ERROR without throwing on untyped counterexamples missing witnessDigest", () => {
    const missingDigest = { ...cex };
    Reflect.deleteProperty(missingDigest, "witnessDigest");
    const empty = { ...cex };
    for (const key of Reflect.ownKeys(empty))
      Reflect.deleteProperty(empty, key);
    for (const counterexample of [missingDigest, empty]) {
      const verdict = C.decideGate({
        baseSolidSpecHash: solid,
        requiredRung: "Differential",
        manifest: kernel,
        counterexample,
      });
      assert.strictEqual(verdict.verdict, "INFRA_ERROR");
      if (verdict.verdict === "INFRA_ERROR")
        assert.strictEqual(verdict.reason, "invalid-counterexample");
      assert.strictEqual(C.gateExitCode(verdict), 1);
      rt(C.GateVerdict, verdict);
    }
  });

  it("rejects verdicts that spoof rung, spec stability or kind", () => {
    const sealed = pass();
    const violation = must(
      C.makeGateVerdict({
        verdict: "IMPL_VIOLATION",
        baseSolidSpecHash: solid,
        headSolidSpecHash: solid,
        counterexample: cex,
      })
    );
    const decode = S.decodeUnknownResult(C.GateVerdict);
    const results = [
      decode({ ...sealed, rung: "Differential" }),
      decode({ ...sealed, headSolidSpecHash: h("other") }),
      decode({ ...violation, verdict: "BOUNDARY_CHANGE", witnesses: [cex] }),
      C.makeGateVerdict({
        verdict: "PASS_SEALED",
        baseSolidSpecHash: solid,
        headSolidSpecHash: solid,
        manifestDigest: kernel.manifestDigest,
        rung: "SMT-Bounded",
        requiredRung: "Kernel-Proven",
      }),
      C.makeGateVerdict({
        verdict: "IMPL_VIOLATION",
        baseSolidSpecHash: solid,
        headSolidSpecHash: h("x"),
        counterexample: cex,
      }),
      C.makeGateVerdict({
        verdict: "BOUNDARY_CHANGE",
        baseSolidSpecHash: solid,
        headSolidSpecHash: solid,
        witnesses: [cex],
      }),
      decode({ ...violation, counterexample: { ...cex, observed: 9 } }),
    ];
    assert.isTrue(Arr.every(results, Result.isFailure));
  });
});
