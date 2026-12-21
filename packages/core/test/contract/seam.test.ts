import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import * as H from "./helpers.ts";

const { h, mkManifest, must } = H;
const verified = must(mkManifest({ receipt: H.baseReceipt }));
const kernel = must(
  mkManifest({ receipt: H.baseReceipt, rung: "Kernel-Proven" })
);
const inconclusive = must(
  mkManifest({ ...H.emptyProof, rung: "Differential" })
);
const solid = C.solidSpecHash(kernel);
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

describe("Assurance rungs and gate verdicts", () => {
  it("orders rungs and seals only up to the evidence ceiling", () => {
    assert.isTrue(
      Arr.every(C.ASSURANCE_RUNGS, (a) =>
        Arr.every(
          C.ASSURANCE_RUNGS,
          (b) => C.rungRank(a) >= C.rungRank(b) === C.satisfiesRung(a, b)
        )
      ) &&
        C.rungRank("Kernel-Proven") === 3 &&
        C.isSettledTrustStatus("proved") &&
        !C.isSettledTrustStatus("unreviewed") &&
        S.is(C.AssuranceManifest)(verified) &&
        S.is(C.AssuranceManifest)(inconclusive) &&
        S.is(C.AssuranceManifest)(kernel) &&
        !S.is(C.AssuranceManifest)({ ...kernel, rung: "SMT-Bounded" }) &&
        !C.satisfiesRung("SMT-Bounded", "Kernel-Proven")
    );
  });

  it("round-trips witness envelopes and canonicalizes JSON", () => {
    const reordered = must(
      C.makeWitnessEnvelope({
        seamId: "seam:add",
        property: "commutes",
        kind: "counterexample",
        input: { a: [1, { x: true, y: null }], b: 2 },
        observed: 3,
      })
    );
    assert.isTrue(
      reordered.witnessDigest === cex.witnessDigest &&
        cex.witnessDigest !== trace(1).witnessDigest &&
        C.canonicalJson({ b: [2], a: 1 }) === '{"a":1,"b":[2]}' &&
        S.is(C.WitnessEnvelope)(cex) &&
        !S.is(C.WitnessEnvelope)({ ...cex, observed: 4 }) &&
        !S.is(C.WitnessEnvelope)({ ...trace(1), events: [] }) &&
        !Result.isSuccess(
          C.makeWitnessEnvelope({
            seamId: "s",
            property: "p",
            kind: "counterexample",
            input: Number.NaN,
          })
        )
    );
  });

  it("maps gate verdicts to split exit codes and fails closed", () => {
    const sealed = C.decideGate({
      baseSolidSpecHash: solid,
      requiredRung: "Kernel-Proven",
      manifest: kernel,
    });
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
      boundaryWitnesses: [trace(2), cex, trace(1), cex],
    });
    const infra = C.decideGate({
      baseSolidSpecHash: solid,
      requiredRung: "Differential",
      manifest: kernel,
      infraError: "sandbox-timeout",
    });
    const vacuous = C.makeGateVerdict({
      verdict: "VACUOUS_CHECK",
      reason: "negative control passed",
    });
    assert.deepStrictEqual(
      Arr.map([sealed, infra, violation, boundary], (v) => [
        v.verdict,
        C.gateExitCode(v),
      ]),
      [
        ["PASS_SEALED", 0],
        ["INFRA_ERROR", 1],
        ["IMPL_VIOLATION", 2],
        ["BOUNDARY_CHANGE", 3],
      ]
    );
    assert.isTrue(
      Result.isSuccess(vacuous) &&
        vacuous.success.verdict === "VACUOUS_CHECK" &&
        C.gateExitCode(vacuous.success) === 2
    );
    assert.isTrue(
      boundary.verdict === "BOUNDARY_CHANGE" &&
        boundary.witnesses.length === 3 &&
        Arr.every([sealed, infra, violation, boundary], S.is(C.GateVerdict))
    );
    const reason = (v: C.GateVerdict) =>
      v.verdict === "INFRA_ERROR" ? v.reason : v.verdict;
    const at = (p: Partial<C.GateEvidence>) =>
      reason(
        C.decideGate({
          baseSolidSpecHash: solid,
          requiredRung: "Differential",
          manifest: kernel,
          ...p,
        })
      );
    assert.isTrue(
      at({ infraError: "" }) === "unspecified-infra-error" &&
        at({ baseSolidSpecHash: "bad" }) === "invalid-gate-request" &&
        at({ counterexample: { ...cex, witnessDigest: h("wrong") } }) ===
          "invalid-counterexample" &&
        reason(
          C.decideGate({
            baseSolidSpecHash: h("old"),
            requiredRung: "Differential",
            manifest: kernel,
            boundaryWitnesses: [],
          })
        ) === "boundary-witnesses-required" &&
        Result.isFailure(
          C.makeGateVerdict({
            verdict: "PASS_SEALED",
            baseSolidSpecHash: solid,
            headSolidSpecHash: solid,
            manifestDigest: kernel.manifestDigest,
            rung: "SMT-Bounded",
            requiredRung: "Kernel-Proven",
          })
        )
    );
  });
});
