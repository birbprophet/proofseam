import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import {
  auditTraceSeamCoverage,
  decodeTraceCoveragePolicy,
  decodeTraceDiffReceiptWithCoverage,
  decodeTraceSeamCoverageManifest,
  diffTrace,
  type TraceCoverageEvidence,
  type TraceDiffReceiptWithCoverage,
  type TraceSeamAuditRefusal,
  type TraceSeamCoverageRequirement,
} from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";

import { baseOpts, liveDigests, protoObj } from "./fixtures.fake.ts";

export const registerAuditCoverageTests = () => {
  it.live(
    "trace-audit enforces coverage.requireStateRevisit, rejects tampering, weakening, and prototype pollution with order-invariant refusals",
    () =>
      Effect.gen(function* () {
        const revisitSteps = [
          { tick: 0, state: { frame: 0, pos: 0 } },
          { tick: 1, state: { frame: 1, pos: 5 } },
          { tick: 2, state: { frame: 0, pos: 0 } },
        ];
        const forwardSteps = [
          { tick: 0, state: { frame: 0, pos: 0 } },
          { tick: 1, state: { frame: 1, pos: 5 } },
          { tick: 2, state: { frame: 2, pos: 10 } },
        ];
        const legacyReceipt = diffTrace(forwardSteps, forwardSteps, {
          ...baseOpts,
          expectedMinTicks: 3,
        });
        const revisitReceipt = diffTrace(revisitSteps, revisitSteps, {
          ...baseOpts,
          expectedMinTicks: 3,
          coverage: { requireStateRevisit: true },
        });
        const forwardRejectedReceipt = diffTrace(forwardSteps, forwardSteps, {
          ...baseOpts,
          expectedMinTicks: 3,
          coverage: { requireStateRevisit: true },
        });

        const reqLegacy: TraceSeamCoverageRequirement = {
          seamId: "clonkers-replay",
          referenceEntrypoint: "ref.ts",
          portEntrypoint: "port.ts",
          minTicks: 3,
          tolerance: { mode: "exact" },
        };
        const reqRevisit: TraceSeamCoverageRequirement = {
          ...reqLegacy,
          coverage: { requireStateRevisit: true },
        };

        const verdict = yield* exhaustive({
          axes: {
            scenario: [
              "legacyManifestLegacyReceipt",
              "legacyManifestRevisitReceipt",
              "revisitManifestRevisitReceipt",
              "revisitManifestLegacyReceipt",
              "revisitManifestForwardReceipt",
              "tamperedCoverage",
              "inconsistentSum",
              "inconsistentFlags",
              "inconsistentTickOrder",
              "missingWitnessFields",
              "forgedNoRequirePolicy",
            ],
          } as const,
          prop: ({ scenario }) =>
            Effect.sync(() => {
              const sealWith = (
                cov: TraceCoverageEvidence
              ): TraceDiffReceiptWithCoverage => {
                const { receiptDigest: _d, ...body } = revisitReceipt;
                return C.sealTraceDiffReceipt({
                  ...body,
                  coverage: cov,
                } as C.TraceDiffReceiptBody);
              };
              switch (scenario) {
                case "legacyManifestLegacyReceipt": {
                  const rep = auditTraceSeamCoverage(
                    [reqLegacy],
                    [legacyReceipt],
                    liveDigests
                  );
                  assert.isTrue(rep.ok);
                  return;
                }
                case "legacyManifestRevisitReceipt": {
                  const rep = auditTraceSeamCoverage(
                    [reqLegacy],
                    [revisitReceipt],
                    liveDigests
                  );
                  assert.isTrue(rep.ok);
                  return;
                }
                case "revisitManifestRevisitReceipt": {
                  const rep = auditTraceSeamCoverage(
                    [reqRevisit],
                    [revisitReceipt],
                    liveDigests
                  );
                  assert.isTrue(rep.ok);
                  return;
                }
                case "revisitManifestLegacyReceipt": {
                  const rep = auditTraceSeamCoverage(
                    [reqRevisit],
                    [legacyReceipt],
                    liveDigests
                  );
                  assert.isFalse(rep.ok);
                  assert.strictEqual(
                    rep.refusals[0]?.reason,
                    "missing-state-revisit"
                  );
                  return;
                }
                case "revisitManifestForwardReceipt": {
                  const rep = auditTraceSeamCoverage(
                    [reqRevisit],
                    [forwardRejectedReceipt],
                    liveDigests
                  );
                  assert.isFalse(rep.ok);
                  assert.isTrue(
                    A.some(
                      rep.refusals,
                      (r) => r.reason === "missing-state-revisit"
                    )
                  );
                  return;
                }
                case "tamperedCoverage": {
                  const tampered = {
                    ...revisitReceipt,
                    coverage: {
                      ...revisitReceipt.coverage,
                      revisitCount: 2,
                    },
                  };
                  const rep = auditTraceSeamCoverage(
                    [reqRevisit],
                    [tampered],
                    liveDigests
                  );
                  assert.isFalse(rep.ok);
                  assert.isTrue(
                    A.some(rep.refusals, (r) => r.reason === "tampered-digest")
                  );
                  return;
                }
                case "inconsistentSum": {
                  const bad = sealWith({
                    requireStateRevisit: true,
                    stateRevisited: true,
                    uniqueStates: 3,
                    revisitCount: 1,
                    firstSeenTick: 0,
                    firstRevisitTick: 2,
                    revisitedStateDigest: C.sha256Digest("x"),
                  });
                  const rep = auditTraceSeamCoverage(
                    [reqRevisit],
                    [bad],
                    liveDigests
                  );
                  assert.isFalse(rep.ok);
                  assert.isTrue(
                    A.some(
                      rep.refusals,
                      (r) => r.reason === "inconsistent-receipt"
                    )
                  );
                  return;
                }
                case "inconsistentFlags": {
                  const bad = sealWith({
                    requireStateRevisit: true,
                    stateRevisited: false,
                    uniqueStates: 3,
                    revisitCount: 0,
                  });
                  const rep = auditTraceSeamCoverage(
                    [reqRevisit],
                    [bad],
                    liveDigests
                  );
                  assert.isFalse(rep.ok);
                  assert.isTrue(
                    A.some(
                      rep.refusals,
                      (r) => r.reason === "inconsistent-receipt"
                    )
                  );
                  return;
                }
                case "inconsistentTickOrder": {
                  const bad = sealWith({
                    requireStateRevisit: true,
                    stateRevisited: true,
                    uniqueStates: 2,
                    revisitCount: 1,
                    firstSeenTick: 2,
                    firstRevisitTick: 2,
                    revisitedStateDigest: C.sha256Digest("x"),
                  });
                  const rep = auditTraceSeamCoverage(
                    [reqRevisit],
                    [bad],
                    liveDigests
                  );
                  assert.isFalse(rep.ok);
                  assert.isTrue(
                    A.some(
                      rep.refusals,
                      (r) => r.reason === "inconsistent-receipt"
                    )
                  );
                  return;
                }
                case "missingWitnessFields": {
                  const bad = sealWith({
                    requireStateRevisit: true,
                    stateRevisited: true,
                    uniqueStates: 2,
                    revisitCount: 1,
                  });
                  const rep = auditTraceSeamCoverage(
                    [reqRevisit],
                    [bad],
                    liveDigests
                  );
                  assert.isFalse(rep.ok);
                  assert.isTrue(
                    A.some(
                      rep.refusals,
                      (r) => r.reason === "inconsistent-receipt"
                    )
                  );
                  return;
                }
                case "forgedNoRequirePolicy": {
                  const bad = sealWith({
                    requireStateRevisit: false,
                    stateRevisited: true,
                    uniqueStates: 2,
                    revisitCount: 1,
                    firstSeenTick: 0,
                    firstRevisitTick: 2,
                    revisitedStateDigest: C.sha256Digest("x"),
                  });
                  const rep = auditTraceSeamCoverage(
                    [reqRevisit],
                    [bad],
                    liveDigests
                  );
                  assert.isFalse(rep.ok);
                  assert.isTrue(
                    A.some(
                      rep.refusals,
                      (r) => r.reason === "missing-state-revisit"
                    )
                  );
                  return;
                }
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const r1 = auditTraceSeamCoverage(
          [reqRevisit],
          [legacyReceipt, forwardRejectedReceipt],
          liveDigests
        );
        const r2 = auditTraceSeamCoverage(
          [reqRevisit],
          [forwardRejectedReceipt, legacyReceipt],
          liveDigests
        );
        assert.deepStrictEqual(r1.refusals, r2.refusals);
        assert.deepStrictEqual(
          r1.refusals,
          A.sort(
            r1.refusals,
            Order.mapInput(
              Order.String,
              (x: TraceSeamAuditRefusal) =>
                `${x.seamId}\0${x.reason}\0${x.message}`
            )
          )
        );

        assert.isTrue(
          Result.isFailure(
            decodeTraceSeamCoverageManifest({
              schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
              coverage: { requireStateRevisit: true },
              seams: [
                {
                  ...reqLegacy,
                  coverage: { requireStateRevisit: false },
                },
              ],
            })
          )
        );
        const propagated = decodeTraceSeamCoverageManifest({
          schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
          coverage: { requireStateRevisit: true },
          seams: [reqLegacy],
        });
        assert.isTrue(Result.isSuccess(propagated));
        if (Result.isSuccess(propagated))
          assert.isTrue(
            propagated.success.seams[0]?.coverage?.requireStateRevisit
          );

        assert.isTrue(
          Result.isFailure(
            decodeTraceCoveragePolicy({
              requireStateRevisit: true,
              extra: 1,
            })
          )
        );
        assert.isTrue(
          Result.isFailure(decodeTraceCoveragePolicy(protoObj("__proto__")))
        );
        assert.isTrue(
          Result.isFailure(
            decodeTraceDiffReceiptWithCoverage(protoObj("constructor"))
          )
        );

        const protoStepReceipt = diffTrace(
          [{ tick: 0, state: protoObj("__proto__") }],
          [{ tick: 0, state: protoObj("__proto__") }],
          { ...baseOpts, coverage: { requireStateRevisit: true } }
        );
        assert.strictEqual(protoStepReceipt.verdict, "diverged");
        assert.strictEqual(protoStepReceipt.firstDivergence?.phase, "schema");

        const vacuousReceipt = diffTrace(revisitSteps, revisitSteps, {
          ...baseOpts,
          expectedMinTicks: 3,
          coverage: { requireStateRevisit: true },
          negativeControl: revisitSteps,
        });
        assert.strictEqual(vacuousReceipt.verdict, "VACUOUS_CHECK");
      })
  );
};
