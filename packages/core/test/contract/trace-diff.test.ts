import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

const h = C.sha256Digest;
const body: C.TraceDiffReceiptBody = {
  schemaVersion: C.TRACE_DIFF_SCHEMA_VERSION,
  seamId: "seam:add",
  referenceEntrypoint: "ref",
  referenceDigest: h("ref"),
  portEntrypoint: "port",
  portDigest: h("port"),
  ticksChecked: 3,
  expectedMinTicks: 2,
  tolerance: { mode: "exact" },
  verdict: "equivalent",
  firstDivergence: null,
  minimalPrefix: [],
};

describe("trace-diff schemas and JSON codec", () => {
  it("seals receipts, checks verdict problems, and decodes strictly", () => {
    const r = C.sealTraceDiffReceipt(body);
    assert.isTrue(
      r.receiptDigest === C.computeTraceDiffReceiptDigest(body) &&
        C.traceDiffReceiptProblems(r).length === 0 &&
        Result.isSuccess(C.decodeTraceDiffReceipt(r)) &&
        Result.isFailure(C.decodeTraceDiffReceipt({ ...r, extra: 1 })) &&
        Result.isFailure(
          C.decodeTraceDiffReceipt({
            ...r,
            tolerance: { mode: "exact", extra: 1 },
          })
        ) &&
        C.traceDiffReceiptProblems({ ...r, verdict: "diverged" }).length > 0 &&
        C.traceDiffReceiptProblems({ ...r, ticksChecked: 1 }).length > 0 &&
        S.is(C.TraceTolerance)({ mode: "ulp", maxUlps: 1 }) &&
        S.is(C.TraceTolerance)({ mode: "abs", epsilon: 0.5 }) &&
        !S.is(C.TraceTolerance)({ mode: "abs", epsilon: -1 }) &&
        S.is(C.TraceFieldTolerance)({
          mode: "ulp",
          maxUlps: 2,
          precision: "f32",
        }) &&
        !S.is(C.TraceStep)({ tick: -1, state: {} })
    );
  });

  it("round-trips special JSON values and seam schemas", () => {
    const divergence = {
      tick: 0,
      phase: "state" as const,
      fieldPath: "x",
      minimalPrefixLength: 1,
      message: "m",
    };
    const manifest = {
      schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
      seams: [
        {
          seamId: "s",
          referenceEntrypoint: "r",
          portEntrypoint: "p",
          minTicks: 1,
          tolerance: { mode: "exact" },
        },
      ],
    };
    assert.isTrue(
      Result.isSuccess(C.decodeTraceSeamManifest(manifest)) &&
        Result.isFailure(
          C.decodeTraceSeamManifest({ ...manifest, extra: 1 })
        ) &&
        Result.isSuccess(C.decodeTraceJson(C.encodeTraceJson(1))) &&
        Result.isFailure(C.decodeTraceJson("not json")) &&
        S.is(C.TraceSeamAuditReport)({
          schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
          ok: true,
          seamsChecked: 0,
          passedSeams: [],
          refusals: [],
        }) &&
        S.is(C.TraceFailingVector)({
          schemaVersion: C.TRACE_VECTOR_SCHEMA_VERSION,
          seamId: "s",
          receiptDigest: h("r"),
          tolerance: { mode: "exact" },
          divergence,
          referenceSteps: [],
          portSteps: [],
        }) &&
        S.is(C.TraceSeamRefusal)({
          seamId: "s",
          reason: "empty-manifest",
          message: "m",
        }) &&
        S.is(C.TraceSeamRequirement)({
          seamId: "s",
          referenceEntrypoint: "r",
          portEntrypoint: "p",
          minTicks: 1,
          tolerance: { mode: "exact" },
        }) &&
        S.is(C.TraceDiffVerdict)("incomplete") &&
        S.is(C.TraceDiffVerdict)("VACUOUS_CHECK") &&
        S.is(C.TracePrecision)("f64") &&
        S.is(C.TraceDivergencePhase)("length") &&
        S.is(C.TraceDivergence)(divergence)
    );
    assert.deepStrictEqual(
      Result.getOrUndefined(
        C.decodeTraceJson(
          C.encodeTraceJson({ a: [1, -0, 1.5], b: undefined, c: 2n })
        )
      ),
      { a: [1, -0, 1.5], c: 2n }
    );
  });
});
