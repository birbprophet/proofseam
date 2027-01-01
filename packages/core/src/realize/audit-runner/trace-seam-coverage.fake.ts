import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import { auditTraceSeamCoverageIsolated } from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Str from "effect/String";

export const testAuditTraceSeamCoverageIsolated = () =>
  Effect.gen(function* () {
    const refDig = C.sha256Digest("ref");
    const portDig = C.sha256Digest("port");
    const live = new Map<string, string>([
      ["r.ts", refDig],
      ["p.ts", portDig],
    ]);
    const reqA = {
      seamId: "a",
      referenceEntrypoint: "r.ts",
      portEntrypoint: "p.ts",
      minTicks: 1,
      tolerance: { mode: "exact" as const },
    };
    const validA = C.sealTraceDiffReceipt({
      schemaVersion: C.TRACE_DIFF_SCHEMA_VERSION,
      seamId: "a",
      referenceEntrypoint: "r.ts",
      referenceDigest: refDig,
      portEntrypoint: "p.ts",
      portDigest: portDig,
      ticksChecked: 1,
      expectedMinTicks: 1,
      tolerance: { mode: "exact" },
      verdict: "equivalent",
      firstDivergence: null,
      minimalPrefix: [],
    });

    const tamperedOther = {
      ...validA,
      seamId: "other",
    };
    const tamperedRes = yield* auditTraceSeamCoverageIsolated(
      [reqA],
      [validA, tamperedOther],
      live
    );
    assert.isFalse(tamperedRes.audit.ok);
    assert.isFalse(tamperedRes.controls.ok);
    assert.isTrue(tamperedRes.audit.passedSeams.includes("a"));
    assert.isTrue(
      A.some(
        tamperedRes.audit.refusals,
        (r) => r.seamId === "other" && r.reason === "tampered-digest"
      ),
      JSON.stringify(tamperedRes.audit.refusals)
    );

    const malformedRes = yield* auditTraceSeamCoverageIsolated(
      [reqA],
      [{}, validA],
      live
    );
    assert.isFalse(malformedRes.audit.ok);
    assert.isTrue(malformedRes.audit.passedSeams.includes("a"));
    assert.isTrue(
      A.some(
        malformedRes.audit.refusals,
        (r) => r.reason === "malformed-receipt"
      ),
      JSON.stringify(malformedRes.audit.refusals)
    );

    const validB = C.sealTraceDiffReceipt({
      schemaVersion: C.TRACE_DIFF_SCHEMA_VERSION,
      seamId: "b",
      referenceEntrypoint: "r.ts",
      referenceDigest: refDig,
      portEntrypoint: "p.ts",
      portDigest: portDig,
      ticksChecked: 1,
      expectedMinTicks: 1,
      tolerance: { mode: "exact" },
      verdict: "equivalent",
      firstDivergence: null,
      minimalPrefix: [],
    });
    const throwingReqB = {
      seamId: "b",
      referenceEntrypoint: "r.ts",
      portEntrypoint: "p.ts",
      get minTicks(): number {
        throw new Error("broken b");
      },
      tolerance: { mode: "exact" as const },
    };
    const throwingRes = yield* auditTraceSeamCoverageIsolated(
      [reqA, throwingReqB],
      [validA, validB],
      live
    );
    assert.isFalse(throwingRes.audit.ok);
    assert.isTrue(throwingRes.audit.passedSeams.includes("a"));
    const ctrlA = Option.getOrUndefined(
      A.findFirst(throwingRes.controls.controls, (c) => c.id === "a")
    );
    const ctrlB = Option.getOrUndefined(
      A.findFirst(throwingRes.controls.controls, (c) => c.id === "b")
    );
    assert.strictEqual(ctrlA?.status, "PASS");
    assert.strictEqual(ctrlB?.status, "INFRA_ERROR");
    assert.isTrue(
      Str.includes("broken b")(ctrlB?.errorTail ?? ""),
      ctrlB?.errorTail
    );

    const throwingCovReq = {
      seamId: "c",
      referenceEntrypoint: "r.ts",
      portEntrypoint: "p.ts",
      minTicks: 1,
      tolerance: { mode: "exact" as const },
      get coverage(): { readonly requireStateRevisit: boolean } {
        throw new Error("broken c");
      },
    };
    const throwingCovRes = yield* auditTraceSeamCoverageIsolated(
      [reqA, throwingCovReq],
      [validA],
      live
    );
    assert.isFalse(throwingCovRes.audit.ok);
    assert.isTrue(throwingCovRes.audit.passedSeams.includes("a"));
    const ctrlC = Option.getOrUndefined(
      A.findFirst(throwingCovRes.controls.controls, (c) => c.id === "c")
    );
    assert.strictEqual(ctrlC?.status, "INFRA_ERROR");
    assert.isTrue(
      Str.includes("broken c")(ctrlC?.errorTail ?? ""),
      ctrlC?.errorTail
    );

    const throwingIdReq = {
      get seamId(): string {
        throw new Error("broken b id");
      },
      referenceEntrypoint: "r.ts",
      portEntrypoint: "p.ts",
      minTicks: 1,
      tolerance: { mode: "exact" as const },
    };
    const throwingIdRes = yield* auditTraceSeamCoverageIsolated(
      [reqA, throwingIdReq],
      [validA],
      live
    );
    assert.isFalse(throwingIdRes.audit.ok);
    assert.isTrue(throwingIdRes.audit.passedSeams.includes("a"));
    const ctrlA2 = Option.getOrUndefined(
      A.findFirst(throwingIdRes.controls.controls, (c) => c.id === "a")
    );
    const ctrlBad = Option.getOrUndefined(
      A.findFirst(
        throwingIdRes.controls.controls,
        (c) => c.id === "req-invalid:1"
      )
    );
    assert.strictEqual(ctrlA2?.status, "PASS");
    assert.strictEqual(ctrlBad?.status, "INFRA_ERROR");
    assert.isTrue(
      Str.includes("broken b id")(ctrlBad?.errorTail ?? ""),
      ctrlBad?.errorTail
    );
  });
