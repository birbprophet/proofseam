import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

const base = {
  witnessHash: C.sha256Digest("witness"),
  owner: "@team",
  reason: "tracked",
};
const seam: C.KnownViolationEntry = { seamId: "seam:balance", ...base };
const theorem: C.KnownViolationEntry = { theorem: "rule", ...base };

describe("known violation manifests", () => {
  it("decodes manifests, rejects bad entries, and validates annotations", () => {
    const decoded = C.decodeKnownViolations({
      schemaVersion: C.KNOWN_VIOLATIONS_SCHEMA_VERSION,
      entries: [seam, theorem],
    });
    assert.isTrue(Result.isSuccess(decoded));
    if (Result.isSuccess(decoded))
      assert.strictEqual(decoded.success.entries.length, 2);
    for (const bad of [
      base,
      { ...seam, witnessHash: "bad" },
      { ...seam, extra: true },
      { schemaVersion: "other", entries: [seam] },
    ])
      assert.isTrue(Result.isFailure(C.decodeKnownViolations(bad)));
    assert.isTrue(
      S.is(C.KnownViolationAnnotation)({
        key: "seam:balance",
        witnessHash: seam.witnessHash,
        status: "known-violation",
        code: "KNOWN_VIOLATION",
      })
    );
  });
});
