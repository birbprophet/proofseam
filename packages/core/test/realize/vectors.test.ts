import { assert, it } from "@effect/vitest";
import { CaseId } from "@proofseam/core/contract";
import { canonicalizeVectors } from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Schema from "effect/Schema";
import * as fc from "fast-check";

const decodeCaseId = Schema.decodeSync(CaseId);
it("canonicalizes conformance vectors deterministically regardless of input order", async () => {
  await fc.assert(
    fc.property(
      fc.uniqueArray(fc.string({ minLength: 1, maxLength: 12 }), {
        minLength: 1,
        maxLength: 8,
      }),
      (ids) => {
        const forward = Arr.map(ids, (caseId) => ({
          caseId: decodeCaseId(caseId),
          inputJson: JSON.stringify(caseId),
          expectedJson: "true",
        }));
        const ordered = canonicalizeVectors(forward);
        assert.deepStrictEqual(
          Arr.map(ordered, (v) => v.caseId),
          Arr.sort(ids, Order.String)
        );
        const reversed = Arr.reverse(forward);
        assert.deepStrictEqual(ordered, canonicalizeVectors(reversed));
      }
    )
  );
});
