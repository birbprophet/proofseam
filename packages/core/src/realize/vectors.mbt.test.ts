import { assert, it } from "@effect/vitest";
import { CaseId } from "@proofseam/core/contract";
import { canonicalizeVectors } from "@proofseam/core/realize";
import * as Arbitrary from "effect/Arbitrary";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Schema from "effect/Schema";

const decodeCaseId = Schema.decodeSync(CaseId);
const uniqueCaseIds = Arbitrary.array(
  Arbitrary.schema(
    Schema.String.check(
      Schema.isMinLength(1),
      Schema.isMaxLength(12),
      Schema.makeFilter((s) => s.isWellFormed())
    )
  ),
  { minLength: 1, maxLength: 8 }
).pipe(Arbitrary.map(Arr.dedupe));

it.prop(
  "canonicalizes conformance vectors deterministically regardless of input order",
  [uniqueCaseIds],
  ([ids]) => {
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
);
