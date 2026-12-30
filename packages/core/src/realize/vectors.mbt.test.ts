import { assert, it } from "@effect/vitest";
import { CaseId } from "@proofseam/core/contract";
import { canonicalizeVectors } from "@proofseam/core/realize";
import * as Arbitrary from "effect/Arbitrary";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Schema from "effect/Schema";

import { exhaustive } from "../exhaustive.fake.ts";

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

const checkOrder = (ids: ReadonlyArray<string>) => {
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
};

it.prop(
  "canonicalizes conformance vectors deterministically regardless of input order",
  [uniqueCaseIds],
  ([ids]) => checkOrder(ids)
);

it.effect(
  "orders every pair of distinct case identifiers in both directions",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { first: ["a", "B", "0"], second: ["a", "B", "0"] },
        prop: ({ first, second }) =>
          Effect.sync(() => checkOrder(Arr.dedupe([first, second]))),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
