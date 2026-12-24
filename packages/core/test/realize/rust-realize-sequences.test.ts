import { join } from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { runCrateRustRealization } from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { withFixture } from "./crate-fixture.ts";
import {
  SEQUENCE_FILES,
  sequenceRequest,
  WEAKENED_FILES,
} from "./sequence-fixture.ts";

const REQUIRED = (process.env["PROOFSEAM_AENEAS_CACHE"] ?? "") !== "";
if (!REQUIRED)
  process.env["PROOFSEAM_AENEAS_CACHE"] = join(
    import.meta.dirname,
    "absent-aeneas-cache"
  );

const CASES = [
  { files: SEQUENCE_FILES, last: "3", stage: undefined, reason: "" },
  {
    files: SEQUENCE_FILES,
    last: "2",
    stage: "vectors",
    reason: "Concrete vector disagreement",
  },
  {
    files: WEAKENED_FILES["extra hypothesis"],
    last: "3",
    stage: "lean-proof",
    reason: "Statement mismatch",
  },
  {
    files: WEAKENED_FILES["narrower precondition"],
    last: "3",
    stage: "lean-proof",
    reason: "Statement mismatch",
  },
] as const;

it.effect(
  "verifies array and slice parameters end to end and refuses wrong vectors and weakened statements",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { c: CASES },
        prop: ({ c }) =>
          withFixture({
            files: c.files,
            use: (workspaceRoot) =>
              Effect.gen(function* () {
                const outcome = yield* runCrateRustRealization({
                  workspaceRoot,
                  request: sequenceRequest(c.last),
                });
                const detail = JSON.stringify(outcome);
                if (outcome._tag === "Verified")
                  return assert.isUndefined(c.stage, detail);
                if (outcome.stage === "toolchain")
                  return assert.isFalse(REQUIRED, detail);
                assert.strictEqual(outcome.stage, c.stage, detail);
                assert.include(outcome.reason, c.reason);
                assert.deepStrictEqual(
                  Arr.map(outcome.concreteDisagreements, (d) => d.caseId),
                  c.stage === "vectors" ? ["last"] : []
                );
              }),
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  480_000
);
