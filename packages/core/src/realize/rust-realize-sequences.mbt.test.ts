import { join } from "node:path";

import { assert, it } from "@effect/vitest";
import { runCrateRustRealization } from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../exhaustive.fake.ts";
import { withFixture } from "./crate-fixture.fake.ts";
import {
  SEQUENCE_FILES,
  sequenceRequest,
  WEAKENED_FILES,
} from "./sequence-fixture.fake.ts";

const REQUIRED = (process.env["PROOFSEAM_AENEAS_CACHE"] ?? "") !== "";
if (!REQUIRED)
  process.env["PROOFSEAM_AENEAS_CACHE"] = join(
    import.meta.dirname,
    "absent-aeneas-cache"
  );

const DEV_WASM_FAIL_FILES = {
  ...SEQUENCE_FILES,
  "src/lib.rs": `${SEQUENCE_FILES["src/lib.rs"]}\n#[cfg(all(target_arch = "wasm32", debug_assertions))]\nconst _: u8 = false;\n`,
};

const CASES = [
  {
    files: SEQUENCE_FILES,
    last: "3",
    policy: "kernel",
    stage: undefined,
    reason: "",
    diagnostic: undefined,
  },
  {
    files: SEQUENCE_FILES,
    last: "2",
    policy: "kernel",
    stage: "vectors",
    reason: "Kernel vector check failed",
    diagnostic: undefined,
  },
  {
    files: SEQUENCE_FILES,
    last: "2",
    policy: "required",
    stage: "vectors",
    reason: "Concrete vector disagreement",
    diagnostic: undefined,
  },
  {
    files: WEAKENED_FILES["extra hypothesis"],
    last: "3",
    policy: "required",
    stage: "lean-proof",
    reason: "Statement mismatch",
    diagnostic: undefined,
  },
  {
    files: WEAKENED_FILES["narrower precondition"],
    last: "3",
    policy: "required",
    stage: "lean-proof",
    reason: "Statement mismatch",
    diagnostic: undefined,
  },
  {
    files: DEV_WASM_FAIL_FILES,
    last: "3",
    policy: "required",
    stage: "wasm",
    reason: "wasm32 check failed",
    diagnostic: "CRATE_WASM_CHECK_FAILED",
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
                  request: sequenceRequest({
                    last: c.last,
                    policy: c.policy,
                    sliceLength: 64,
                  }),
                });
                const detail = JSON.stringify(outcome);
                if (outcome._tag === "Verified")
                  return assert.isUndefined(c.stage, detail);
                if (outcome.stage === "toolchain")
                  return assert.isFalse(REQUIRED, detail);
                assert.strictEqual(outcome.stage, c.stage, detail);
                assert.include(outcome.reason, c.reason);
                if (c.diagnostic !== undefined)
                  assert.isTrue(
                    Arr.some(
                      outcome.diagnostics,
                      (d) => d.code === c.diagnostic
                    ),
                    detail
                  );
                assert.deepStrictEqual(
                  Arr.map(outcome.concreteDisagreements, (d) => d.caseId),
                  c.reason === "Concrete vector disagreement" ? ["last"] : []
                );
              }),
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  480_000
);
