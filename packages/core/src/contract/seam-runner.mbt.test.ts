import { describe, it } from "@effect/vitest";

import { testCacheContractValidation } from "./seam-runner/cache-contract-cases.fake.ts";
import { testFailClosedGraphAndDag } from "./seam-runner/fail-closed.fake.ts";
import { testSplitSelectionMatrix } from "./seam-runner/split-matrix.fake.ts";

describe("@proofseam/core/contract seam-runner MBT", () => {
  it.effect(
    "survives TS, Lean, and Rust file splits without over-selecting unrelated seams across exhaustive edit matrices",
    testSplitSelectionMatrix
  );

  it.effect(
    "fails closed on every incomplete import graph, dynamic import, syntax error, unresolved or ambiguous anchor, and seam DAG cycle",
    testFailClosedGraphAndDag
  );

  it.effect(
    "keys content-addressed seam caches by full input digest and validates artifact headers and cache manifests fail-closed",
    testCacheContractValidation
  );
});
