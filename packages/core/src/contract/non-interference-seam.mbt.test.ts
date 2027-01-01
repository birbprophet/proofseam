import { describe, it } from "@effect/vitest";

import {
  testAdversarialCases,
  testNativeHazardsAndRawJson,
  testValidScenarios,
} from "./non-interference-seam/core-and-adversarial.fake.ts";
import { registerLiveAndJsonLexemeTests } from "./non-interference-seam/live-and-json-lexemes.fake.ts";

describe("non-interference-seam contract (equity_non_interference MBT)", () => {
  it.effect(
    "accepts randomized bit-identical public outputs across arbitrary private vol-surface perturbations",
    testValidScenarios,
    30_000
  );

  it.effect(
    "catches every adversarial non-interference, bit-divergence, NaN, canonicality, and undeclared-channel violation",
    testAdversarialCases,
    30_000
  );

  it.effect(
    "catches programmatic native NaN, -0, Infinity, non-plain objects, undeclared raw channels, and missing raw fields",
    testNativeHazardsAndRawJson,
    30_000
  );

  registerLiveAndJsonLexemeTests();
});
