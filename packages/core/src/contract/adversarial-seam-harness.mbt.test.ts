import { describe, it } from "@effect/vitest";

import {
  LEADING_CASES,
  MIDDLE_CASES,
  TRAILING_CASES,
  type WitnessCase,
} from "./adversarial-seam-harness/scenarios.fake.ts";
import {
  harnessSuiteOps,
  testIndependentPredicates,
  testJournaledStandardScenarios,
  testMalformedAndVacuous,
} from "./adversarial-seam-harness/suites.fake.ts";

const { runWitnessCase } = harnessSuiteOps;

const witnessCase = (index: number, entry: WitnessCase) => {
  it.effect(
    `names exactly the breaches of each broken seam with a replayable shortest witness for ${entry[0]} scenario ${String(entry[1])}`,
    () => runWitnessCase(index, entry),
    90_000
  );
};

describe("adversarial seam harness", () => {
  for (const [index, entry] of LEADING_CASES) witnessCase(index, entry);

  it.effect(
    "refuses malformed, vacuous, and unfinished explorations",
    testMalformedAndVacuous,
    90_000
  );

  for (const [index, entry] of MIDDLE_CASES) witnessCase(index, entry);

  it.effect(
    "accepts a journaled ledger under every standard scenario with each fault exercised",
    testJournaledStandardScenarios,
    90_000
  );

  for (const [index, entry] of TRAILING_CASES) witnessCase(index, entry);

  it.effect(
    "agrees with independent predicates on random small scenarios",
    testIndependentPredicates,
    90_000
  );
});
