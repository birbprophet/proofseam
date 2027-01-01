import { describe } from "@effect/vitest";

import { registerAcceptanceTests } from "./refinement-precondition-seam/acceptance.fake.ts";
import { registerDischargeFaultTests } from "./refinement-precondition-seam/discharge-faults.fake.ts";
import { registerPairwiseDisjointnessTests } from "./refinement-precondition-seam/pairwise-disjointness.fake.ts";
import { registerRandomizedDigestTests } from "./refinement-precondition-seam/randomized-digest.fake.ts";
import { registerSourceGuardTests } from "./refinement-precondition-seam/source-guards.fake.ts";
import { registerVacuousAndMalformedTests } from "./refinement-precondition-seam/vacuous-and-malformed.fake.ts";

describe("@proofseam/core/contract refinement-precondition seam gate", () => {
  registerAcceptanceTests();
  registerDischargeFaultTests();
  registerPairwiseDisjointnessTests();
  registerVacuousAndMalformedTests();
  registerSourceGuardTests();
  registerRandomizedDigestTests();
});
