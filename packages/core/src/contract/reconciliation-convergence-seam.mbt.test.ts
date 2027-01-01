import { describe } from "@effect/vitest";

import { registerCacheAndAliasingTests } from "./reconciliation-convergence-seam/suite-cache-and-aliasing.fake.ts";
import { registerComplianceAndWitnessTests } from "./reconciliation-convergence-seam/suite-compliance-and-witnesses.fake.ts";
import { registerFaultAndScenarioTests } from "./reconciliation-convergence-seam/suite-faults-and-scenarios.fake.ts";

describe("reconciliation convergence seam", () => {
  registerFaultAndScenarioTests();
  registerCacheAndAliasingTests();
  registerComplianceAndWitnessTests();
});
