import { describe } from "@effect/vitest";

import { registerJsonAndScenarios } from "./fault-strength-diff/json-and-scenarios.fake.ts";
import { registerPairingAndInvariance } from "./fault-strength-diff/pairing-and-invariance.fake.ts";
import { registerWaivers } from "./fault-strength-diff/waivers.fake.ts";

describe("fault-strength-diff MBT", () => {
  registerJsonAndScenarios();
  registerWaivers();
  registerPairingAndInvariance();
});
