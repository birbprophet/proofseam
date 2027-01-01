import { describe } from "@effect/vitest";

import { registerCoreAndWitnessTests } from "./host-premise-witness-seam/core-and-witness.fake.ts";
import { registerMalformedAndR1Tests } from "./host-premise-witness-seam/malformed.fake.ts";
import { registerTargetAndLeanTests } from "./host-premise-witness-seam/target-and-lean.fake.ts";

describe("HostPremiseWitnessSeam", () => {
  registerCoreAndWitnessTests();
  registerTargetAndLeanTests();
  registerMalformedAndR1Tests();
});
