import { describe } from "@effect/vitest";

import { registerConservationOutflow } from "./policy-sensitivity-evaluators/conservation-outflow.fake.ts";
import { registerImmutabilityAndRevert } from "./policy-sensitivity-evaluators/immutability-and-revert.fake.ts";
import { registerNonInterference } from "./policy-sensitivity-evaluators/non-interference.fake.ts";
import { registerQuorumAndAntiTheater } from "./policy-sensitivity-evaluators/quorum-and-anti-theater.fake.ts";

describe("PolicySensitivity real contract evaluator MBT suite", () => {
  registerQuorumAndAntiTheater();
  registerImmutabilityAndRevert();
  registerNonInterference();
  registerConservationOutflow();
});
