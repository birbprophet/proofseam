import { describe } from "@effect/vitest";

import { registerEvaluatorFaultTests } from "./policy-sensitivity/evaluator-faults.fake.ts";
import { registerSensitivityAndStructuralTests } from "./policy-sensitivity/sensitivity-and-structural.fake.ts";

describe("PolicySensitivity detector MBT oracle", () => {
  registerSensitivityAndStructuralTests();
  registerEvaluatorFaultTests();
});
