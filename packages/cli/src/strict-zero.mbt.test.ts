import { describe } from "@effect/vitest";

import { registerCliMatrixTests } from "./strict-zero/cli-matrix.fake.ts";
import { registerConfigAndPayloadTests } from "./strict-zero/config-and-payloads.fake.ts";
import { registerPolicyAndInputTests } from "./strict-zero/policy-and-inputs.fake.ts";
import { registerSchemaAndBaselineTests } from "./strict-zero/schema-and-baselines.fake.ts";

describe("strict-zero CLI mode", () => {
  registerPolicyAndInputTests();
  registerSchemaAndBaselineTests();
  registerCliMatrixTests();
  registerConfigAndPayloadTests();
});
