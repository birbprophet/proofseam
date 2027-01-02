import { describe } from "@effect/vitest";

import { registerFaultUniquenessSuite } from "./mutation-uniqueness/suite-faults.fake.ts";
import { registerProofClassificationSuite } from "./mutation-uniqueness/suite-proofs.fake.ts";
import { registerSeamAndTomlSuite } from "./mutation-uniqueness/suite-seam-and-toml.fake.ts";

describe("mutation-uniqueness MBT", () => {
  registerFaultUniquenessSuite();
  registerProofClassificationSuite();
  registerSeamAndTomlSuite();
});
