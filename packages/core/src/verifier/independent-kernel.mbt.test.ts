import { describe } from "@effect/vitest";

import { registerCheckerBinaryTests } from "./independent-kernel/checker-binaries.fake.ts";
import { registerConfigAndBudgetTests } from "./independent-kernel/config-and-budget.fake.ts";
import { registerExportParserTests } from "./independent-kernel/export-parser.fake.ts";
import { registerKcheckAndVacuityTests } from "./independent-kernel/kcheck-and-vacuity.fake.ts";
import { registerQuorumAndForgeryTests } from "./independent-kernel/quorum-and-forgery.fake.ts";

describe("@proofseam/core/verifier quorum, export forgery, and vacuity MBT oracle", () => {
  registerConfigAndBudgetTests();
  registerKcheckAndVacuityTests();
  registerQuorumAndForgeryTests();
  registerExportParserTests();
});

registerCheckerBinaryTests();
