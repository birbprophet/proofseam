import { describe } from "@effect/vitest";

import { registerRevertPersistenceTests } from "./revert-persistence-seam/suite.fake.ts";

describe("revert-persistence-seam contract (MBT)", () => {
  registerRevertPersistenceTests();
});
