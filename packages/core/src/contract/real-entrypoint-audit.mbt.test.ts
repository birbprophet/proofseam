import { describe } from "@effect/vitest";

import { registerRealEntrypointAuditTests } from "./real-entrypoint-audit/suite.fake.ts";

describe("real-entrypoint-audit MBT", () => {
  registerRealEntrypointAuditTests();
});
