import { describe } from "@effect/vitest";

import { registerEdgeFaultTests } from "./seek-equivalence/edge-faults.fake.ts";
import { registerEquivalenceLawTests } from "./seek-equivalence/equivalence-laws.fake.ts";
import { registerFailedLoadIsolationTests } from "./seek-equivalence/failed-load-isolation.fake.ts";

describe("universal seek / state-reset equivalence law MBT", () => {
  registerEquivalenceLawTests();
  registerEdgeFaultTests();
  registerFailedLoadIsolationTests();
});
