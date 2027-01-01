import { describe } from "@effect/vitest";

import { registerBoundaryTests } from "./cross-target-oracle/suite-boundary.fake.ts";
import { registerCoreTests } from "./cross-target-oracle/suite-core.fake.ts";
import { registerIeee754BitsTests } from "./cross-target-oracle/suite-ieee754-bits.fake.ts";
import { registerIeee754EdgeTests } from "./cross-target-oracle/suite-ieee754-edges.fake.ts";

describe("cross-target differential seam oracle MBT", () => {
  registerCoreTests();
  registerIeee754EdgeTests();
  registerBoundaryTests();
  registerIeee754BitsTests();
});
