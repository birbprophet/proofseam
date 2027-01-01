import { describe } from "@effect/vitest";

import { registerCurveAndJsonTests } from "./conservation-outflow-seam/curve-and-json-tests.fake.ts";
import { registerWindowAndCoreTests } from "./conservation-outflow-seam/window-and-core-tests.fake.ts";

describe("Conservation, Netted-Reserve & Rolling-Window Outflow Seam MBT", () => {
  registerWindowAndCoreTests();
  registerCurveAndJsonTests();
});
