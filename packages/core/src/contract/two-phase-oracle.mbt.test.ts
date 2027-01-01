import { describe } from "@effect/vitest";

import { registerDigestBinding } from "./two-phase-oracle/digest-binding.fake.ts";
import { registerPhase1Scan } from "./two-phase-oracle/phase1-scan.fake.ts";
import { registerPhase2Drilldown } from "./two-phase-oracle/phase2-drilldown.fake.ts";

describe("two-phase digests-first differential oracle MBT", () => {
  registerPhase1Scan();
  registerPhase2Drilldown();
  registerDigestBinding();
});
