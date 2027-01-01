import { describe } from "@effect/vitest";

import { registerKillAttributionAndWiring } from "./targeted-mutation/kill-attribution-and-wiring.fake.ts";
import { registerR2Soundness } from "./targeted-mutation/r2-soundness.fake.ts";
import { registerR3Regressions } from "./targeted-mutation/r3-regressions.fake.ts";
import { registerTsRsMutations } from "./targeted-mutation/ts-rs-mutations.fake.ts";

describe("targeted-mutation MBT", () => {
  registerTsRsMutations();
  registerKillAttributionAndWiring();
  registerR2Soundness();
  registerR3Regressions();
});
