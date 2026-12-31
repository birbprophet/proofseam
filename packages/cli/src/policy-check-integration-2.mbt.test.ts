import { splitSuite } from "../../core/src/split-suite.fake.ts";

await splitSuite({
  tests: [
    "fails check when a configured anti-theater binding cannot be minted",
  ],
  cases: ["drifted"],
  suite: () => import("./policy-check-integration.mbt.test.ts"),
});
