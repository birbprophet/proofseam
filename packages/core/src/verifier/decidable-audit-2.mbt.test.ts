import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "inspecting statements refuses an unbounded option with the same message",
    "wide derived equality and bounded options verify, and refusals name the module and cause",
  ],
  cases: ["ten", "order"],
  suite: () => import("./decidable-audit.mbt.test.ts"),
});
