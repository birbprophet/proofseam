import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "wide derived equality and bounded options verify, and refusals name the module and cause",
  ],
  cases: ["first", "elaboration"],
  suite: () => import("./decidable-audit.mbt.test.ts"),
});
