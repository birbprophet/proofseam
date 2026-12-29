import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "verifies module graphs under a memory cap that one long-lived worker would exceed",
  ],
  suite: () => import("./module-graph.mbt.test.ts"),
});
