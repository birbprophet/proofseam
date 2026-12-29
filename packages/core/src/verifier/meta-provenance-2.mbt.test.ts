import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "refuses a real plain library that reaches Lean through a pinned meta library",
  ],
  suite: () => import("./meta-provenance.mbt.test.ts"),
});
