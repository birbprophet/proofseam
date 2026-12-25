import { splitSuite } from "../../core/test/split-suite.ts";

await splitSuite({
  tests: [
    "a refusal that carries a verdict or an Assay report still states ok false and why",
  ],
  suite: () => import("./verify-refusal.mbt.test.ts"),
});
