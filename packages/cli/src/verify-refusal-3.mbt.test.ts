import { splitSuite } from "../../core/src/split-suite.fake.ts";

await splitSuite({
  tests: [
    "a refusal that carries a verdict or an Assay report still states ok false and why",
  ],
  cases: ["assay-leaky", "assay-fact"],
  suite: () => import("./verify-refusal.mbt.test.ts"),
});
