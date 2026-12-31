import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "keeps meta theorems out of forbidden seam and imported statement reports",
  ],
  suite: () => import("./meta-compare.mbt.test.ts"),
});
