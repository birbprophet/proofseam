import { splitSuite } from "../../core/src/split-suite.fake.ts";

await splitSuite({
  tests: [
    "diffs a module and its project imports against base statements and refuses every weakening",
  ],
  cases: ["weakened"],
  suite: () => import("./base-statements.mbt.test.ts"),
});
