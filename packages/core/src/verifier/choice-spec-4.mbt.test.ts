import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "allows Classical.choice in uncompiled specifications and in no executable definition",
  ],
  cases: ["indirect"],
  suite: () => import("./choice-spec.mbt.test.ts"),
});
