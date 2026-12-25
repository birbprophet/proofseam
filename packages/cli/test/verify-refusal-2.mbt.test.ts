import { splitSuite } from "../../core/test/split-suite.ts";

await splitSuite({
  tests: [
    "every verify refusal is one JSON document under --json and text otherwise",
  ],
  suite: () => import("./verify-refusal.mbt.test.ts"),
});
