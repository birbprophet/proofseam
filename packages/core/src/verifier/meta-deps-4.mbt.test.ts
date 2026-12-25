import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "admits a pinned library that runs code only as a declared meta root, and never runs it in the audit",
  ],
  cases: ["unproved"],
  suite: () => import("./meta-deps.mbt.test.ts"),
});
