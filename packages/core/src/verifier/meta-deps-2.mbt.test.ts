import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "refuses a meta library whose companion files do not match its module header",
    "admits a pinned library that runs code only as a declared meta root, and never runs it in the audit",
  ],
  cases: ["tampering"],
  suite: () => import("./meta-deps.mbt.test.ts"),
});
