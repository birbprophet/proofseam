import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "reuses real prebuilt oleans only under a matching pin and never uses bytes swapped after hashing",
  ],
  cases: ["none", "root"],
  suite: () => import("./olean-reuse.mbt.test.ts"),
});
