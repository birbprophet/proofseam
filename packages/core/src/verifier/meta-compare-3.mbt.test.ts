import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "binds meta roots into the spec hash and refuses to compare across an altered meta library",
  ],
  cases: ["tactics"],
  suite: () => import("./meta-compare.mbt.test.ts"),
});
