import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "ignores a local function that only shares the loader's name",
    "ignores a type-only or ambient import and follows the same import at run time",
  ],
  suite: () => import("./nondeterminism.mbt.test.ts"),
});
