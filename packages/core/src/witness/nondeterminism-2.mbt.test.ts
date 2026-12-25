import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "follows Node modules through every import form",
    "ignores a local function that only shares the loader's name",
    "follows a module loader through any chain of aliases",
    "finds a source through any mix of spellings, wrappers, and aliases, only on the line that obtains it",
  ],
  suite: () => import("./nondeterminism.mbt.test.ts"),
});
