import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "follows Node modules through every import form",
    "reports a date exactly when it is called as a function or may be built without a value",
    "reports exactly the nondeterministic lines of a mixed file",
    "separates overwriting a source from reading it",
    "finds a source through any mix of spellings, wrappers, and aliases, only on the line that obtains it",
    "follows a module loader through any chain of aliases",
    "holds each reachable global once however many equivalent alternatives lead to it",
  ],
  suite: () => import("./nondeterminism.mbt.test.ts"),
});
