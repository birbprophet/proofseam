import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "follows Node modules through every import form",
    "folds constant expressions and local const strings for dynamic member access and module loads",
    "detects indirect wall-clock reads via Reflect and Date invocation helpers",
    "fails closed on unresolved computed property accesses on tracked globals and modules",
  ],
  suite: () => import("./nondeterminism.mbt.test.ts"),
});
