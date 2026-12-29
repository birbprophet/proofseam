import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "follows opaque values like the reference collector, attributes exactly the reachable axioms, and refuses undeclared ones",
  ],
  cases: ["reference"],
  suite: () => import("./axiom-closure.mbt.test.ts"),
});
