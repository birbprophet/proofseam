import { splitSuite } from "../split-suite.fake.ts";

await splitSuite({
  tests: [
    "reports only the expected axioms that a requested theorem depends on",
    "refuses a changed expected-axiom type or definition behind it in real Lean and accepts a changed proof",
  ],
  cases: ["Dep._gift", "direct", "defined"],
  suite: () => import("./axiom-types.mbt.test.ts"),
});
