import { splitSuite } from "../../core/src/split-suite.fake.ts";

await splitSuite({
  tests: [
    "never takes a template placeholder for the end of an audited command or for a bound name",
    "refuses every other way to swallow an exception and every unreadable source",
    "refuses a protected name bound inside any interpolation hole",
    "refuses every tactic block, whatever it binds and wherever it stands",
    "refuses parameters in every sibling clause, whatever they are called and wherever the clause stands",
  ],
  suite: () => import("./driver-catch-guard.mbt.test.ts"),
});
