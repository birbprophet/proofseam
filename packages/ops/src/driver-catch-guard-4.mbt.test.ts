import { splitSuite } from "../../core/src/split-suite.fake.ts";

await splitSuite({
  tests: [
    "refuses comments and every blank other than a space or a line break",
    "refuses a clause whose indentation a reader and Lean could count differently",
    "refuses a target that could still belong to an unfinished clause before it",
    "refuses a placeholder in every position where a protected name would be bound",
    "refuses parameters in every sibling clause, whatever they are called and wherever the clause stands",
    "refuses a target below a comma-separated clause with parameters, whatever opens the block",
    "runs in toolchain guard, passes on this tree, and refuses the driver after weakening any one handler",
  ],
  suite: () => import("./driver-catch-guard.mbt.test.ts"),
});
